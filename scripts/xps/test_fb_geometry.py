"""Exercise desk's actual row code against synthetic pixels, never a host device."""
import os
from pathlib import Path
import tempfile
import unittest

if __package__:
    from . import fb_foot, guest_build
else:
    import fb_foot, guest_build


# Compile the guest implementation into this one translation unit. No real
# open, terminal ioctl, Wayland connection or guest executable is linked in.
_MOCK = r'''
#define main unused_guest_main
#define open forbidden_open
#define pread panel_read
#define pwrite panel_write
#define tcsetattr terminal_restore
#include "fb_foot.c"
#include <assert.h>
#include <limits.h>
#undef main

static uint32_t *panel, *original;
static int reads, writes, terminals;
static const char *fault;

static size_t chunk(int fd, off_t off, size_t bytes) {
  assert(fd == fb && off >= 0 && off < height * pitch);
  assert(off % pitch + bytes <= (size_t)width * 4);  /* even reads skip padding */
  return bytes > 4093 ? 4093 : bytes;  /* short transfer splitting a pixel */
}
ssize_t panel_read(int fd, void *p, size_t bytes, off_t off) {
  bytes = chunk(fd, off, bytes);
  if (!reads++) { errno = EINTR; return -1; }
  if (*fault == 'r' && off >= pitch) return 0;
  memcpy(p, (char *)panel + off, bytes);
  return bytes;
}
ssize_t panel_write(int fd, const void *p, size_t bytes, off_t off) {
  bytes = chunk(fd, off, bytes);
  if ((*fault == 'w' && ++writes == 2) || (*fault == 'e' && !active && !off)) {
    errno = EIO;
    return -1;
  }
  memcpy((char *)panel + off, p, bytes);
  return bytes;
}
int terminal_restore(int fd, int action, const struct termios *settings) {
  assert(action == TCSAFLUSH && fd == (terminals ? 0 : vt));
  terminals++;
  return 0;
}
static void check_exit(void) {
  assert(terminals == 2);
  /* A failed restore on the first row must not abandon later rows. */
  int skip = *fault == 'e' ? width : 0;
  assert(!memcmp(original + skip, panel + skip, (size_t)height * pitch - skip * 4));
}

int main(int argc, char **argv) {
  assert(argc == 7);
  int w = atoi(argv[1]), h = atoi(argv[2]), line = atoi(argv[3]);
  int reversed = atoi(argv[4]), px = atoi(argv[5]);
  fault = argv[6];
  struct fb_fix_screeninfo f = {.id = "FormFB", .visual = FB_VISUAL_TRUECOLOR,
      .line_length = line, .smem_len = line * h};
  struct fb_var_screeninfo v = {.xres = w, .yres = h, .bits_per_pixel = 32,
      .red = {reversed ? 0u : 16u, 8, 0}, .green = {8, 8, 0},
      .blue = {reversed ? 16u : 0u, 8, 0}};
  if (*fault == 'l') f.smem_len--;
  geometry(f, v);
  assert(width == w && height == h && pitch == line && font_size() == px);
  int stride = w + 7; /* unrelated client stride, in pixels */
  uint32_t *src = malloc(stride * h * 4);
  panel = malloc(line * h);
  original = malloc(line * h);
  assert(src && panel && original);
  memset(src, 0xdd, stride * h * 4);
  for (int y = 0; y < h; y++) {
    for (int x = 0; x < line / 4; x++) {
      /* Mix full-width patterns and compressible rows with nonzero tails. */
      int pattern = y % 3 == 1 || (y % 3 == 2 && x < 600);
      panel[y * (line / 4) + x] = x >= w ? 0xdeadbeef :
          (0xe0000000u | (y << 12) | (pattern ? x : 0));
      if (x < w) src[y * stride + x] = 0xff12003au ^ (y << 10) ^ x;
    }
  }
  memcpy(original, panel, line * h);
  fb = 11;
  vt = 12;
  active = 1;
  assert(!atexit(check_exit));
  snapshot();
  assert(saved[0].count == 0 && saved[1].count == w - 1 && saved[2].count == 600);
  surface = (Resource *)&f;
  damage(NULL, surface, 10, 10, 1, 1);  /* first frame must paint everything */
  blit((uint8_t *)src, *fault == 's' ? w * 4 - 4 : stride * 4);
  for (int y = 0; y < h; y++) {
    for (int x = 0; x < w; x++) {
      uint32_t pixel = src[y * stride + x];
      uint32_t expected = reversed ? __builtin_bswap32(pixel) >> 8 : pixel & 0xffffff;
      assert(panel[y * (line / 4) + x] == expected);
    }
  }
  visible = 1;
  damage(NULL, NULL, 0, 0, w, h); /* unrelated surface */
  damage(NULL, surface, INT_MIN, INT_MIN, INT_MAX, INT_MAX);
  damage(NULL, surface, -2, -3, 4, 5);
  damage(NULL, surface, w - 4, h - 2, INT_MAX, INT_MAX);
  memset(src, 0x98, stride * h * 4);
  blit((uint8_t *)src, stride * 4);
  for (int y = 0; y < h; y++) {
    for (int x = 0; x < w; x++) {
      uint32_t pixel = 0xff12003au ^ (y << 10) ^ x;
      uint32_t old = reversed ? __builtin_bswap32(pixel) >> 8 : pixel & 0xffffff;
      int dirty = (y < 2 && x < 2) || (y >= h - 2 && x >= w - 4);
      assert(panel[y * (line / 4) + x] == (dirty ? 0x989898 : old));
    }
  }
  require(!restore(), "terminal restore failed");
  return 0;
}
'''


class Panel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        scratch = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(scratch.cleanup)
        cls.work = Path(scratch.name).resolve()
        d = cls.work
        (d / 'shell.xml').write_bytes(fb_foot._asset(fb_foot._SHELL, 'wayland-protocols'))
        guest_build.run(d, 'wayland-scanner', 'server-header', 'shell.xml', 'xdg.h')
        (d / 'panel.c').write_text(_MOCK)
        guest_build.run(d, 'clang', '-std=gnu11', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-Wno-unused-parameter', '-ffunction-sections', '-fdata-sections',
                        '-Wl,--gc-sections', '-I.', '-I', Path(__file__).resolve().parent,
                        'panel.c', '-o', 'panel')

    def panel(self, w=2880, h=1800, pitch=12288, reverse=0, font=26, fault=''):
        args = map(str, (w, h, pitch, reverse, font, fault))
        guest_build.run(self.work, './panel', *args)

    def test_native_modes(self):
        for mode in ((640, 480, 2560, 0, 16), (1280, 800, 5120, 1, 16),
                     (2880, 1800, 12288, 0, 26), (2880, 1800, 12288, 1, 26),
                     (4096, 2160, 16384, 0, 31)):
            with self.subTest(mode=mode):
                self.panel(*mode)

    def test_reject_bad_layout(self):
        for bad in ({'pitch': 11516}, {'pitch': 12289}, {'pitch': 16388},
                    {'h': 2161}, {'w': 639}, {'fault': 'length'}):
            with self.subTest(bad=bad), self.assertRaisesRegex(
                    RuntimeError, r'failed \(1\).*desk: unsupported framebuffer'):
                self.panel(**bad)

    def test_errors_restore_and_fail(self):
        for fault, message in (('read', 'screen read failed'), ('write', 'screen write failed'),
                               ('stride', 'invalid buffer stride'), ('exit', 'terminal restore failed')):
            with self.subTest(fault=fault), self.assertRaisesRegex(
                    RuntimeError, r'failed \(1\).*desk: ' + message):
                self.panel(fault=fault)


if __name__ == '__main__':
    unittest.main()
