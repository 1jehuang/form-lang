/* Only reached after the renderer's system-call filter is active. Decode
 * into a bounded, unassociated ARGB buffer owned by this navigation. */
#include "browser.h"
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <jpeglib.h>
#include <png.h>
#include <webp/decode.h>

static Bitmap *allocate(unsigned w, unsigned h, size_t available) {
    if (!w || !h || w > 4096 || h > 4096 || (size_t)w * h > available / 4) return NULL;
    Bitmap *result = malloc(sizeof(*result) + (size_t)w * h * 4);
    if (result) *result = (Bitmap){ W(result + 1), w, h };
    return result;
}

static Bitmap *png(const unsigned char *bytes, size_t len, size_t cap) {
    png_image info = {.version = PNG_IMAGE_VERSION};
    Bitmap *b = NULL;
    if (png_image_begin_read_from_memory(&info, bytes, len)) {
        info.format = PNG_FORMAT_BGRA;
        b = allocate(info.width, info.height, cap);
        if (b && !png_image_finish_read(&info, NULL, b + 1, 0, NULL)) {
            free(b);
            b = NULL;
        }
    }
    png_image_free(&info);
    return b;
}

typedef struct {
    struct jpeg_error_mgr err;
    jmp_buf jump;
} JpegError;

static void reject(j_common_ptr ctx) {
    longjmp(((JpegError *)ctx->err)->jump, 1);
}

static Bitmap *jpeg(const unsigned char *bytes, size_t len, size_t cap) {
    struct jpeg_decompress_struct ctx = {0};
    JpegError trap;
    Bitmap *volatile b = NULL;
    ctx.err = jpeg_std_error(&trap.err);
    trap.err.output_message = trap.err.error_exit = reject;
    if (setjmp(trap.jump)) {
        jpeg_destroy_decompress(&ctx);
        free(b);
        return NULL;
    }
    jpeg_create_decompress(&ctx);
    jpeg_mem_src(&ctx, bytes, len);
    jpeg_read_header(&ctx, TRUE);
    b = allocate(ctx.image_width, ctx.image_height, cap);
    if (b) {
        ctx.out_color_space = JCS_RGB;
        jpeg_start_decompress(&ctx);
        unsigned char rgb[4096 * 3], *row = rgb;
        uint32_t *out = PTR(uint32_t, b->pixels);
        while (ctx.output_scanline < ctx.output_height) {
            if (jpeg_read_scanlines(&ctx, &row, 1) != 1) reject((j_common_ptr)&ctx);
            for (unsigned x = 0; x < ctx.output_width * 3; x += 3)
                *out++ = 0xff000000u | rgb[x] << 16 | rgb[x+1] << 8 | rgb[x+2];
        }
        jpeg_finish_decompress(&ctx);
    }
    jpeg_destroy_decompress(&ctx);
    return b;
}

static Bitmap *webp(const unsigned char *bytes, size_t len, size_t cap) {
    WebPBitstreamFeatures info;
    if (WebPGetFeatures(bytes, len, &info) != VP8_STATUS_OK || info.has_animation) return NULL;
    Bitmap *b = allocate(info.width, info.height, cap);
    if (b && !WebPDecodeBGRAInto(bytes, len, PTR(uint8_t, b->pixels),
                                 b->w * b->h * 4, info.width * 4)) {
        free(b);
        return NULL;
    }
    return b;
}

Bitmap *decode_image(const unsigned char *bytes, size_t len, size_t *remaining) {
    Bitmap *b = NULL;
    if (len >= 8 && !png_sig_cmp(bytes, 0, 8)) b = png(bytes, len, *remaining);
    else if (len >= 2 && bytes[0] == 255 && bytes[1] == 216) b = jpeg(bytes, len, *remaining);
    /* libwebp also accepts bare VP8 chunks. Require a WebP container. */
    else if (len >= 12 && !memcmp(bytes, "RIFF", 4) && !memcmp(bytes + 8, "WEBP", 4))
        b = webp(bytes, len, *remaining);
    if (b) *remaining -= b->w * b->h * 4;
    return b;
}
