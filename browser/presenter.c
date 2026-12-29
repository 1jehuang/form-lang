/* No GPU or EGL is required. SDL delivers input and the Wayland desktop
 * shell, but some SDL Wayland backends do not provide window framebuffers.
 * Attach the actual software-rendered XRGB bytes using wl_shm instead. */
#include "presenter.h"
#include <SDL_syswm.h>
#include <wayland-client.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef struct {
    struct wl_buffer *buffer;
    void *pixels;
    int w, h;
    bool busy;
} Frame;

struct Presenter {
    SDL_Window *window;
    struct wl_display *display;
    struct wl_surface *surface;
    struct wl_event_queue *queue;
    struct wl_shm *shm;
    Frame frames[3];
};

static void global(void *ctx, struct wl_registry *registry, uint32_t name,
                   const char *interface, uint32_t version) {
    Presenter *p = ctx;
    if (version && !strcmp(interface, "wl_shm") && !p->shm)
        p->shm = wl_registry_bind(registry, name, &wl_shm_interface, 1);
}
static void removed(void *ctx, struct wl_registry *registry, uint32_t name) {
    (void)ctx; (void)registry; (void)name;
}
static const struct wl_registry_listener discovery = {global, removed};

static void released(void *ctx, struct wl_buffer *buffer) {
    (void)buffer;
    ((Frame *)ctx)->busy = false;
}
static const struct wl_buffer_listener release = {released};

static void dispose(Frame *f) {
    if (f->buffer) wl_buffer_destroy(f->buffer);
    if (f->pixels) munmap(f->pixels,(size_t)f->w * f->h * 4);
    *f = (Frame){0};
}

static bool prepare(Presenter *p, Frame *f, int w, int h) {
    if (f->w == w && f->h == h) return true;
    dispose(f);
    int bytes = w * h * 4;
    int fd = memfd_create("form-frame", MFD_CLOEXEC);
    if (fd < 0) return false;
    if (ftruncate(fd, bytes)) { close(fd); return false; }
    void *pixels = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (pixels == MAP_FAILED) { close(fd); return false; }
    struct wl_shm_pool *pool = wl_shm_create_pool(p->shm, fd, bytes);
    close(fd);
    if (!pool) { munmap(pixels,bytes); return false; }
    struct wl_buffer *buffer = wl_shm_pool_create_buffer(pool,0,w,h,w*4,WL_SHM_FORMAT_XRGB8888);
    wl_shm_pool_destroy(pool);
    if (!buffer) { munmap(pixels,bytes); return false; }
    *f = (Frame){buffer,pixels,w,h,false};
    return wl_buffer_add_listener(buffer,&release,f) == 0;
}

Presenter *open_presenter(SDL_Window *window) {
    Presenter *p = calloc(1,sizeof *p);
    if (!p) return NULL;
    p->window = window;
    if (strcmp(SDL_GetCurrentVideoDriver(),"wayland")) return p;
    SDL_SysWMinfo info = {0};
    SDL_VERSION(&info.version);
    if (!SDL_GetWindowWMInfo(window,&info) || info.subsystem != SDL_SYSWM_WAYLAND) goto fail;
    p->display = info.info.wl.display;
    p->surface = info.info.wl.surface;
    p->queue = wl_display_create_queue(p->display);
    if (!p->queue || !p->surface) goto fail;
    struct wl_registry *registry = wl_display_get_registry(p->display);
    if (!registry) goto fail;
    wl_proxy_set_queue((struct wl_proxy *)registry,p->queue);
    wl_registry_add_listener(registry,&discovery,p);
    int rc = wl_display_roundtrip_queue(p->display,p->queue);
    wl_registry_destroy(registry);
    if (rc >= 0 && p->shm) return p;
fail:
    close_presenter(p);
    SDL_SetError("Wayland shared memory is unavailable");
    return NULL;
}

void close_presenter(Presenter *p) {
    if (!p) return;
    for (int i = 0; i < 3; ++i) dispose(&p->frames[i]);
    if (p->shm) wl_shm_destroy(p->shm);
    if (p->queue) wl_event_queue_destroy(p->queue);
    free(p);
}

bool submit_frame(Presenter *p, uint32_t *pixels, int width, int height) {
    if (!p->surface) {
        SDL_Surface *s = SDL_GetWindowSurface(p->window);
        if (!s) return false;
        if (width > s->w || height > s->h) return true; /* pending resize */
        if (SDL_MUSTLOCK(s) && SDL_LockSurface(s)) return false;
        int rc = SDL_ConvertPixels(width,height,SDL_PIXELFORMAT_RGB888,pixels,width * 4,
                                   s->format->format,s->pixels,s->pitch);
        if (SDL_MUSTLOCK(s)) SDL_UnlockSurface(s);
        return !rc && !SDL_UpdateWindowSurface(p->window);
    }
    if (wl_display_dispatch_queue_pending(p->display,p->queue) < 0) return false;
    for (int attempt = 0; attempt < 2; ++attempt) {
        for (int i = 0; i < 3; ++i) {
            Frame *f = &p->frames[i];
            if (f->busy) continue;
            if (!prepare(p,f,width,height)) return false;
            memcpy(f->pixels,pixels,(size_t)width * height * 4);
            f->busy = true;
            wl_surface_attach(p->surface,f->buffer,0,0);
            wl_surface_damage(p->surface,0,0,width,height);
            wl_surface_commit(p->surface);
            return wl_display_flush(p->display) >= 0 || errno == EAGAIN;
        }
        if (wl_display_roundtrip_queue(p->display,p->queue) < 0) return false;
    }
    /* An occluded surface may retain all buffers. Never write a busy one. */
    return true;
}
