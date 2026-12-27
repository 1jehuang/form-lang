/* Disposable x86-64 guest only. The launcher owns Xvfb readiness and timeout. */
#include <xcb/xcb.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { W = 32, H = 24, BASE = 0x1759ae, INSET = 0xe83647 };

static int compatible(const xcb_setup_t *setup, const xcb_screen_t *screen)
{
    if (screen->width_in_pixels < W || screen->height_in_pixels < H ||
        screen->root_depth != 24 || setup->image_byte_order != XCB_IMAGE_ORDER_LSB_FIRST)
        return 0;
    xcb_format_iterator_t f = xcb_setup_pixmap_formats_iterator(setup);
    while (f.rem && f.data->depth != 24) xcb_format_next(&f);
    if (!f.rem || f.data->bits_per_pixel != 32 || f.data->scanline_pad != 32)
        return 0;
    for (xcb_depth_iterator_t d = xcb_screen_allowed_depths_iterator(screen);
         d.rem; xcb_depth_next(&d)) {
        if (d.data->depth != 24) continue;
        for (xcb_visualtype_iterator_t i = xcb_depth_visuals_iterator(d.data);
             i.rem; xcb_visualtype_next(&i)) {
            const xcb_visualtype_t *v = i.data;
            if (v->visual_id == screen->root_visual)
                return v->_class == XCB_VISUAL_CLASS_TRUE_COLOR &&
                       v->red_mask == 0xff0000 && v->green_mask == 0xff00 &&
                       v->blue_mask == 0xff;
        }
    }
    return 0;
}

int main(void)
{
    xcb_connection_t *c = xcb_connect(":17", NULL);
    xcb_generic_error_t *err = NULL;
    xcb_get_image_reply_t *image = NULL;
    const char *stage = "connect";
    unsigned base = 0, inset = 0;
    if (!c || xcb_connection_has_error(c)) goto fail;
    stage = "setup";
    const xcb_setup_t *setup = xcb_get_setup(c);
    if (!setup || setup->status != 1 || setup->protocol_major_version != 11) goto fail;
    xcb_screen_iterator_t screens = xcb_setup_roots_iterator(setup);
    const xcb_screen_t *s = screens.data;
    if (!screens.rem || !compatible(setup, s)) goto fail;

    xcb_window_t win = xcb_generate_id(c);
    xcb_gcontext_t gc = xcb_generate_id(c);
    const xcb_rectangle_t full = {0, 0, W, H}, box = {5, 3, 17, 13};
    const uint32_t blue = BASE, red = INSET;
#define CHECK(op, ...) do { \
    stage = #op; \
    err = xcb_request_check(c, xcb_##op##_checked(c, __VA_ARGS__)); \
    if (err || xcb_connection_has_error(c)) goto fail; \
} while (0)
    CHECK(create_window, 24, win, s->root, 0, 0, W, H, 0,
          XCB_WINDOW_CLASS_INPUT_OUTPUT, s->root_visual, 0, NULL);
    CHECK(map_window, win);
    CHECK(create_gc, gc, win, XCB_GC_FOREGROUND, &blue);
    CHECK(poly_fill_rectangle, win, gc, 1, &full);
    CHECK(change_gc, gc, XCB_GC_FOREGROUND, &red);
    CHECK(poly_fill_rectangle, win, gc, 1, &box);

    stage = "get_image";
    image = xcb_get_image_reply(c, xcb_get_image(c, XCB_IMAGE_FORMAT_Z_PIXMAP,
                                win, 0, 0, W, H, 0xffffff), &err);
    if (err || !image || image->response_type != 1 || image->depth != 24 ||
        image->visual != s->root_visual || image->length != W * H ||
        xcb_get_image_data_length(image) != W * H * 4) goto fail;
    const uint8_t *data = xcb_get_image_data(image);
    for (int y = 0; y < H; ++y) {
        for (int x = 0; x < W; ++x) {
            uint32_t pixel;
            memcpy(&pixel, data + 4 * (y * W + x), sizeof pixel);
            pixel &= 0xffffff; /* Depth 24 leaves the high byte undefined. */
            unsigned expected = x >= 5 && x < 22 && y >= 3 && y < 16 ? INSET : BASE;
            if (pixel != expected) {
                fprintf(stderr, "X11 (%d,%d) got %06x expected %06x\n", x, y, pixel, expected);
                stage = "pixels";
                goto fail;
            }
            if (pixel == BASE) ++base;
            else ++inset;
        }
    }
    CHECK(free_gc, gc);
    CHECK(destroy_window, win);
    free(image);
    xcb_disconnect(c);
    printf("X11 display=:17 depth=24 TrueColor 32x24 base=%u inset=%u verified=%u\n",
           base, inset, base + inset);
    return 0;
fail:
    fprintf(stderr, "X11 %s failed: protocol=%u connection=%d\n", stage,
            err ? (unsigned)err->error_code : 0u, c ? xcb_connection_has_error(c) : -1);
    free(err);
    free(image);
    if (c) xcb_disconnect(c);
    return 1;
}
