/* Only reached after the renderer's system-call filter is active. Decode
 * into a bounded, unassociated ARGB buffer owned by this navigation. */
#include "browser.h"
#include <ft2build.h>
#include FT_OUTLINE_H
#include <math.h>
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

/* A static icon is one filled path. This is a closed grammar, not an XML
 * loader: no entities, references, styling, transforms or nested content.
 * Rasterize the outline with the same FreeType library used for glyphs. */
enum { ICON_BYTES = 8192, SIDE = 128, POINTS = 1024, CONTOURS = 64 };

static char *space(char *s) {
    return s + strspn(s, " \t\r\n");
}

static bool number(char **src, double *value) {
    char *p = *src;
    int sign = *p == '-' ? -1 : 1;
    if (*p == '-' || *p == '+') ++p;
    unsigned whole = strspn(p, "0123456789");
    if (whole > 4) return false;
    double n = 0;
    for (unsigned i = 0; i < whole; ++i) n = n * 10 + (*p++ - '0');
    if (*p == '.') {
        unsigned fraction = strspn(++p, "0123456789");
        if (fraction > 6 || (!whole && !fraction)) return false;
        double scale = 1;
        for (unsigned i = 0; i < fraction; ++i) n += (*p++ - '0') / (scale *= 10);
    } else if (!whole) return false;
    *value = sign * n;
    *src = p;
    return true;
}

/* Approximate a minor circular arc of at most 90 degrees by a cubic.
 * With t = cot(angle/2), controls are displaced along each tangent by
 * 4/3 radius * tan(angle/4). Positive sweep is clockwise in SVG space. */
static bool arc(double a[7], double x, double y) {
    double dx = a[5] - x, dy = a[6] - y, d2 = dx*dx + dy*dy;
    double r2 = a[0]*a[0];
    if (a[0] <= 0 || a[1] != a[0] || a[2] || a[3] || d2 < 1e-12 || d2 > 2*r2)
        return false;
    double t = sqrt(4*r2/d2 - 1);
    /* tan(angle/4) = 1 / (csc(angle/2) + cot(angle/2)). */
    double k = 2 / (3 * (sqrt(1 + t*t) + t));
    double u = k * t, v = a[4] ? k : -k;
    a[0] = x + u*dx + v*dy;
    a[1] = y + u*dy - v*dx;
    a[2] = a[5] - u*dx + v*dy;
    a[3] = a[6] - u*dy - v*dx;
    a[4] = a[5];
    a[5] = a[6];
    return true;
}

static bool outline(char *s, FT_Outline *o, unsigned height) {
    double x = 0, y = 0, sx = 0, sy = 0;
    int cmd = 0;
    long travel = 0;
    while (*(s = space(s))) {
        bool repeat = !strchr("MmLlHhVvCcAaZz", *s);
        if (!repeat) cmd = *s++;
        int op = cmd & ~32;
        bool rel = cmd != op;
        if (!cmd || (op != 'M' && (!o->n_contours || !o->n_points))) return false;
        if (op == 'Z') {
            x = sx;
            y = sy;
            cmd = 0;
            continue;
        }
        int args = op == 'A' ? 7 : op == 'C' ? 6 : (op == 'H' || op == 'V') ? 1 : 2;
        double a[7];
        for (int i = 0; i < args; ++i) {
            s = space(s);
            if ((i || repeat) && *s == ',') s = space(s + 1);
            if (op == 'A' && (i == 3 || i == 4)) {
                if (*s != '0' && *s != '1') return false;
                a[i] = *s++ - '0';
            } else if (!number(&s, &a[i])) return false;
        }
        if (op == 'M') {
            if (o->n_contours == CONTOURS) return false;
            ++o->n_contours;
            cmd = rel ? 'l' : 'L';
        } else if (op == 'H') a[1] = rel ? 0 : y;
        else if (op == 'V') { a[1] = a[0]; a[0] = rel ? 0 : x; }
        int points = op == 'C' || op == 'A' ? 3 : 1;
        if (op == 'A') {
            if (rel) { a[5] += x; a[6] += y; }
            if (!arc(a, x, y)) return false;
        } else if (rel) {
            for (int i = 0; i < points; ++i) { a[2*i] += x; a[2*i+1] += y; }
        }
        for (int i = 0; i < points; ++i) {
            int n = o->n_points;
            x = a[2*i];
            y = a[2*i+1];
            if (n == POINTS || fabs(x) > 2*SIDE || fabs(y) > 2*SIDE) return false;
            FT_Vector p = { (long)round(x*64), (long)round((height-y)*64) };
            /* Bound total control polygon length as well as point count. */
            if (op != 'M') {
                travel += labs(p.x - o->points[n-1].x) + labs(p.y - o->points[n-1].y);
                if (travel > 4096*64) return false;
            }
            o->points[n] = p;
            o->tags[n] = i+1 == points ? FT_CURVE_TAG_ON : FT_CURVE_TAG_CUBIC;
            o->contours[o->n_contours-1] = n;
            ++o->n_points;
        }
        if (op == 'M') { sx = x; sy = y; }
    }
    return o->n_points > 1;
}

typedef struct { unsigned w, h, rgb; char *path; } Icon;

static char *attributes(char *p, Icon *icon, bool root) {
    unsigned seen = 0;
    while (p != space(p)) {
        p = space(p);
        if (*p == '>' || *p == '/') break;
        char *name = p;
        p += strspn(p, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ");
        char *end = p;
        p = space(p);
        if (*p != '=') return NULL;
        *end = 0;
        p = space(p + 1);
        if (*p != '\'' && *p != '"') return NULL;
        char *value = p + 1;
        p = strchr(value, *p);
        if (!p) return NULL;
        *p++ = 0;
        unsigned bit;
        if (!strcmp(name, "fill")) {
            bit = 1;
            if (*value != '#' || strlen(value + 1) != 6 ||
                strspn(value + 1, "0123456789abcdefABCDEF") != 6) return NULL;
            icon->rgb = strtoul(value + 1, NULL, 16);
        } else if (root && !strcmp(name, "viewBox")) {
            bit = 2;
            double box[4];
            for (int i = 0; i < 4; ++i) {
                if (i && value == space(value)) return NULL;
                value = space(value);
                if (!number(&value, box+i)) return NULL;
            }
            if (*space(value) || box[0] || box[1] || box[2] < 1 || box[2] > SIDE ||
                box[3] < 1 || box[3] > SIDE) return NULL;
            icon->w = box[2];
            icon->h = box[3];
            if (icon->w != box[2] || icon->h != box[3]) return NULL;
        } else if (root && !strcmp(name, "xmlns") &&
                   !strcmp(value, "http://www.w3.org/2000/svg")) bit = 4;
        else if (root && !strcmp(name, "role") && !strcmp(value, "img")) bit = 8;
        else if (!root && !strcmp(name, "d")) { bit = 16; icon->path = value; }
        else return NULL;
        if (seen & bit) return NULL;
        seen |= bit;
    }
    if (root) return *p == '>' && icon->w ? space(p + 1) : NULL;
    return !strncmp(p, "/>", 2) && icon->path ? space(p + 2) : NULL;
}

static Bitmap *icon(const unsigned char *bytes, size_t len, size_t cap) {
    char text[ICON_BYTES + 1];
    if (len > ICON_BYTES || memchr(bytes, 0, len) || memchr(bytes, '&', len)) return NULL;
    memcpy(text, bytes, len);
    text[len] = 0;
    Icon info = {0};
    char *p = space(text);
    if (strncmp(p, "<svg", 4) || !(p = attributes(p + 4, &info, true))) return NULL;
    if (!strncmp(p, "<title>", 7)) {
        p = strchr(p + 7, '<');
        if (!p || strncmp(p, "</title>", 8)) return NULL;
        p = space(p + 8);
    }
    if (strncmp(p, "<path", 5) || !(p = attributes(p + 5, &info, false)) ||
        strncmp(p, "</svg>", 6) || *space(p + 6)) return NULL;
    FT_Vector points[POINTS];
    char tags[POINTS];
    short ends[CONTOURS];
    /* Some FreeType versions use unsigned char and unsigned short here. */
    FT_Outline o = { .points = points, .tags = (void *)tags, .contours = (void *)ends };
    if (!outline(info.path, &o, info.h) || FT_Outline_Check(&o)) return NULL;
    Bitmap *b = allocate(info.w, info.h, cap);
    if (!b) return NULL;
    /* Reuse the first quarter of the output for coverage, expand backwards. */
    unsigned n = info.w * info.h;
    unsigned char *alpha = memset(b + 1, 0, n);
    FT_Bitmap mask = { .rows = info.h, .width = info.w, .pitch = info.w, .buffer = alpha,
                       .num_grays = 256, .pixel_mode = FT_PIXEL_MODE_GRAY };
    FT_Library library;
    if (FT_Init_FreeType(&library)) { free(b); return NULL; }
    FT_Error error = FT_Outline_Get_Bitmap(library, &o, &mask);
    FT_Done_FreeType(library);
    if (error) { free(b); return NULL; }
    for (unsigned i = n; i-- > 0;)
        PTR(uint32_t, b->pixels)[i] = ((uint32_t)alpha[i] << 24) | info.rgb;
    return b;
}

Bitmap *decode_image(const unsigned char *bytes, size_t len, size_t *remaining) {
    Bitmap *b = NULL;
    if (len >= 8 && !png_sig_cmp(bytes, 0, 8)) b = png(bytes, len, *remaining);
    else if (len >= 2 && bytes[0] == 255 && bytes[1] == 216) b = jpeg(bytes, len, *remaining);
    /* libwebp also accepts bare VP8 chunks. Require a WebP container. */
    else if (len >= 12 && !memcmp(bytes, "RIFF", 4) && !memcmp(bytes + 8, "WEBP", 4))
        b = webp(bytes, len, *remaining);
    else if (len && len <= ICON_BYTES) b = icon(bytes, len, *remaining);
    if (b) *remaining -= b->w * b->h * 4;
    return b;
}
