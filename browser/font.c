#include "font.h"
#include <ft2build.h>
#include FT_FREETYPE_H
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { GLYPHS = 16384, CACHE = 16 * 1024 * 1024, FACES = 9 };
struct Fonts {
    Atlas requests;
    Word keys[GLYPHS], supplied, used;
    uint32_t slots[65536];
    Glyph glyphs[GLYPHS];
    FT_Library library;
    FT_Face face[FACES];
    unsigned char *storage[FACES];
    unsigned char coverage[CACHE];
};

static bool load_font(Fonts *f, int index, const char *path) {
    FILE *src = fopen(path, "rb");
    if (!src) return false;
    unsigned char *mem = NULL;
    long len = 0;
    if (!fseek(src, 0, SEEK_END)) len = ftell(src);
    if (len > 0 && len <= 4 << 20 && !fseek(src, 0, SEEK_SET)) mem = malloc(len);
    bool ok = mem && fread(mem, 1, len, src) == (size_t)len &&
              !FT_New_Memory_Face(f->library, mem, len, 0, &f->face[index]);
    fclose(src);
    if (ok) f->storage[index] = mem;
    else free(mem);
    return ok;
}

Fonts *open_fonts(Doc *doc) {
    static const char *dirs[] = {"liberation", "truetype/liberation2", "truetype/liberation"};
    static const char *style[] = {"Regular", "Bold", "Italic", "BoldItalic"};
    Fonts *f = calloc(1, sizeof(*f));
    if (!f || FT_Init_FreeType(&f->library)) { free(f); return NULL; }
    for (int i = 0; i < 8; ++i) {
        for (size_t j = 0; j < sizeof(dirs)/sizeof(*dirs); ++j) {
            char path[256];
            snprintf(path, sizeof(path), "/usr/share/fonts/%s/Liberation%s-%s.ttf",
                     dirs[j], i & 4 ? "Mono" : "Sans", style[i & 3]);
            if (load_font(f, i, path)) break;
        }
    }
    if (!f->face[0]) { close_fonts(f); return NULL; }
    if (!load_font(f, 8, "/usr/share/fonts/TTF/DejaVuSans.ttf"))
        load_font(f, 8, "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf");
    f->requests = (Atlas){ .slots = W(f->slots), .keys = W(f->keys), .glyphs = W(f->glyphs) };
    FT_Face mono = f->face[4];
    if (mono && FT_IS_FIXED_WIDTH(mono) && mono->units_per_EM &&
        !FT_Load_Char(mono, '0', FT_LOAD_NO_SCALE | FT_LOAD_NO_HINTING)) {
        FT_Pos advance = mono->glyph->metrics.horiAdvance;
        if (advance > 0 && advance <= 2 * mono->units_per_EM)
            f->requests.mono = (advance * 1000 + mono->units_per_EM / 2) / mono->units_per_EM;
    }
    doc->fonts = W(&f->requests);
    return f;
}

void close_fonts(Fonts *f) {
    if (!f) return;
    for (int i = 0; i < FACES; ++i) {
        if (f->face[i]) FT_Done_Face(f->face[i]);
        free(f->storage[i]);
    }
    FT_Done_FreeType(f->library);
    free(f);
}

/* The Form engine emits a bounded append-only batch. Materialize only new
 * keys and signal whether metrics changed, so layout can converge. */
int supply_glyphs(Fonts *f) {
    if (f->requests.count > GLYPHS) return -1;
    if (f->supplied == f->requests.count) return 0;
    while (f->supplied < f->requests.count) {
        Word key = f->keys[f->supplied];
        unsigned c = key & 0x1fffff, pixels = (key >> 21) & 255;
        unsigned index = (key >> 29) & 7;
        if (!pixels || pixels > 128) return -1;
        FT_Face face = f->face[index] ? f->face[index] : f->face[0];
        if (c == '\t') c = ' ';
        if (!FT_Get_Char_Index(face, c) && f->face[8]) face = f->face[8];
        if (FT_Set_Pixel_Sizes(face, 0, pixels) ||
            FT_Load_Char(face, c, FT_LOAD_RENDER | FT_LOAD_TARGET_NORMAL)) return -1;
        FT_GlyphSlot slot = face->glyph;
        FT_Bitmap *bm = &slot->bitmap;
        Word n = (Word)bm->width * bm->rows;
        if (f->used + n > CACHE || (n && (bm->pixel_mode != FT_PIXEL_MODE_GRAY ||
            bm->pitch < (int)bm->width))) return -1;
        unsigned char *dst = f->coverage + f->used;
        for (unsigned i = 0; n && i < bm->rows; ++i)
            memcpy(dst + i * bm->width, bm->buffer + i * bm->pitch, bm->width);
        int baseline = (int)((face->size->metrics.ascender + face->size->metrics.descender) / 128)
                       + (int)pixels / 2;
        f->glyphs[f->supplied++] = (Glyph){ W(dst), bm->width, bm->rows,
            1024 + slot->bitmap_left, 1024 + baseline - slot->bitmap_top,
            (Word)(slot->advance.x + 32) >> 6 };
        f->used += n;
    }
    return 1;
}
