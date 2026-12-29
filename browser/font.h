#pragma once
#include "browser.h"

/* Byte coverage only. FreeType does not position text, construct a display
 * list, blend a pixel, parse markup or receive a page-controlled file. */
typedef struct Fonts Fonts;
Fonts *open_fonts(Doc *doc);
void close_fonts(Fonts *fonts);
int supply_glyphs(Fonts *fonts);
