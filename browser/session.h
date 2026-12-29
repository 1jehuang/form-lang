#pragma once
#include "browser.h"

enum Direction { VISIT, BACK, FORWARD, RELOAD };

typedef struct {
    /* History.form: three-word header and 64 (scroll, char[4096]) slots. */
    Word history[3 + 64 * (1 + URL_CAP / sizeof(Word))];
    Page *page;
} Tab;

bool location(Tab *tab, unsigned action, const char *ref, char *out);
bool commit(Tab *tab, unsigned action, Page *next);
bool fragment(Tab *tab, unsigned action, const char *url);
bool same_document(Tab *tab, unsigned action, const char *url);
