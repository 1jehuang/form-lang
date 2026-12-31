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

/* The headless CLI and a single phone connection drive the same tab. */
typedef struct {
    Tab tab;
    int root;
    bool online, mobile;
    unsigned w, h;
    char error[MAX_TITLE];
} Driver;

bool pair(const char *s, unsigned *a, unsigned *b, char sep);
bool visit(Driver *d, unsigned action, const char *ref);
bool step(Driver *d, const char *text);
int mobile_session(Driver *d, const char *home);
