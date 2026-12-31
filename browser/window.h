#pragma once
#include "session.h"
#include "font.h"
#include "presenter.h"
#include <SDL.h>

enum { TABS = 8, MARKS = 16, STRIP = 38, BAR = 90, STATUS = 26, TRACK = 10 };
enum { PAGE_MODE, ADDRESS_MODE, FIND_MODE };

typedef struct {
    Access access;
    atomic_bool cancel, done;
    SDL_Thread *thread;
    unsigned action, width, height;
    char url[URL_CAP], error[MAX_TITLE];
    Page *result;
} Job;

typedef struct {
    Tab tab;
    Job *job;
    char note[MAX_TITLE];
    int zoom;
} Slot;

typedef struct {
    SDL_Window *win;
    Presenter *presenter;
    SDL_Cursor *pointer, *text, *arrow;
    int root, width, height, selected, count, mouse_x, mouse_y;
    int mode, drag, nmarks, press_x, press_y;
    bool quit, dirty, online, all, menu, select_input, pressed, selecting;
    const char *home;
    char input[URL_CAP], query[129], marks[MARKS][URL_CAP];
    size_t caret;
    Slot *tabs[TABS];
    pid_t vault_pid;
    char vault[URL_CAP];
    Doc canvas;
    Fonts *fonts;
    uint32_t *frame;
    size_t allocated;
} Window;

static inline Slot *active(Window *w) { return w->tabs[w->selected]; }
static inline int viewport(Window *w) { return w->height - BAR - STATUS; }
static inline int view_width(Window *w) { return w->width - TRACK; }
static inline int tab_width(Window *w) {
    int value = (w->width - 90) / w->count;
    return value > 222 ? 222 : value;
}
static inline int address_width(Window *w) { return w->width - 154 - 120; }
int mark_for(Window *w, const char *url);
int thumb(Window *w, int *height);
bool present_window(Window *w);
