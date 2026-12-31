#pragma once
#include "browser.h"
#include <stdio.h>

/* Renderer -> parent, never directly to the client. Only the parent issues
 * references, serializes JSON, or reports a URL, history or image size. */
#define CONTROL_CAP 24u
#define VIEWPORT_START UINT32_MAX
enum Role { LINK, BUTTON, TEXTBOX, CHECKBOX, RADIO };
enum State { DISABLED = 1, FOCUSED = 2, EDITABLE = 4, CHECKED = 8, REQUIRED = 16,
             EXPANDED = 32, COLLAPSED = 64, TRUNCATED = 128 };
typedef struct {
    unsigned node, role, state, x, y, w, h;
    char id[96], name[96], label[256], value[URL_CAP + 1]; /* href for links */
} Control;
typedef struct {
    unsigned offset, next, count, current, matches, truncated;
    char text[8192];
    Control controls[CONTROL_CAP];
} Observation;

bool observe(const Doc *d, unsigned offset, const Match *match);
bool form_hints(const Doc *d);
bool print_form_plan(Page *p, unsigned revision);
Draw *reference_draw(const Doc *d, unsigned node);
void json_quote(FILE *f, Word p, Word len);
