#pragma once
#include "bridge.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdatomic.h>
#include <sys/types.h>

#define W(p) ((Word)(uintptr_t)(p))
#define PTR(type, a) ((type *)(uintptr_t)(a))
#define STR(a) PTR(char, a)
#define URL_CAP 4096
#define INPUT_CAP (1024u * 1024u)
#define NODE_CAP 16384u
#define ASSET_CAP (2u * INPUT_CAP)
#define MAX_WIDTH 4096u
#define MAX_HEIGHT 3072u
#define MAX_DUMP (8u * INPUT_CAP)
#define CLIP_CAP 65536u
#define MAX_TITLE 256
#define MIN_WIDTH 160u
#define MIN_HEIGHT 96u

/* Only value messages and XRGB pixels cross the renderer boundary. */
#define DEFER_PAINT (1u << 31) /* Only on the initial OPEN or WEB_DOCUMENT. */
enum Operation { OPEN, RESIZE, SCROLL, TAB, ACTIVATE, CLICK, HOVER, FRAGMENT,
                 INSERT, ERASE, REPLACE, DUMP, FIND, WEB_DOCUMENT,
                 PICK_TEXT, EXTEND_TEXT, ALL_TEXT, CLEAR_TEXT, COPY_TEXT, LINK_AT,
                 OBSERVE, CAPTURE, CLICK_REF, FOCUS_REF, FILL_REF, FORM_PLAN,
                 PAN_LEFT, PAN_RIGHT };
enum Response { FRAME, FAILURE, STYLESHEET, IMAGE, INSPECT, UNCHANGED, TEXT_REPLY,
                STATE, REFUSED, OBSERVATION, FORM_HINTS };
typedef struct {
    unsigned op, a, b, len;
} Command;
typedef struct {
    unsigned kind, top, bottom, cursor, editing, nodes, draws, bytes, submission, hovering, button;
    char title[MAX_TITLE], target[URL_CAP], status[MAX_TITLE];
} Reply;

typedef struct {
    size_t len;
    unsigned char *data;
} Buffer;

typedef struct {
    int root;
    bool online, bundled, deferred;
    atomic_bool *cancel;
    unsigned requests, http_failure;
    size_t bytes;
} Access;

typedef struct {
    pid_t pid;
    int fd;
    unsigned w, h;
    bool updated, deferred, refused;
    Reply info;
    char url[URL_CAP];
    uint32_t *pixels;
} Page;

bool receive(int fd, void *data, size_t n);
bool send_all(int fd, const void *data, size_t n);
void label(char *dest, size_t size, const char *src);
int renderer(void);
bool restrict_renderer(bool *limited);
Bitmap *decode_image(const unsigned char *bytes, size_t len, size_t *remaining);
bool inspect(const Doc *doc);
bool print_inspection(Page *page, const char *data, size_t len);
bool copy_selection(Page *page, bool field, char out[CLIP_CAP]);
int gui(const char *home, int root, bool online, unsigned w, unsigned h);
int run_browser(int argc, char **argv);
Buffer resource(Access *access, char *url, unsigned kind, char *error);
Page *load_page(Access *access, const char *url, unsigned w, unsigned h, char *error);
void close_page(Page *page);
bool event(Page *page, Command cmd, const void *data);
Buffer encode_frame(const uint32_t *pixels, unsigned width, unsigned height);
bool snapshot(Page *page, const char *output);
extern const char *executable;
