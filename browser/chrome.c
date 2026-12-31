/* The shell uses the same glyph requests and Form drawing procedures as
 * the page. Its surface and trusted controls never enter the renderer. */
#include "window.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { WHITE = 0xffffff, INK = 0x18283f, MUTED = 0x56687e, BLUE = 0x245dd9,
       STRIP_BG = 0xe6ebf3, PALE = 0xf0f3f8, RULE = 0xdce3ec };

static void rect(Window *w, int x, int y, int width, int height, int r, unsigned fill) {
    if (width <= 0 || height <= 0 || x < 0 || y < 0) return;
    Node n = {.fill = fill, .radius = r};
    Draw box = {.x = x, .y = y, .w = width, .h = height, .node = W(&n)};
    brBox(W(&w->canvas), W(&box));
}

static void stroke(Window *w, int x, int y, int dx, int dy, int len, unsigned rgb) {
    for (int i = 0; i < len; ++i) {
        brFill(W(&w->canvas), x, y, 2, 2, rgb);
        x += dx; y += dy;
    }
}

static int text(Window *w, int x, int y, int width, int size, unsigned rgb,
                bool bold, const char *s) {
    if (width <= 0 || !s) return 0;
    Doc *d = &w->canvas;
    Node n = {.font=size, .face=bold};
    const char *p = s, *stop = s + strlen(s);
    int used = 0;
    while (p < stop) {
        Word unit = brUtf(W(p), W(stop)) >> 32;
        int next = brMeasure(W(d), W(&n), W(p), unit);
        if (used + next > width) break;
        used += next;
        p += unit;
    }
    Draw run = {.x=x, .y=y, .h=size};
    brText(W(d), W(&n), W(s), p - s, W(&run), rgb);
    return used;
}

static bool over(Window *w, int x, int y, int width, int height) {
    return w->mouse_x >= x && w->mouse_x < x + width &&
           w->mouse_y >= y && w->mouse_y < y + height;
}

static void cross(Window *w, int x, int y, int rgb) {
    stroke(w,x-4,y-4,1,1,9,rgb);
    stroke(w,x-4,y+4,1,-1,9,rgb);
}

static void emblem(Window *w, int x, int y) {
    rect(w,x,y,20,20,6,BLUE);
    rect(w,x+5,y+4,10,3,1,WHITE);
    rect(w,x+5,y+9,7,3,1,WHITE);
    rect(w,x+5,y+4,3,12,1,WHITE);
}

static void strip(Window *w) {
    rect(w,0,0,w->width,STRIP,0,STRIP_BG);
    emblem(w,13,10);
    int x = 44, width = tab_width(w);
    for (int i = 0; i < w->count; ++i, x += width) {
        Slot *s = w->tabs[i];
        Page *p = s->tab.page;
        const char *title = s->job ? "Loading..." : !p ? "New tab" :
                            *p->info.title ? p->info.title : p->url;
        if (i == w->selected) {
            rect(w,x,6,width-1,40,10,WHITE);
        } else if (over(w,x,0,width,STRIP)) {
            rect(w,x,6,width-1,30,9,PALE);
        } else rect(w,x+width-1,13,1,17,0,0xc7d0de);
        int label_width = width > 80 ? width-43 : width-16;
        text(w,x+12,15,label_width,13,i == w->selected ? INK : MUTED,i == w->selected,title);
        if (width > 80) cross(w,x+width-18,21,MUTED);
    }
    if (w->count < TABS) {
        if (over(w,x,0,36,STRIP)) rect(w,x+4,7,28,28,8,0xd2dce9);
        rect(w,x+11,20,14,2,0,INK);
        rect(w,x+17,14,2,14,0,INK);
    }
}

static void controls(Window *w, Slot *s) {
    int y = STRIP + 25;
    rect(w,0,STRIP,w->width,BAR-STRIP,0,WHITE);
    for (int i = 0; i < 4; ++i) {
        int x = 24 + i*36;
        if (over(w,x-17,y-16,34,32)) rect(w,x-16,y-16,32,32,10,PALE);
        if (i < 2) {
            unsigned ink = brPeek(W(s->tab.history), i+1) ? INK : 0xb8c3d1;
            int dir = i ? -1 : 1;
            rect(w,x-7,y,16,2,0,ink);
            stroke(w,x-7*dir,y,dir,-1,7,ink);
            stroke(w,x-7*dir,y,dir,1,7,ink);
        } else if (i == 2) {
            if (s->job) cross(w,x,y,INK);
            else {
                rect(w,x-7,y-7,16,16,8,INK);
                rect(w,x-5,y-5,12,12,6,WHITE);
                rect(w,x+3,y-7,7,7,0,WHITE);
                stroke(w,x+3,y-3,1,0,5,INK);
                stroke(w,x+7,y-3,0,-1,5,INK);
            }
        } else {
            stroke(w,x-8,y,1,-1,9,INK); stroke(w,x,y-8,1,1,9,INK);
            rect(w,x-5,y,2,8,0,INK); rect(w,x+5,y,2,8,0,INK);
            rect(w,x-5,y+6,12,2,0,INK);
        }
    }
}

static void address(Window *w, Slot *s) {
    Page *p = s->tab.page;
    int x = 154, y = STRIP + 7, width = address_width(w);
    bool editing = w->mode != PAGE_MODE;
    const char *str = editing ? w->input : p ? p->url : "Enter a page address";
    rect(w,x,y,width,36,18,editing ? BLUE : PALE);
    if (editing) rect(w,x+2,y+2,width-4,32,16,WHITE);
    if (w->mode == FIND_MODE) text(w,x+12,y+11,35,13,BLUE,true,"Find");
    else {
        rect(w,x+13,y+12,12,12,6,p && p->url[0] != '/' ? 0x148873 : BLUE);
        rect(w,x+16,y+15,6,6,3,editing ? WHITE : PALE);
    }
    x += w->mode == FIND_MODE ? 48 : 34;
    width -= w->mode == FIND_MODE ? 62 : 47;
    Node n = {.font=15};
    int caret = 0;
    if (editing) {
        caret = brMeasure(W(&w->canvas), W(&n), W(str), w->caret);
        while (caret >= width && str < w->input + w->caret) {
            Word len = brUtf(W(str), W(w->input + w->caret)) >> 32;
            caret -= brMeasure(W(&w->canvas), W(&n), W(str), len);
            str += len;
        }
        if (w->all) rect(w,x,y+7,caret,22,2,0xcde0ff);
    }
    text(w,x,y+10,width,15,INK,false,str);
    if (editing && !w->all) rect(w,x+caret,y+8,1,20,0,BLUE);
    int right = w->width;
    for (int i=0; i<3; ++i) {
        int left = right-116+i*36;
        if (over(w,left,y,36,36)) rect(w,left+2,y+2,32,32,9,PALE);
    }
    x = right-98; y += 17;
    rect(w,x-8,y-8,14,14,7,INK); rect(w,x-6,y-6,10,10,5,WHITE);
    stroke(w,x+4,y+4,1,1,5,INK);
    x += 36;
    bool marked = p && mark_for(w,p->url) >= 0;
    int ink = marked ? BLUE : INK;
    rect(w,x-5,y-7,12,16,2,ink);
    if (!marked) rect(w,x-3,y-5,8,12,1,WHITE);
    for (int i=0; i<4; ++i) rect(w,x-i,y+5+i,2+2*i,1,0,WHITE);
    x += 36;
    for (int i=-1; i<=1; ++i) rect(w,x-7,y+i*5,16,2,0,INK);
    rect(w,0,BAR-1,w->width,1,0,RULE);
}

int mark_for(Window *w, const char *url) {
    for (int i = 0; i < w->nmarks; ++i) if (!strcmp(w->marks[i],url)) return i;
    return -1;
}

int thumb(Window *w, int *height) {
    Page *p = active(w)->tab.page;
    int h = viewport(w);
    *height = 0;
    if (!p || p->info.bottom <= p->h) return BAR;
    *height = (Word)h * p->h / p->info.bottom;
    if (*height < 22) *height = 22;
    unsigned max = p->info.bottom - p->h;
    unsigned pos = p->info.top > max ? max : p->info.top;
    return BAR + (Word)pos * (h - *height) / max;
}

static void chrome(Window *w) {
    Slot *s = active(w);
    Page *p = s->tab.page;
    strip(w);
    controls(w,s);
    address(w,s);
    int bottom = w->height - STATUS;
    rect(w,0,bottom,w->width,STATUS,0,0xf7f9fc);
    rect(w,0,bottom,w->width,1,0,RULE);
    const char *message = *s->note ? s->note : s->job ? "Loading..." : !p ? "" :
        *p->info.status ? p->info.status : p->url[0] == '/' ? "Local page" :
        p->info.editing ? "HTTPS   /   Search text is sent in the URL. Use public data only." :
        "HTTPS   /   Scripts off";
    text(w,13,bottom+7,w->width-139,12,*s->note ? 0xb13d34 : MUTED,false,message);
    char zoom[48];
    snprintf(zoom,sizeof zoom,"%d%%    /    Form",s->zoom);
    text(w,w->width-104,bottom+7,100,12,MUTED,true,zoom);
    int h, y = thumb(w,&h);
    rect(w,w->width-TRACK,BAR,TRACK,viewport(w),0,0xf3f5f8);
    if (h) rect(w,w->width-8,y,6,h,3,w->drag >= 0 ? MUTED : 0xb9c3d0);
    if (w->menu) {
        int left = w->width-316, count = w->nmarks ? w->nmarks : 1;
        int extra = *w->vault ? 36 : 0;
        int height = 87+count*30+extra;
        rect(w,left,BAR-3,306,height,10,RULE);
        rect(w,left+1,BAR-2,304,height-2,9,WHITE);
        if (extra) {
            if (over(w,left+6,BAR,294,36)) rect(w,left+6,BAR+2,294,32,6,PALE);
            text(w,left+16,BAR+11,170,14,BLUE,true,"Review in Jcode Vault");
            text(w,left+205,BAR+12,90,12,MUTED,false,"Ctrl+Shift+J");
            rect(w,left+12,BAR+35,282,1,0,RULE);
        }
        text(w,left+16,BAR+extra+12,268,16,INK,true,"Saved this session");
        if (!w->nmarks) text(w,left+16,BAR+extra+45,271,14,MUTED,false,"Ctrl+D saves the current page.");
        for (int i = 0; i < w->nmarks; ++i) {
            int row = BAR+extra+36+30*i;
            if (over(w,left,row,305,30)) rect(w,left+6,row,292,30,6,PALE);
            text(w,left+16,row+7,271,14,BLUE,false,w->marks[i]);
        }
        text(w,left+16,BAR+height-33,275,12,MUTED,false,"Ctrl+L   Address      Ctrl+T   New tab");
    }
}

bool present_window(Window *w) {
    size_t n = (size_t)w->width * w->height * 4;
    if (n > w->allocated) {
        void *next = realloc(w->frame,n);
        if (!next) return false;
        w->frame = next;
        w->allocated = n;
    }
    w->canvas.pixels = W(w->frame);
    w->canvas.width = w->width;
    w->canvas.height = w->height;
    memset(w->frame,255,n);
    Page *p = active(w)->tab.page;
    if (p && p->pixels) {
        for (int y=0; y<viewport(w); ++y) {
            uint32_t *dst = w->frame + (y+BAR)*w->width;
            uint32_t *src = p->pixels + ((size_t)y * p->h / viewport(w))*p->w;
            if (p->w == (unsigned)view_width(w)) memcpy(dst,src,p->w*4);
            else for (int x=0; x<view_width(w); ++x) dst[x] = src[(size_t)x*p->w/view_width(w)];
        }
    }
    for (int i=0; i<4; ++i) {
        chrome(w);
        int rc = supply_glyphs(w->fonts);
        if (rc < 0 || w->canvas.error) return false;
        if (!rc) break;
    }
    if (!submit_frame(w->presenter,w->frame,w->width,w->height)) return false;
    const char *title = p && *p->info.title ? p->info.title : "New tab";
    char full[MAX_TITLE+32];
    snprintf(full,sizeof full,"%s | Form Browser",title);
    SDL_SetWindowTitle(w->win,full);
    return true;
}
