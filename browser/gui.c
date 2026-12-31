/* SDL delivers platform input, surfaces and clipboard data only. A pending
 * navigation is a separate job. It cannot overwrite a newer one or switch
 * tabs, and cancellation never commits its renderer into the tab. */
#include "window.h"
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

static int worker(void *data) {
    Job *j = data;
    j->result = load_page(&j->access, j->url, j->width, j->height, j->error);
    atomic_store(&j->done, true);
    return 0;
}

static void stop(Slot *s) {
    if (!s->job) return;
    Job *j = s->job;
    atomic_store(&j->cancel, true);
    SDL_WaitThread(j->thread,NULL);
    close_page(j->result);
    free(j);
    s->job = NULL;
}

static unsigned pixels(int width, int scale, int min, int max) {
    int v = width * 100 / scale;
    return v < min ? min : v > max ? max : v;
}

static void dimensions(Window *w, Slot *s, unsigned *a, unsigned *b) {
    *a = pixels(view_width(w),s->zoom,MIN_WIDTH,MAX_WIDTH);
    *b = pixels(viewport(w),s->zoom,MIN_HEIGHT,MAX_HEIGHT);
}

static void stop_gesture(Window *w) {
    w->pressed = w->selecting = false;
    w->drag = -1;
}

static void page_closed(Window *w) {
    Slot *s = active(w);
    stop_gesture(w);
    close_page(s->tab.page);
    s->tab.page = NULL;
    label(s->note, MAX_TITLE, "Page closed. Press Ctrl+R to retry.");
    w->dirty = true;
}

static bool issue(Window *w, Command cmd, const char *data) {
    Slot *s = active(w);
    if (!s->tab.page) return false;
    w->dirty = true;
    if (data) {
        if (strlen(data) >= URL_CAP) return false;
        cmd.len = strlen(data);
    }
    if (!event(s->tab.page, cmd, data)) {
        page_closed(w);
        return false;
    }
    if (cmd.op != HOVER) *s->note = 0;
    return true;
}

static void fit(Window *w) {
    Page *p = active(w)->tab.page;
    unsigned a,b;
    dimensions(w,active(w),&a,&b);
    if (p && (a != p->w || b != p->h)) issue(w,(Command){RESIZE,a,b,0},NULL);
}

static void leave(Window *w) {
    stop_gesture(w);
    w->mode = PAGE_MODE;
    w->all = w->menu = w->select_input = false;
    w->dirty = true;
}

static void navigate(Window *w, unsigned direction, const char *target, bool absolute) {
    Slot *s = active(w);
    char url[URL_CAP];
    leave(w);
    bool valid = absolute ? brResolve(W("/"),W(target),W(url)) :
                            location(&s->tab,direction,target,url);
    if (!valid) { label(s->note,MAX_TITLE,"Invalid address or history boundary"); return; }
    /* Only the trusted address field or a launch option enables HTTPS.
     * Following a link from a local page does not silently opt the user in. */
    if (url[0] != '/' && !w->online) {
        label(s->note,MAX_TITLE,"Network off. Enter an HTTPS address or use --online.");
        return;
    }
    stop(s);
    *s->note = 0;
    if (same_document(&s->tab,direction,url)) {
        if (!fragment(&s->tab,direction,url)) label(s->note,MAX_TITLE,"Cannot open fragment");
        return;
    }
    Job *j = calloc(1,sizeof *j);
    if (!j) { label(s->note,MAX_TITLE,"Out of memory"); return; }
    strcpy(j->url,url);
    j->access = (Access){.root=w->root, .online=w->online, .cancel=&j->cancel};
    j->action = direction;
    dimensions(w,s,&j->width,&j->height);
    j->thread = SDL_CreateThread(worker,"Page load",j);
    if (!j->thread) {
        label(s->note,MAX_TITLE,"Cannot start loader");
        free(j);
    } else s->job = j;
}

static void ready(Window *w) {
    for (int i=0; i<w->count; ++i) {
        Slot *s = w->tabs[i];
        Job *j = s->job;
        if (!j || !atomic_load(&j->done)) continue;
        SDL_WaitThread(j->thread,NULL);
        if (atomic_load(&j->cancel)) {
            close_page(j->result);
            label(s->note,MAX_TITLE,"Stopped");
        } else if (!j->result || !commit(&s->tab,j->action,j->result)) {
            close_page(j->result);
            label(s->note,MAX_TITLE,*j->error ? j->error : "Cannot open document");
        } else *s->note = 0;
        free(j);
        s->job = NULL;
        if (i == w->selected) {
            stop_gesture(w);
            w->select_input = false;
            fit(w);
        }
        w->dirty = true;
    }
}

static void select_tab(Window *w, int index) {
    if (index < 0 || index >= w->count) return;
    w->selected = index;
    leave(w);
    fit(w);
}

static bool new_tab(Window *w, const char *url) {
    if (w->count == TABS) { label(active(w)->note,MAX_TITLE,"Eight tabs are already open"); return false; }
    Slot *s = calloc(1,sizeof *s);
    if (!s) return false;
    s->zoom = 100;
    w->tabs[w->count] = s;
    w->selected = w->count++;
    navigate(w,VISIT,url,true);
    return true;
}

static void close_tab(Window *w, int i) {
    Slot *s = w->tabs[i];
    stop(s);
    close_page(s->tab.page);
    free(s);
    --w->count;
    memmove(w->tabs+i,w->tabs+i+1,(w->count-i)*sizeof(s));
    if (!w->count) { w->quit = true; return; }
    if (w->selected > i || w->selected == w->count) --w->selected;
    select_tab(w,w->selected);
}

static void activate(Window *w, Command cmd) {
    w->select_input = false;
    if (!issue(w,cmd,NULL)) return;
    Page *p = active(w)->tab.page;
    if (*p->info.target) navigate(w,VISIT,p->info.target,false);
}

static void mark(Window *w) {
    Slot *s = active(w);
    if (!s->tab.page) return;
    const char *url = s->tab.page->url;
    int i = mark_for(w,url);
    if (i >= 0) {
        --w->nmarks;
        memmove(w->marks+i,w->marks+i+1,(w->nmarks-i)*sizeof(w->marks[0]));
    } else if (w->nmarks < MARKS) strcpy(w->marks[w->nmarks++],url);
    else label(s->note,MAX_TITLE,"This session already has 16 saved pages");
    w->dirty = true;
}

static void focus(Window *w, int mode) {
    Page *p = active(w)->tab.page;
    const char *src = mode == ADDRESS_MODE ? (p ? p->url : "") : w->query;
    strcpy(w->input,src);
    w->mode = mode;
    w->caret = strlen(src);
    w->all = w->dirty = true;
    w->menu = false;
}

static void submit(Window *w) {
    const char *s = w->input;
    if (w->mode == FIND_MODE) {
        bool next = !strcmp(w->query,s);
        label(w->query,sizeof w->query,s);
        issue(w,(Command){FIND,next,0,0},w->query);
        leave(w);
    } else if (*s) {
        if (!strncasecmp(s,"https://",8)) w->online = true;
        if (*s != '/' && !strpbrk(s," /:#?") && strchr(s,'.') &&
            !strstr(s,".htm") && strlen(s) < URL_CAP-9) {
            char url[URL_CAP] = "https://";
            strcat(url,s);
            w->online = true;
            navigate(w,VISIT,url,true);
        } else navigate(w,VISIT,s,*s == '/' && w->root >= 0);
    }
}

static size_t previous(const char *s, size_t cursor) {
    if (cursor) --cursor;
    while (cursor && (s[cursor] & 192) == 128) --cursor;
    return cursor;
}

static size_t following(const char *s, size_t cursor) {
    if (s[cursor]) ++cursor;
    while ((s[cursor] & 192) == 128) ++cursor;
    return cursor;
}

static void insert(Window *w, const char *s) {
    if (w->mode == PAGE_MODE) {
        Page *p = active(w)->tab.page;
        if (p && p->info.editing) {
            issue(w,(Command){.op=w->select_input ? REPLACE : INSERT},s);
            w->select_input = false;
        }
        return;
    }
    size_t n = strlen(s), cap = w->mode == FIND_MODE ? sizeof w->query : sizeof w->input;
    if (n >= cap || strpbrk(s,"\r\n\t")) return;
    if (w->all) { *w->input = 0; w->caret = 0; w->all = false; }
    size_t used = strlen(w->input);
    if (n + used >= cap) return;
    char *at = w->input + w->caret;
    memmove(at+n,at,used-w->caret+1);
    memcpy(at,s,n);
    w->caret += n;
    w->dirty = true;
}

static void edit(Window *w, SDL_Keycode key, bool ctrl) {
    char *s = w->input;
    size_t n = strlen(s), pos = w->caret;
    if (key == SDLK_RETURN || key == SDLK_KP_ENTER) { submit(w); return; }
    if (ctrl && key == SDLK_a) { w->all = true; w->caret = n; return; }
    if (ctrl && (key == SDLK_c || key == SDLK_x)) {
        SDL_SetClipboardText(s);
        if (key == SDLK_c) return;
        w->all = true;
        key = SDLK_DELETE;
    }
    if (key == SDLK_LEFT) pos = w->all ? 0 : previous(s,pos);
    else if (key == SDLK_RIGHT) pos = w->all ? n : following(s,pos);
    else if (key == SDLK_HOME) pos = 0;
    else if (key == SDLK_END) pos = n;
    else if (key == SDLK_BACKSPACE || key == SDLK_DELETE) {
        if (w->all) { *s = 0; pos = 0; }
        else {
            size_t start = key == SDLK_BACKSPACE ? previous(s,pos) : pos;
            size_t finish = key == SDLK_BACKSPACE ? pos : following(s,pos);
            memmove(s+start,s+finish,n-finish+1);
            pos = start;
        }
    } else return;
    w->all = false;
    w->caret = pos;
}

static void scroll_page(Window *w, int64_t delta) {
    Page *p = active(w)->tab.page;
    if (!p) return;
    int64_t pos = (int64_t)p->info.top + delta;
    if (pos < 0) pos = 0;
    if (pos > p->info.bottom) pos = p->info.bottom;
    issue(w,(Command){SCROLL,(unsigned)pos,0,0},NULL);
}

static void copy_page(Window *w, bool cut) {
    Page *p = active(w)->tab.page;
    bool field = p->info.editing && w->select_input;
    if (cut && !field) return;
    char text[CLIP_CAP];
    if (!copy_selection(p, field, text)) { page_closed(w); return; }
    if (!*text) return;
    if (SDL_SetClipboardText(text)) {
        label(active(w)->note, MAX_TITLE, "Cannot write to clipboard");
        return;
    }
    if (cut) insert(w, "");
}

/* A desktop gesture can offer the committed public address to a separate
 * human-operated application. No reverse pipe, page input, command string,
 * current edit buffer, local path, query, or automated interaction. */
static void open_vault(Window *w) {
    Slot *s = active(w);
    Page *p = s->tab.page;
    leave(w);
    if (!*w->vault) {
        label(s->note, MAX_TITLE, "Install Jcode Vault in ~/.local/bin to review forms.");
        return;
    }
    if (w->vault_pid > 0 || s->job) {
        label(s->note, MAX_TITLE, "Close the previous Vault review or finish loading first.");
        return;
    }
    const char *url = p ? p->url : "";
    if (strncmp(url, "https://", 8) || strpbrk(url, "?#@\r\n") || strlen(url) > 1024) url = "";
    int channel[2];
    if (pipe2(channel, O_CLOEXEC)) goto failed;
    size_t size = strlen(url);
    bool ready = write(channel[1], url, size) == (ssize_t)size;
    close(channel[1]);
    pid_t child = ready ? fork() : -1;
    if (!child) {
        int sink = open("/dev/null", O_WRONLY | O_CLOEXEC);
        if (dup2(channel[0], 0) < 0 || dup2(sink, 1) < 0 || dup2(sink, 2) < 0 ||
            close_range(3, ~0u, 0)) _exit(125);
        char *args[] = {w->vault, "--from-form", NULL};
        execv(w->vault, args);
        _exit(126);
    }
    close(channel[0]);
    if (child > 0) { w->vault_pid = child; s->note[0] = 0; return; }
failed:
    label(s->note, MAX_TITLE, "Could not open Jcode Vault.");
}

static void keypress(Window *w, SDL_Keysym sym) {
    SDL_Keycode k = sym.sym;
    bool ctrl = sym.mod & KMOD_CTRL, alt = sym.mod & KMOD_ALT, shift = sym.mod & KMOD_SHIFT;
    Slot *s = active(w);
    Page *p = s->tab.page;
    w->dirty = true;
    if (k == SDLK_ESCAPE) {
        if (w->mode == PAGE_MODE && s->job) atomic_store(&s->job->cancel,true);
        else if (w->mode == PAGE_MODE && !w->menu && p) issue(w,(Command){.op=CLEAR_TEXT},NULL);
        leave(w);
    } else if (ctrl && k == SDLK_q) w->quit = true;
    else if (ctrl && k == SDLK_w) close_tab(w,w->selected);
    else if (ctrl && k == SDLK_t) { if (new_tab(w,w->home)) focus(w,ADDRESS_MODE); }
    else if (ctrl && k == SDLK_TAB) select_tab(w,(w->selected+(shift ? w->count-1 : 1))%w->count);
    else if (ctrl && k >= SDLK_1 && k <= SDLK_8) select_tab(w,k-SDLK_1);
    else if (ctrl && k == SDLK_d) mark(w);
    else if (ctrl && k == SDLK_b) w->menu = !w->menu;
    else if (ctrl && shift && k == SDLK_j) open_vault(w);
    else if ((ctrl && k == SDLK_l) || (alt && k == SDLK_d)) focus(w,ADDRESS_MODE);
    else if (ctrl && k == SDLK_f) focus(w,FIND_MODE);
    else if (k == SDLK_F3 && *w->query) issue(w,(Command){FIND,shift ? 2 : 1,0,0},w->query);
    else if (ctrl && k == SDLK_v) {
        char *clip = SDL_GetClipboardText();
        if (clip) insert(w,clip);
        SDL_free(clip);
    } else if (ctrl && (k == SDLK_EQUALS || k == SDLK_PLUS || k == SDLK_MINUS || k == SDLK_0)) {
        s->zoom = k == SDLK_0 ? 100 : s->zoom + (k == SDLK_MINUS ? -10 : 10);
        if (s->zoom < 60) s->zoom = 60;
        if (s->zoom > 200) s->zoom = 200;
        fit(w);
    } else if ((ctrl && k == SDLK_LEFTBRACKET) || (alt && k == SDLK_LEFT)) navigate(w,BACK,NULL,false);
    else if ((ctrl && k == SDLK_RIGHTBRACKET) || (alt && k == SDLK_RIGHT)) navigate(w,FORWARD,NULL,false);
    else if (alt && k == SDLK_HOME) navigate(w,VISIT,w->home,true);
    else if (k == SDLK_F5 || (ctrl && k == SDLK_r)) navigate(w,RELOAD,NULL,false);
    else if (w->mode != PAGE_MODE) edit(w,k,ctrl);
    else if (p) {
        if (k == SDLK_TAB) {
            w->select_input = false;
            issue(w,(Command){TAB,shift,0,0},NULL);
        } else if (ctrl && k == SDLK_a) {
            if (p->info.editing) w->select_input = true;
            else issue(w,(Command){.op=ALL_TEXT},NULL);
        } else if (ctrl && (k == SDLK_c || k == SDLK_x)) copy_page(w,k == SDLK_x);
        else if (p->info.editing && (k == SDLK_BACKSPACE || (w->select_input && k == SDLK_DELETE))) {
            issue(w,(Command){.op=w->select_input ? REPLACE : ERASE},"");
            w->select_input = false;
        } else if (k == SDLK_RETURN || k == SDLK_KP_ENTER || (k == SDLK_SPACE && p->info.button))
            activate(w,(Command){.op=ACTIVATE});
        else if (k == SDLK_UP) scroll_page(w,-40);
        else if (k == SDLK_DOWN) scroll_page(w,40);
        else if (k == SDLK_PAGEUP || (k == SDLK_SPACE && shift && !p->info.editing)) scroll_page(w,32-(int)p->h);
        else if (k == SDLK_PAGEDOWN || (k == SDLK_SPACE && !p->info.editing)) scroll_page(w,p->h-32);
        else if (k == SDLK_HOME) scroll_page(w,-(int64_t)p->info.top);
        else if (k == SDLK_END) scroll_page(w,p->info.bottom);
    }
}

static void drag_scroll(Window *w, int y) {
    Page *p = active(w)->tab.page;
    int h;
    thumb(w,&h);
    if (!p || !h || viewport(w) <= h) return;
    int pos = y-BAR-w->drag;
    if (pos < 0) pos = 0;
    if (pos > viewport(w)-h) pos = viewport(w)-h;
    Word target = (Word)pos * (p->info.bottom - p->h) / (viewport(w)-h);
    issue(w,(Command){SCROLL,target,0,0},NULL);
}

static bool content_point(Window *w, unsigned op, int x, int y, Command *cmd) {
    Page *p = active(w)->tab.page;
    if (!p || x < 0 || x >= view_width(w) || y < BAR || y >= BAR + viewport(w)) return false;
    *cmd = (Command){op, (Word)x * p->w / view_width(w),
                     (Word)(y-BAR) * p->h / viewport(w), 0};
    return true;
}

/* Wait for release before activating a link. Dragging its text must never
 * navigate. An intervening tab change, navigation or resize cancels it. */
static void selection_move(Window *w, int x, int y) {
    if (!w->pressed) return;
    Command at;
    if (!w->selecting) {
        if (abs(x-w->press_x) < 4 && abs(y-w->press_y) < 4) return;
        w->selecting = true;
        if (!content_point(w,PICK_TEXT,w->press_x,w->press_y,&at) || !issue(w,at,NULL)) return;
    }
    if (content_point(w,EXTEND_TEXT,x,y,&at)) issue(w,at,NULL);
}

static void release(Window *w, int x, int y, int button) {
    if (button != SDL_BUTTON_LEFT) return;
    if (w->pressed) {
        selection_move(w,x,y);
        Command at;
        if (w->pressed && !w->selecting && content_point(w,CLICK,x,y,&at)) activate(w,at);
    }
    stop_gesture(w);
    w->dirty = true;
}

static void click(Window *w, int x, int y, int button) {
    Slot *s = active(w);
    Page *p = s->tab.page;
    if (button == SDL_BUTTON_X1 || button == SDL_BUTTON_X2) {
        navigate(w,button == SDL_BUTTON_X1 ? BACK : FORWARD,NULL,false);
        return;
    }
    if (button != SDL_BUTTON_LEFT && button != SDL_BUTTON_MIDDLE) return;
    if (w->menu) {
        if (*w->vault && button == SDL_BUTTON_LEFT && x >= w->width-310 && x < w->width-16 &&
            y >= BAR && y < BAR+36) { open_vault(w); return; }
        int first = BAR + 36 + (*w->vault ? 36 : 0);
        leave(w);
        if (x >= w->width-316 && y >= first && y < first+w->nmarks*30)
            navigate(w,VISIT,w->marks[(y-first)/30],true);
        return;
    }
    leave(w);
    if (y < STRIP) {
        if (x < 44) { navigate(w,VISIT,w->home,true); return; }
        int wid = tab_width(w), i = (x-44) / wid;
        if (i >= w->count) {
            if (x < 44 + w->count * wid + 36) new_tab(w,w->home);
        } else if (button == SDL_BUTTON_MIDDLE || (wid > 80 && (x-44)%wid >= wid-30)) close_tab(w,i);
        else select_tab(w,i);
    } else if (y < BAR) {
        if (x < 42) navigate(w,BACK,NULL,false);
        else if (x < 78) navigate(w,FORWARD,NULL,false);
        else if (x < 114) {
            if (s->job) atomic_store(&s->job->cancel,true);
            else navigate(w,RELOAD,NULL,false);
        } else if (x < 154) navigate(w,VISIT,w->home,true);
        else if (x < w->width-118) focus(w,ADDRESS_MODE);
        else if (x < w->width-80) focus(w,FIND_MODE);
        else if (x < w->width-44) mark(w);
        else w->menu = true;
    } else if (p && y < BAR+viewport(w)) {
        if (x >= view_width(w)) {
            if (button != SDL_BUTTON_LEFT) return;
            int h, top = thumb(w,&h);
            if (!h) return;
            w->drag = y >= top && y < top+h ? y-top : h/2;
            drag_scroll(w,y);
        } else if (button == SDL_BUTTON_MIDDLE || (SDL_GetModState() & KMOD_CTRL)) {
            Command at;
            char url[URL_CAP];
            if (content_point(w,LINK_AT,x,y,&at) && issue(w,at,NULL) && *p->info.target &&
                location(&s->tab,VISIT,p->info.target,url)) new_tab(w,url);
        } else {
            w->press_x = x;
            w->press_y = y;
            w->pressed = true;
        }
    }
}

static void motion(Window *w, int x, int y) {
    if (w->pressed) { selection_move(w,x,y); return; }
    if (w->drag >= 0) { drag_scroll(w,y); return; }
    Page *p = active(w)->tab.page;
    bool content = !w->menu && x >= 0 && x < view_width(w) && y >= BAR && y < BAR+viewport(w);
    bool chrome = w->mouse_y < BAR || !content;
    w->mouse_x = x;
    w->mouse_y = y;
    if (chrome) w->dirty = true;
    SDL_Cursor *cursor = w->arrow;
    if (p && (content || p->info.hovering)) {
        unsigned px = content ? (Word)x*p->w/view_width(w) : p->w;
        unsigned py = content ? (Word)(y-BAR)*p->h/viewport(w) : p->h;
        bool dirty = w->dirty;
        if (issue(w,(Command){HOVER,px,py,0},NULL)) {
            if (!p->updated) w->dirty = dirty;
            if (p->info.cursor) cursor = p->info.cursor == 2 ? w->text : w->pointer;
        }
    }
    if (y >= STRIP && y < BAR && x >= 154 && x < w->width-120) cursor = w->text;
    if (cursor) SDL_SetCursor(cursor);
}

static void handle(Window *w, SDL_Event *e) {
    switch (e->type) {
    case SDL_QUIT: w->quit = true; break;
    case SDL_WINDOWEVENT:
        if (e->window.event == SDL_WINDOWEVENT_CLOSE) w->quit = true;
        if (e->window.event == SDL_WINDOWEVENT_FOCUS_LOST) stop_gesture(w);
        if (e->window.event == SDL_WINDOWEVENT_LEAVE && !w->pressed && w->drag < 0) motion(w,-1,-1);
        if (e->window.event == SDL_WINDOWEVENT_SIZE_CHANGED) {
            stop_gesture(w);
            int a,b;
            SDL_GetWindowSize(w->win,&a,&b);
            if (a >= 360 && b >= 240 && a <= (int)MAX_WIDTH && b <= (int)MAX_HEIGHT) {
                w->width = a; w->height = b;
                fit(w);
            }
        }
        w->dirty = true;
        break;
    case SDL_KEYDOWN: keypress(w,e->key.keysym); break;
    case SDL_TEXTINPUT: insert(w,e->text.text); break;
    case SDL_MOUSEBUTTONDOWN: click(w,e->button.x,e->button.y,e->button.button); break;
    case SDL_MOUSEBUTTONUP: release(w,e->button.x,e->button.y,e->button.button); break;
    case SDL_MOUSEMOTION: {
        /* Coalesce adjacent motions, never across button/key events. */
        SDL_Event next;
        if (SDL_PeepEvents(&next,1,SDL_PEEKEVENT,SDL_FIRSTEVENT,SDL_LASTEVENT) != 1 ||
            next.type != SDL_MOUSEMOTION) motion(w,e->motion.x,e->motion.y);
        break;
    }
    case SDL_MOUSEWHEEL: {
        int64_t dx = e->wheel.x, dy = e->wheel.y;
        if (e->wheel.direction == SDL_MOUSEWHEEL_FLIPPED) { dx = -dx; dy = -dy; }
        if (!dx && (SDL_GetModState() & KMOD_SHIFT)) { dx = -dy; dy = 0; }
        if (dx && llabs(dx) > llabs(dy)) {
            Command at;
            if (!w->menu && content_point(w,dx < 0 ? PAN_LEFT : PAN_RIGHT,w->mouse_x,w->mouse_y,&at))
                issue(w,at,NULL);
        } else if (dy) scroll_page(w,-56 * dy);
        break;
    }
    }
}

int gui(const char *home, int root, bool online, unsigned width, unsigned height) {
    Window *w = calloc(1,sizeof *w);
    if (!w) return 1;
    w->width = width < 360 ? 360 : width;
    w->height = height < 240-BAR-STATUS ? 240 : (int)height+BAR+STATUS;
    if (w->height > (int)MAX_HEIGHT) w->height = MAX_HEIGHT;
    w->home = home; w->root = root; w->online = online; w->drag = -1;
    const char *user = getenv("HOME");
    if (!user || *user != '/' || snprintf(w->vault, sizeof w->vault,
        "%s/.local/bin/jcode-vault", user) >= (int)sizeof w->vault || access(w->vault, X_OK))
        w->vault[0] = 0;
    w->fonts = open_fonts(&w->canvas);
    if (!w->fonts) { fprintf(stderr,"Install Liberation Sans and Mono fonts\n"); free(w); return 1; }
    int rc = 1;
    SDL_SetHint(SDL_HINT_FRAMEBUFFER_ACCELERATION,"0");
    SDL_SetHint("SDL_APP_ID","form-browser");
    if (SDL_Init(SDL_INIT_VIDEO)) goto done;
    w->win = SDL_CreateWindow("Form Browser", SDL_WINDOWPOS_CENTERED, SDL_WINDOWPOS_CENTERED,
                              w->width,w->height,SDL_WINDOW_RESIZABLE);
    if (!w->win) goto done;
    SDL_SetWindowMinimumSize(w->win,360,240);
    SDL_SetWindowMaximumSize(w->win,MAX_WIDTH,MAX_HEIGHT);
    w->presenter = open_presenter(w->win);
    if (!w->presenter) goto done;
    SDL_GetWindowSize(w->win,&w->width,&w->height);
    if (w->width < 360 || w->height < 240 || w->width > (int)MAX_WIDTH ||
        w->height > (int)MAX_HEIGHT) goto done;
    w->pointer = SDL_CreateSystemCursor(SDL_SYSTEM_CURSOR_HAND);
    w->text = SDL_CreateSystemCursor(SDL_SYSTEM_CURSOR_IBEAM);
    w->arrow = SDL_GetDefaultCursor();
    SDL_StartTextInput();
    if (!new_tab(w,home)) goto done;
    while (!w->quit) {
        SDL_Event e;
        if (w->vault_pid > 0 && waitpid(w->vault_pid, NULL, WNOHANG) == w->vault_pid)
            w->vault_pid = 0;
        ready(w);
        if (w->dirty) {
            if (!present_window(w)) goto done;
            w->dirty = false;
        }
        int wait = 500;
        for (int i=0; i<w->count; ++i) if (w->tabs[i]->job) wait = 16;
        if (SDL_WaitEventTimeout(&e,wait)) {
            do { handle(w,&e); } while (!w->quit && SDL_PollEvent(&e));
        }
    }
    rc = 0;
done:
    if (rc) fprintf(stderr,"Cannot display browser: %s\n",SDL_GetError());
    while (w->count) close_tab(w,w->count-1);
    SDL_StopTextInput();
    if (w->pointer) SDL_FreeCursor(w->pointer);
    if (w->text) SDL_FreeCursor(w->text);
    close_presenter(w->presenter);
    if (w->win) SDL_DestroyWindow(w->win);
    SDL_Quit();
    close_fonts(w->fonts);
    free(w->frame);
    free(w);
    return rc;
}
