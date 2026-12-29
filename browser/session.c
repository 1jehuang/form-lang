#include "session.h"
#include <string.h>

bool location(Tab *tab, unsigned action, const char *ref, char *out) {
    const char *base = tab->page ? tab->page->url : "/";
    if (action == VISIT) return ref && brResolve(W(base), W(ref), W(out));
    Word addr = brPeek(W(tab->history), action == RELOAD ? 0 : action);
    if (!addr) return false;
    strcpy(out, STR(addr));
    return true;
}

/* A failed visit must not replace the current page, change history or
 * truncate the forward branch. The destination is staged first. */
static bool record(Tab *tab, unsigned action, const char *url, unsigned old_scroll) {
    Word nav = W(tab->history);
    brSave(nav, old_scroll);
    if (action == VISIT) return brPush(nav, W(url));
    return action == RELOAD || brMove(nav, action);
}

bool commit(Tab *tab, unsigned action, Page *next) {
    Word nav = W(tab->history);
    unsigned scroll = tab->page ? tab->page->info.top : 0;
    if (action == BACK || action == FORWARD) {
        if (!brMove(nav, action)) return false;
        unsigned position = brScrollAt(nav);
        brMove(nav, action == BACK ? FORWARD : BACK);
        if (!event(next, (Command){SCROLL, position, 0, 0}, NULL)) return false;
    } else if (action == RELOAD && !event(next, (Command){SCROLL, scroll, 0, 0}, NULL)) {
        return false;
    }
    if (!record(tab, action, next->url, scroll)) return false;
    close_page(tab->page);
    tab->page = next;
    return true;
}

bool same_document(Tab *tab, unsigned action, const char *url) {
    if (action == RELOAD || !tab->page) return false;
    const char *from = tab->page->url;
    size_t n = strcspn(from, "#");
    return (from[n] || strchr(url, '#')) && n == strcspn(url, "#") && !strncmp(from, url, n);
}

bool fragment(Tab *tab, unsigned action, const char *url) {
    Page *p = tab->page;
    unsigned old = p->info.top;
    const char *name = strchr(url, '#');
    name = name ? name + 1 : "";
    if (action == VISIT) {
        if (!event(p, (Command){FRAGMENT, 0, 0, strlen(name)}, name)) return false;
        if (strcmp(p->url, url) && !record(tab, action, url, old)) return false;
    } else {
        if (!record(tab, action, url, old)) return false;
        if (!event(p, (Command){SCROLL, brScrollAt(W(tab->history)), 0, 0}, NULL)) return false;
    }
    strcpy(p->url, url);
    return true;
}
