/* Machine-readable engine inspection. No platform pointers are exported. */
#include "agent.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void json_quote(FILE *f, Word p, Word len) {
    Word stop = p + len;
    fputc('"', f);
    while (p < stop) {
        Word next = brUtf(p, stop);
        unsigned cp = (unsigned)next;
        if (cp == '"' || cp == '\\') fputc('\\', f);
        if (cp < 32 || cp == 0xfffd) fprintf(f, "\\u%04x", cp);
        else fwrite(STR(p), 1, next >> 32, f);
        p += next >> 32;
    }
    fputc('"', f);
}

static void string(FILE *f, Word p) { json_quote(f, p, brLen(p)); }

/* Only the trusted parent knows the committed address and policy status.
 * Include these in the CLI report, not in the renderer's input data. */
bool print_inspection(Page *page, const char *data, size_t len) {
    char selected[CLIP_CAP];
    if (len < 3 || *data != '{' || !copy_selection(page, false, selected)) return false;
    fputs("{\"url\":", stdout);
    string(stdout, W(page->url));
    fputs(",\"status\":", stdout);
    string(stdout, W(page->info.status));
    fputs(",\"selection\":", stdout);
    string(stdout, W(selected));
    fputc(',', stdout);
    return !ferror(stdout) && fwrite(data + 1, 1, len - 1, stdout) == len - 1;
}

static int index_of(const Doc *d, Word node) {
    return node ? (int)((node - d->nodes) / sizeof(Node)) : -1;
}

bool inspect(const Doc *d) {
    char *data = NULL;
    size_t len = 0;
    FILE *f = open_memstream(&data, &len);
    if (!f) return false;
    fputs("{\"title\":", f);
    string(f, d->title);
    fprintf(f, ",\"width\":%lu,\"height\":%lu,\"bottom\":%lu,\"scroll\":%lu,"
               "\"focus\":%d,\"message\":", d->width, d->height, d->bottom, d->scroll,
            index_of(d, d->focus));
    string(f, d->message);
    fputs(",\"nodes\":[", f);
    for (Word i = 0; i < d->count; ++i) {
        Node *n = PTR(Node, d->nodes) + i;
        if (i) fputc(',', f);
        fputs("{\"tag\":", f); string(f, n->name);
        fputs(",\"id\":", f); string(f, brAttr(W(n), W("id")));
        fputs(",\"href\":", f); string(f, brHref(W(n)));
        fputs(",\"text\":", f); string(f, n->text);
        fputs(",\"value\":", f); string(f, n->value);
        if (n->reach) fprintf(f, ",\"pan\":%lu,\"reach\":%lu", n->pan, n->reach);
        if (n->choice) fprintf(f, ",\"checked\":%s", n->choice & 1 ? "true" : "false");
        fprintf(f, ",\"parent\":%d,\"link\":%d,\"hidden\":%lu,\"display\":%lu,"
                   "\"ink\":%lu,\"fill\":%lu,\"font\":%lu,\"face\":%lu,\"box\":[%lu,%lu,%lu,%lu]}",
                index_of(d, n->parent), index_of(d, n->link), n->hidden, n->display,
                n->ink, n->fill, n->font, n->face, n->x, n->y, n->w, n->h);
        if (ftell(f) > MAX_DUMP) goto fail;
    }
    fputs("],\"draws\":[", f);
    for (Word i = 0; i < d->length; ++i) {
        Draw *r = PTR(Draw, d->draws) + i;
        if (i) fputc(',', f);
        fprintf(f, "{\"kind\":%lu,\"node\":%d,\"box\":[%lu,%lu,%lu,%lu],\"text\":",
                r->kind, index_of(d, r->node), r->x, r->y, r->w, r->h);
        json_quote(f, r->data, r->kind == 2 ? r->len : 0);
        fputc('}', f);
        if (ftell(f) > MAX_DUMP) goto fail;
    }
    fputs("]}\n", f);
    bool ok = !ferror(f);
    if (fclose(f)) ok = false;
    Reply reply = {.kind = INSPECT, .bytes = len};
    ok = ok && len <= MAX_DUMP && send_all(1, &reply, sizeof reply) && send_all(1, data, len);
    free(data);
    return ok;
fail:
    fclose(f);
    free(data);
    return false;
}
