/* TEST ONLY: disposable guest with an isolated Xvfb, never a host display. */
#include <gtk/gtk.h>
#include <gdk/gdkx.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

enum { W = 64, H = 32 };
static GtkWidget *window, *area, *entry, *button;
static unsigned clicks, changes;
static gboolean active, drawn;

static _Noreturn void fail(const char *stage)
{
    fprintf(stderr, "GTK3 %s failed\n", stage);
    _exit(1);
}

static void expired(int sig)
{
    (void)sig;
    static const char message[] = "GTK3 timeout\n";
    ssize_t n = write(STDERR_FILENO, message, sizeof message - 1);
    (void)n;
    _exit(124);
}

static void changed(GtkEditable *editable, gpointer data)
{
    (void)data;
    if (++changes != 1 || clicks != 1 ||
        strcmp(gtk_entry_get_text(GTK_ENTRY(editable)), "ready")) fail("changed");
    active = TRUE;
    drawn = FALSE;
    gtk_widget_queue_draw(area);
}

static void clicked(GtkButton *source, gpointer data)
{
    (void)source;
    (void)data;
    if (++clicks != 1 || changes || gtk_entry_get_text(GTK_ENTRY(entry))[0]) fail("clicked");
    gtk_entry_set_text(GTK_ENTRY(entry), "ready");
}

static gboolean paint(GtkWidget *widget, cairo_t *cr, gpointer data)
{
    (void)widget;
    (void)data;
    cairo_set_source_rgb(cr, active, 0, !active);
    cairo_paint(cr);
    cairo_set_source_rgb(cr, !active, 0, active);
    cairo_rectangle(cr, 32, 0, 32, H);
    cairo_fill(cr);
    if (cairo_status(cr) != CAIRO_STATUS_SUCCESS) fail("cairo");
    drawn = TRUE;
    return TRUE;
}

/* Read the native toplevel after draw has returned and GTK has ended painting. */
static void verify(gboolean second)
{
    GdkWindow *win = gtk_widget_get_window(window);
    int left, top;
    if (!GDK_IS_X11_WINDOW(win) || !gdk_window_is_viewable(win) ||
        gdk_window_get_scale_factor(win) != 1 ||
        gdk_visual_get_depth(gdk_window_get_visual(win)) != 24) fail("visual");
    if (!gtk_widget_translate_coordinates(area, window, 0, 0, &left, &top) ||
        left < 0 || top < 0 || gtk_widget_get_allocated_width(area) < W ||
        gtk_widget_get_allocated_height(area) < H || left + W > gdk_window_get_width(win) ||
        top + H > gdk_window_get_height(win)) fail("geometry");
    gdk_display_sync(gdk_window_get_display(win));
    GdkPixbuf *image = gdk_pixbuf_get_from_window(win, left, top, W, H);
    if (!image) fail("readback");
    if (gdk_pixbuf_get_width(image) != W || gdk_pixbuf_get_height(image) != H ||
        gdk_pixbuf_get_colorspace(image) != GDK_COLORSPACE_RGB ||
        gdk_pixbuf_get_bits_per_sample(image) != 8 || gdk_pixbuf_get_n_channels(image) != 3)
        fail("format");
    for (int y = 0; y < H; ++y) {
        const guchar *p = gdk_pixbuf_get_pixels(image) + y * gdk_pixbuf_get_rowstride(image);
        for (int x = 0; x < W; ++x, p += 3) {
            int red = ((x < W / 2) == second) ? 255 : 0;
            if (p[0] != red || p[1] || p[2] != 255 - red)
                fail(second ? "updated pixels" : "initial pixels");
        }
    }
    g_object_unref(image);
}

static gboolean advance(gpointer data)
{
    (void)data;
    if (!drawn || !gtk_widget_get_mapped(area)) return G_SOURCE_CONTINUE;
    if (!clicks) {
        verify(FALSE);
        gtk_button_clicked(GTK_BUTTON(button));
        if (clicks != 1 || changes != 1 || !active) fail("dispatch");
        return G_SOURCE_CONTINUE;
    }
    if (clicks != 1 || changes != 1 || !active ||
        strcmp(gtk_entry_get_text(GTK_ENTRY(entry)), "ready")) fail("state");
    verify(TRUE);
    gtk_main_quit();
    return G_SOURCE_REMOVE;
}

int main(int argc, char **argv)
{
    (void)argv;
    if (argc != 1) fail("arguments");
    if (signal(SIGALRM, expired) == SIG_ERR) fail("alarm");
    alarm(15);
    if (g_strcmp0(g_getenv("DISPLAY"), ":17") || g_strcmp0(g_getenv("GDK_BACKEND"), "x11"))
        fail("environment");
    g_setenv("NO_AT_BRIDGE", "1", TRUE);
    g_setenv("GSETTINGS_BACKEND", "memory", TRUE);
    g_setenv("GIO_USE_VFS", "local", TRUE);
    g_setenv("GTK_IM_MODULE", "gtk-im-context-simple", TRUE);
    g_setenv("DBUS_SESSION_BUS_ADDRESS", "disabled:", TRUE);
    g_setenv("DBUS_SYSTEM_BUS_ADDRESS", "disabled:", TRUE);
    if (!gtk_init_check(NULL, NULL)) fail("init");
    g_object_set(gtk_settings_get_default(), "gtk-enable-animations", FALSE, NULL);
    window = gtk_window_new(GTK_WINDOW_TOPLEVEL);
    gtk_widget_set_visual(window, gdk_screen_get_system_visual(gtk_widget_get_screen(window)));
    gtk_window_set_decorated(GTK_WINDOW(window), FALSE);
    GtkWidget *box = gtk_box_new(GTK_ORIENTATION_VERTICAL, 0);
    gtk_container_add(GTK_CONTAINER(window), box);
    area = gtk_drawing_area_new();
    gtk_widget_set_size_request(area, W, H);
    entry = gtk_entry_new();
    gtk_entry_set_width_chars(GTK_ENTRY(entry), 6);
    button = gtk_button_new_with_label("Set");
    gtk_box_pack_start(GTK_BOX(box), area, FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(box), entry, FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(box), button, FALSE, FALSE, 0);
    g_signal_connect(area, "draw", G_CALLBACK(paint), NULL);
    g_signal_connect(button, "clicked", G_CALLBACK(clicked), NULL);
    g_signal_connect(entry, "changed", G_CALLBACK(changed), NULL);
    gtk_widget_show_all(window);
    gtk_window_present(GTK_WINDOW(window));
    g_timeout_add(10, advance, NULL);
    gtk_main();
    gtk_widget_destroy(window);
    puts("GTK3 display=:17 clicked=1 changed=1 64x32 initial=2048 updated=2048 ok");
    return 0;
}
