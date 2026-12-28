#include "browser_guest.h"

int main(int argc, char **argv) {
    QApplication app(argc, argv);
    if (app.platformName() != "wayland") return 1;
    app.setDesktopFileName("form-help");
    QTextBrowser view;
    openHelp(view, QUrl::fromLocalFile("/usr/share/form-help/index.html"));
    return app.exec();
}
