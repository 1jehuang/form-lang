// A native test client for the installed Qt HTML browser. No application-side
// painting, HTML parsing, or manual handling of the link destination.
#include "browser_guest.h"
#include <QBuffer>
#include <QDir>
#include <QScreen>
#include <QTest>
#include <cstdio>

static QImage capture(QTextBrowser &view) {
    // Read the mapped window back from Xvfb, not QWidget::render or an HTML dump.
    QApplication::sync();
    return view.screen()->grabWindow(view.winId()).toImage().convertToFormat(QImage::Format_RGB32);
}

static bool painted(const QImage &image, QRgb accent) {
    if (image.size() != QSize(600, 580)) return false;
    int pixels = 0;
    for (int y = 0; y < image.height(); ++y) {
        for (int x = 0; x < image.width(); ++x) {
            if (image.pixel(x, y) == accent) ++pixels;
        }
    }
    return pixels > 10000;
}

static QByteArray png(const QImage &image) {
    QBuffer out;
    if (!out.open(QIODevice::WriteOnly) || !image.save(&out, "PNG")) return {};
    return out.data();
}

int main(int argc, char **argv) {
    QApplication app(argc, argv);
    if (app.platformName() != "xcb") return 30;
    QTextBrowser view;
    const auto home = QUrl::fromLocalFile(QDir::current().absoluteFilePath("index.html"));
    const auto article = home.resolved(QUrl("notes/tools.html"));
    openHelp(view, home);
    // A bare Xvfb has no window manager to focus newly mapped clients.
    view.activateWindow();
    if (!QTest::qWaitForWindowExposed(&view) || !QTest::qWaitForWindowActive(&view)) return 31;
    if (view.source() != home || view.windowTitle() != "Form Help: Desktop" ||
        view.isBackwardAvailable() || view.isForwardAvailable()) return 32;
    // Back restores focus to the activated link. Select it with Tab for
    // the first comparison too, including its dotted focus rectangle.
    QTest::keyClick(&view, Qt::Key_Tab);
    if (view.textCursor().selectedText() != "Tools & limits") return 36;
    auto first = capture(view);
    if (!painted(first, qRgb(24, 55, 86))) return 33;

    // Locate a rendered link by its label and click the viewport. Only Qt
    // resolves the relative href and decides which document to load.
    auto cursor = view.textCursor();
    cursor.setPosition(cursor.selectionStart() + 3);
    QPoint point = view.cursorRect(cursor).center();
    if (view.anchorAt(point).isEmpty()) return 35;
    QUrl clicked;
    QObject::connect(&view, &QTextBrowser::anchorClicked, [&](const QUrl &url) { clicked = url; });
    QTest::mouseClick(view.viewport(), Qt::LeftButton, Qt::NoModifier, point);
    if (clicked != article || view.source() != article) return 41;
    if (view.windowTitle() != "Form Help: Tools" || !view.toPlainText().contains("Tools & limits") ||
        !view.isBackwardAvailable() || view.isForwardAvailable()) return 42;
    auto next = capture(view);
    if (!painted(next, qRgb(0, 100, 94)) || first == next) return 43;

    QTest::keyClick(&view, Qt::Key_BracketLeft, Qt::ControlModifier);
    if (view.source() != home || view.isBackwardAvailable() || !view.isForwardAvailable()) return 44;
    if (capture(view) != first) return 49;
    QTest::keyClick(&view, Qt::Key_BracketRight, Qt::ControlModifier);
    if (view.source() != article || !view.isBackwardAvailable() || view.isForwardAvailable()) return 45;
    if (capture(view) != next) return 50;
    QTest::keyClick(&view, Qt::Key_Tab);
    QTest::keyClick(&view, Qt::Key_Return);
    if (clicked != home || view.source() != home || view.windowTitle() != "Form Help: Desktop") return 51;

    const auto before = png(first), after = png(next);
    if (before.isEmpty() || after.isEmpty()) return 46;
    std::printf("%zu\n", size_t(before.size()));
    for (const auto &frame : {before, after}) {
        if (std::fwrite(frame.data(), 1, frame.size(), stdout) != size_t(frame.size())) return 47;
    }
    return std::fflush(stdout) ? 48 : 0;
}
