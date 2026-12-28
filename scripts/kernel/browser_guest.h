#pragma once

#include <QApplication>
#include <QShortcut>
#include <QTextBrowser>

// The live client and the independent X server pixel check use the same
// browser configuration. All links are relative to the two packaged pages.
inline void openHelp(QTextBrowser &view, const QUrl &home) {
    view.setOpenExternalLinks(false);
    view.setAcceptDrops(false);
    view.setFrameShape(QFrame::NoFrame);
    view.setFont(QFont("Liberation Sans", 12));
    view.resize(600, 580);
    QObject::connect(&view, &QTextBrowser::sourceChanged, &view, [&view] {
        view.setWindowTitle("Form Help: " + view.documentTitle());
    });
    new QShortcut(QKeySequence("Ctrl+["), &view, &view, &QTextBrowser::backward);
    new QShortcut(QKeySequence("Ctrl+]"), &view, &view, &QTextBrowser::forward);
    new QShortcut(QKeySequence::Close, &view, &view, &QWidget::close);
    view.setSource(home);
    view.show();
}
