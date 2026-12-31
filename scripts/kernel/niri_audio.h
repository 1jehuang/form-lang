/* Guest-local datagrams, not a PipeWire socket or host grant. */
#ifndef NIRI_AUDIO_H
#define NIRI_AUDIO_H

#include <sys/socket.h>
#include <sys/un.h>

enum { PCM_FRAME = 4, PCM_MS = 20, PCM_BLOCK = 48 * PCM_MS * PCM_FRAME };
static const struct sockaddr_un pcm_address = {
    .sun_family = AF_UNIX, .sun_path = "/tmp/form-playback"
};

#endif
