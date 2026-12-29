#pragma once
#include <SDL.h>
#include <stdbool.h>
#include <stdint.h>

typedef struct Presenter Presenter;
Presenter *open_presenter(SDL_Window *window);
bool submit_frame(Presenter *p, uint32_t *pixels, int width, int height);
void close_presenter(Presenter *p);
