#!/usr/bin/env python3
"""Reproduce the flat-quintic certificate for retained root 1012030."""

import certificate_g5flat_binary_below as engine


if __name__ == "__main__":
    engine.ROOTS = ("1012030",)
    engine.main()
