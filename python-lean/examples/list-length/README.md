# Proving a property of a Python function

Run `lake build` in this directory. The [theorem](LengthProof.lean) reads [example.py](example.py) and proves that the result equals the length of the input for every finite list. Replacing the return expression with `0` makes the proof fail on the next build.

This example is a separate Lake project. Its [lakefile](lakefile.toml) imports the shared package by a relative path and registers the Python source as an input of the proof library. For a project in another repository, use the [Git dependency declaration](../../README.md#using-the-package) instead.
