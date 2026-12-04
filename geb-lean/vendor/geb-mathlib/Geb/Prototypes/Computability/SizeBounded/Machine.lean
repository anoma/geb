/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
-- Modified from geb-mathlib by scripts/geb-mathlib-backport.patch.
module

public import Geb.Prototypes.Computability.SizeBounded.Machine.Compile

set_option doc.verso true

/-!
# The machine calculus

Index for the modules on the machine calculus: the register layout on the
work tapes of a {lit}`Turing.MultiTapeTM` and the contract a program of the
calculus satisfies, the sequencing of programs, the phase machines that move
one head, the primitives sequenced from them, the recursion loop, and the
compilation of the size-bounded algebra into the calculus.
-/
