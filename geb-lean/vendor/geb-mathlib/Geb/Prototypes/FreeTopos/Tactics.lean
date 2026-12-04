/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
-- Modified from geb-mathlib by scripts/geb-mathlib-backport.patch.
module


set_option doc.verso true

/-!
# Tactics of the internal language

Provers of the internal language's equations composed from the prover
({lit}`Geb.FreeTopos.Internal.byNorm` and the provers beside it): proofs by reduction, by
induction and case analysis, with hypotheses, by search, about the translation's trees, and by
cases on a member of a datatype. The proofs about the compiler's components made in the language
compose them.
-/
