/-
Copyright (c) 2026 Terence Rokop. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Rokop
-/
module

public import Geb.Prototypes.Kernel.Basic
public import Geb.Prototypes.Kernel.Blake3

set_option doc.verso true

/-!
# The host binding of BLAKE3 in place of the hash written in Geb

An acceleration of a program written in Geb is native code run in place of the program's own,
bound to it by the program's name and proved to compute what the program computes. The hash
written in Geb ({lit}`bootstrap/blake3.geb`, {lit}`Blake3.blake3`) computes BLAKE3
\[OConnorAumassonNevesWilcoxOHearn2020\] by arithmetic on natural numbers, the kernel
having no operations on the bits of a word; it is accelerated by the host binding
{name}`Geb.Blake3.hash`, which computes on words of 32 bits.

The hash written in Geb is a function of lists of trees. {lit}`hashRun` takes that function and
gives a function of the same lists: where every tree is the leaf of a byte, the leaves of the
bytes of the host binding's digest, and elsewhere the given function's value. The two are equal
at every argument ({lit}`hashRun_eq`) for a given function that agrees with the host binding at
the representations of lists of bytes ({lit}`Agrees`), which the agreement of the hash written in
Geb states of the Lean the bootstrap compiler emits from it. The Lean the compiler emits is bound
to {lit}`hashRun` at the program's definition by {lit}`scripts/bootstrap.sh`.

## Main definitions

* {lit}`HashRun` — the type of the hash as the program written in Geb defines it.
* {lit}`encBytes`, {lit}`decBytes` — a list of bytes as a list of leaves, and the bytes a list
  of leaves represents.
* {lit}`hashRun` — the host binding at the representations, and the given hash elsewhere.
* {lit}`Agrees` — a hash of lists of trees agrees with the host binding at the representations.
* {lit}`hashRunShadow` — the accelerated hash run beside the given one and compared.

## Main statements

* {lit}`hashRun_eq`, {lit}`hashRunShadow_eq` — the accelerated hash, and the accelerated hash run
  beside the given one and compared, is the given one, where that agrees with the host binding at
  the representations.

## References

* \[OConnorAumassonNevesWilcoxOHearn2020\] — the specification of BLAKE3.

## Tags

hash, BLAKE3, acceleration, agreement
-/

@[expose] public section

namespace Geb.Blake3.Accelerate

open Geb.Kernel (Tree leaf)
open scoped FinEnum

/-- The hash as the program written in Geb defines it, a function of lists of trees, each byte a
leaf. -/
abbrev HashRun : Type := List Tree → List Tree

/-- A list of bytes as the list of the leaves of their values. -/
def encBytes (bs : List UInt8) : List Tree := bs.map fun b ↦ leaf b.toNat

/-- The byte a tree represents: the leaf of a label below 256. -/
def decByte (t : Tree) : Option UInt8 :=
  if t.children.isEmpty && decide (t.label < 256) then some t.label.toUInt8 else none

/-- The bytes a list of trees represents, where each tree represents one. -/
def decBytes (ts : List Tree) : Option (List UInt8) := ts.mapM decByte

/-- A tree read as a byte is the leaf of that byte's value. -/
theorem leaf_of_decByte {t : Tree} {b : UInt8} (h : decByte t = some b) : leaf b.toNat = t := by
  unfold decByte at h
  split at h
  · next hc =>
    obtain ⟨hcs, hl⟩ := Bool.and_eq_true_iff.mp hc
    cases h
    have hlt : t.label < 256 := of_decide_eq_true hl
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    calc leaf t.label = RoseTree.node t.label t.children := by
          rw [List.isEmpty_iff.mp hcs]; rfl
      _ = t := RoseTree.node_label_children t
  · cases h

/-- Trees read as bytes are those bytes' representation. -/
theorem encBytes_of_decBytes (ts : List Tree) :
    ∀ bs : List UInt8, decBytes ts = some bs → encBytes bs = ts :=
  List.rec (motive := fun ts ↦ ∀ bs : List UInt8, decBytes ts = some bs → encBytes bs = ts)
    (fun _ h ↦ by cases h; rfl)
    (fun t ts ih _ h ↦ by
      unfold decBytes at h
      rw [List.mapM_cons] at h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs', hbs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact congrArg₂ List.cons (leaf_of_decByte hb) (ih bs' hbs)) ts

/-- The host binding in place of a hash of lists of trees: at the leaves of bytes, the leaves of
the bytes of the host binding's digest, and the given hash's value elsewhere. -/
def hashRun (geb : HashRun) : HashRun := fun ts ↦
  match decBytes ts with
  | some bs => encBytes (Blake3.hash bs)
  | none => geb ts

/-- A hash of lists of trees agrees with the host binding at the representations: at the leaves of
every list of bytes, its value is the leaves of the bytes of the host binding's digest. -/
def Agrees (geb : HashRun) : Prop :=
  ∀ bs : List UInt8, geb (encBytes bs) = encBytes (Blake3.hash bs)

/-- The accelerated hash is the given one, where the given one agrees with the host binding at the
representations. -/
theorem hashRun_eq {geb : HashRun} (h : Agrees geb) : hashRun geb = geb := by
  funext ts
  unfold hashRun
  split
  · next bs hbs =>
    rw [← encBytes_of_decBytes ts bs hbs]
    exact (h bs).symm
  · rfl

/-- The accelerated hash run beside the given one and compared: the accelerated hash's value
where the two are one, and otherwise the given hash's, with a report of the difference on the
standard error. The Lean the compiler emits is bound to it in place of {name}`hashRun` where the
environment variable {lit}`GEB_ACCELERATION` is {lit}`shadow` when {lit}`scripts/bootstrap.sh`
emits it, so that a run compares the host binding with the hash written in Geb at every list it
hashes. -/
def hashRunShadow (geb : HashRun) : HashRun := fun ts ↦
  let a := hashRun geb ts
  let b := geb ts
  if a = b then a
  else dbgTrace "acceleration: Geb.Blake3.hash differs from Blake3.blake3" fun _ ↦ b

/-- The accelerated hash run beside the given one and compared is the given one, where the given
one agrees with the host binding at the representations. -/
theorem hashRunShadow_eq {geb : HashRun} (h : Agrees geb) : hashRunShadow geb = geb := by
  funext ts
  unfold hashRunShadow
  rw [hashRun_eq h]
  simp only [↓reduceIte]

end Geb.Blake3.Accelerate

end
