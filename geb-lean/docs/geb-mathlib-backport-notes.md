# geb-mathlib back-port notes

<!-- START doctoc generated TOC please keep comment here to allow auto update -->
<!-- DON'T EDIT THIS SECTION, INSTEAD RE-RUN doctoc TO UPDATE -->
## Contents

- [Categories](#categories)
  - [1. `GebMeta` not vendored](#1-gebmeta-not-vendored)
  - [2. `linter.checkUnivs` configuration absent in v4.29](#2-lintercheckunivs-configuration-absent-in-v429)
  - [3. `ConcreteCategory` redesign (mathlib pull request 34741)](#3-concretecategory-redesign-mathlib-pull-request-34741)
  - [4. Eliminator motive or functional argument left as an unreduced beta-redex](#4-eliminator-motive-or-functional-argument-left-as-an-unreduced-beta-redex)
  - [5. `simp` rewriting under dependent proof arguments narrowed in v4.33](#5-simp-rewriting-under-dependent-proof-arguments-narrowed-in-v433)
  - [6. Explicit universe arguments in generalized field notation](#6-explicit-universe-arguments-in-generalized-field-notation)
  - [7. `rw`'s closing `rfl` runs at reducible transparency](#7-rws-closing-rfl-runs-at-reducible-transparency)
  - [8. Derived `Repr` instances carry an unused precedence argument](#8-derived-repr-instances-carry-an-unused-precedence-argument)
  - [9. Subobject classifier moved out of `Topos` in v4.33](#9-subobject-classifier-moved-out-of-topos-in-v433)
  - [10. `simp` leaves a `cast`'s proof argument unfolded](#10-simp-leaves-a-casts-proof-argument-unfolded)
  - [11. Conditional-rewrite lemmas renamed in v4.34](#11-conditional-rewrite-lemmas-renamed-in-v434)
  - [12. `Computability.Encoding` alphabet became a parameter](#12-computabilityencoding-alphabet-became-a-parameter)
  - [13. `unusedArguments` reports a constant function](#13-unusedarguments-reports-a-constant-function)
  - [14. Declaration reached upstream through a wider import closure](#14-declaration-reached-upstream-through-a-wider-import-closure)
  - [15. `Arrow.mk_eq_mk_iff` states its endpoints through `𝟭 C`](#15-arrowmk_eq_mk_iff-states-its-endpoints-through-%F0%9D%9F%AD-c)
  - [16. `isDefEq` transparency changed in v4.34](#16-isdefeq-transparency-changed-in-v434)
  - [17. Mathlib modules moved to new paths](#17-mathlib-modules-moved-to-new-paths)
  - [18. `List.sum_le_card_nsmul` renamed to `List.sum_le_length_nsmul`](#18-listsum_le_card_nsmul-renamed-to-listsum_le_length_nsmul)
  - [19. `ULift.ext` takes its two points implicitly](#19-uliftext-takes-its-two-points-implicitly)
  - [20. `Functor.Elements` refactored into structures](#20-functorelements-refactored-into-structures)
  - [21. `PFunctor.Obj.mk` named constructor](#21-pfunctorobjmk-named-constructor)
  - [22. `Relation.EqvGen.mono` stated as an inclusion of relations](#22-relationeqvgenmono-stated-as-an-inclusion-of-relations)
  - [23. `Decidable` restated as a structure in v4.35](#23-decidable-restated-as-a-structure-in-v435)
  - [24. `convert` closes function-equation goals that upstream leaves open](#24-convert-closes-function-equation-goals-that-upstream-leaves-open)
  - [25. Equation lemmas of `decPfStep` time out in v4.29](#25-equation-lemmas-of-decpfstep-time-out-in-v429)
  - [26. A list element surfaces as `List.get` after a `Prod` match](#26-a-list-element-surfaces-as-listget-after-a-prod-match)
  - [27. `List.nodup_iff_count_of_mem` added to Lean core](#27-listnodup_iff_count_of_mem-added-to-lean-core)
  - [28. `unusedArguments` exempts arguments named with a leading underscore](#28-unusedarguments-exempts-arguments-named-with-a-leading-underscore)
  - [29. `Wiring.force_force` exceeds the default heartbeat limit in v4.29](#29-wiringforce_force-exceeds-the-default-heartbeat-limit-in-v429)
  - [30. `haveI`/`letI` linter module added in v4.36](#30-haveileti-linter-module-added-in-v436)
  - [31. Universe level of `ULift.down` left unassigned in v4.29](#31-universe-level-of-uliftdown-left-unassigned-in-v429)
  - [32. `List.filterMap_congr` takes a list equation in v4.37](#32-listfiltermap_congr-takes-a-list-equation-in-v437)
  - [33. Equation lemmas keep root `let` bindings in v4.37](#33-equation-lemmas-keep-root-let-bindings-in-v437)
  - [34. `linter.longDeclaration` option absent in v4.29](#34-linterlongdeclaration-option-absent-in-v429)
  - [35. `{name}` role naming a declaration of an excluded module](#35-name-role-naming-a-declaration-of-an-excluded-module)
  - [36. `Nat.repeat` renamed to `Nat.iterate` in v4.38](#36-natrepeat-renamed-to-natiterate-in-v438)
- [Updating the patch for a new upstream](#updating-the-patch-for-a-new-upstream)
  - [The no-op condition](#the-no-op-condition)
- [Module exclusion](#module-exclusion)
  - [Mechanism](#mechanism)
  - [Current exclusions](#current-exclusions)
- [Tooling notes](#tooling-notes)

<!-- END doctoc generated TOC please keep comment here to allow auto update -->

These notes catalogue the categories of change in
`scripts/geb-mathlib-backport.patch`, which adapts the vendored
`geb-mathlib` `Geb` source (mathlib `v4.38.0-rc2`) to compile under this
repository's `v4.29.0-rc6`. When a refresh fails, check whether the new
failure matches a category below (extend the corresponding hunk) or is
genuinely new (decide the adaptation, add a category here).

## Categories

### 1. `GebMeta` not vendored

- Upstream cause: `GebMeta` is a separate library, not vendored (its
  `@[env_linter]` would mis-audit `geb-lean`). The `Geb` index imports
  it, and each literate module (upstream `docs/rules/lean-coding.md`
  § Literate modules) carries `meta import GebMeta` for the `{citeKey}`
  docstring role it defines, writing its docstrings as Verso markup
  under `set_option doc.verso true`.
- v4.29 symptom: `unknown module prefix 'GebMeta'` building the `Geb`
  index or a literate module. The pinned toolchain accepts `doc.verso`
  and the `{name}`, `{lit}`, and `{option}` roles; only `{citeKey}` is
  unknown to it, and a bare `[Key]` under `doc.verso` is a link-syntax
  error. A `{name}` role naming a `GebMeta` declaration, as
  `Prototypes/LargeIR/Grothendieck.lean`'s module docstring does with
  `GebMeta.classicalAllowedModules`, reports `Unknown constant`: the
  role resolves the constant it names, and the constant is absent.
- Adaptation: `scripts/refresh-geb-mathlib.sh` deletes every import of
  `GebMeta`, in any of the module system's four import forms; rewrites
  each ``{citeKey}`Key` `` span to `\[Key\]`, the `doc.verso` spelling of
  mathlib's bare `[Key]` citation form (the conversion upstream's
  `scripts/extract-pr.sh` applies at extraction); and rewrites each
  ``{name}`GebMeta.Decl` `` span to ``{lit}`GebMeta.Decl` ``, which
  renders the same text without resolving it. The pass
  runs after `git apply`, as module exclusion does, so no patch hunk is
  involved and a newly-ingested literate module needs no patch
  extension. `PROVENANCE.md` records the pass.

### 2. `linter.checkUnivs` configuration absent in v4.29

- Upstream cause: `geb-mathlib` suppresses the `linter.checkUnivs`
  universe linter on its `Slice` and `Presheaf` structures and on the
  `IndRec` declarations whose separated arity universes `uA`/`uB`
  appear only together under `max`. As of upstream commit `0a772c2`
  the suppression is the `set_option linter.checkUnivs false in` lines
  alone; the `@[nolint checkUnivs]` attributes were removed upstream.
- v4.29 symptom: `Unknown option 'linter.checkUnivs'`; without a
  replacement suppression, the `checkUnivs` env-linter then fires on
  the structures under `lake lint`.
- Adaptation: delete the `set_option linter.checkUnivs false in` lines
  and insert an `@[nolint checkUnivs]` attribute between each affected
  declaration's docstring and its `structure` or `def` keyword
  (`nolint` is the v4.29-compatible suppression). Where the
  declaration already carries an attribute list, the suppression joins
  it in place (`@[expose, nolint checkUnivs]`). The affected
  structures are `SliceDomPFunctor` and `SlicePFunctor` in
  `Slice/Basic.lean`; `PresheafDomPFunctorData`,
  `PresheafDomPFunctor`, `PresheafPFunctorData`, and `PresheafPFunctor`
  in `Presheaf/Basic.lean`; and `FinitePresheafPFunctor` in
  `Presheaf/Finite/Basic.lean`. The affected definitions in
  `Slice/Basic.lean` are `SliceDomPFunctor.prod`,
  `SliceDomPFunctor.representable`, `SliceDomPFunctor.prodSlice`,
  `SlicePFunctor.coprod`, and `SlicePFunctor.ofFamily`; those in
  `IndRec/Basic.lean` are `IR.Shape`, `IR.pFunctor`, `IR.Obj`,
  `IR.ObjFst`, `IR.Dest`, `IR.Alg`, the top-level `IR`, and
  `IR.interpObjIota`; those in `IndRec/Slice.lean` are `IR.sliceCode`,
  `IR.toSlicePFunctorIota`, `IR.toSlicePFunctorSigma`,
  `IR.toSlicePFunctorDelta`, and `IR.toSlicePFunctorAlg`. The affected
  declarations in `IndRec/W.lean` are `IR.PosToSliceSig`,
  `IR.posToSliceIota`, `IR.posToSliceSigma`, `IR.posToSliceDelta`,
  `IR.PosSlice`, `IR.posSliceIota`, `IR.posSliceSigma`,
  `IR.posSliceDelta`, `IR.posSliceAlg`, `IR.posSlice`,
  `IR.posSlice_interp`, `IR.posSlice_spf`, `IR.W`, `IR.wDecode`,
  `IR.wObj`, `IR.W.mk`, and `IR.wDecode_mk`; those in
  `IndRec/Indexed.lean` are `IIR.Shape`, `IIR.Direction`,
  `IIR.pFunctor`, `IIR.Obj`, `IIR.Alg`, `IIR.Alg.toHom`, the top-level
  `IIR`, `IIR.FamSlice`, `IIR.interpAlg`, `IIR.interp`, `IIR.toIRAlg`,
  `IIR.toIR`, `IIR.W`, and `IIR.wDecode`. The affected abbreviation in
  `Prototypes/MType/Depth.lean` is `Depth`.
- Further sites, without an upstream suppression: the structures
  `ToposData` and `ChosenTopos` in `Prototypes/FreeTopos/Chosen.lean`
  and `FreeArity` in `Prototypes/QuotientPRA/FreeArity.lean` carry no
  `set_option linter.checkUnivs false in` upstream, and under
  `lake lint -- Geb` the v4.29 `checkUnivs` env-linter reports each
  (`universes [u, v] only occur together`, respectively `[uA, uB]`).
  Each receives the same `@[nolint checkUnivs]` attribute.
  `Prototypes/FreeTopos/Chosen.lean` imports nothing, so, as for
  `Prototypes/ParanaturalRank.lean` in category 13, add
  `public import Batteries.Tactic.Lint` to its import block.
- Prose adaptation: the module docstrings of `Presheaf/Basic.lean` and
  `IndRec/Basic.lean` describe the suppression as
  "The `linter.checkUnivs false` option suppresses the ...". Because
  the option line is deleted and the attribute inserted, reword to
  "The `@[nolint checkUnivs]` attribute suppresses the ..." so the
  docstring describes the code as it stands in v4.29.

### 3. `ConcreteCategory` redesign (mathlib pull request 34741)

- Upstream cause: the post-`HasForget` `ConcreteCategory` adds the
  `ConcreteCategory.hom` accessor, `ConcreteCategory.comp_apply`,
  `ConcreteCategory.hom_ext`, and `ConcreteCategory.hom_ofHom`; the same
  redesign routes a `Type`-category morphism through the `TypeCat.Fun`
  coercion layer, with `TypeCat.Fun.toFun_apply` and
  `NatTrans.naturality_apply` reading through it. In v4.29 an `Over`
  base map, an `Iᵒᵖ ⥤ Type` presheaf map, and a `Type`-category
  morphism are already functions, so neither the accessors nor the
  coercion layer exist.
- v4.29 symptom: `Unknown identifier 'ConcreteCategory.hom'` /
  `'ConcreteCategory.comp_apply'` / `'ConcreteCategory.hom_ext'` /
  `'ConcreteCategory.hom_ofHom'` / `'TypeCat.Fun.toFun_apply'` /
  `'TypeCat.ofHom'`, or
  `Unknown constant 'CategoryTheory.NatTrans.naturality_apply'`, or
  `cannot coerce to function` on an explicit `⇑` applied to a
  `Type`-category morphism, followed by cascading type mismatches in
  each declaration mentioning the one that failed.
- Adaptation in `Slice/Functor.lean`: drop the `ConcreteCategory.hom`
  wrapper (and its two docstring mentions); rewrite the `over_hom_comp`
  proof to `exact congrFun (Over.w g) z`.
- Adaptation in `Presheaf/Basic.lean`: the input-presheaf `map`
  naturality proof closes with
  `simp only [← ConcreteCategory.comp_apply]; rw [α.naturality f.op]`.
  Replace both tactics with `exact FunctorToTypes.naturality _ _ α f.op _`,
  the `Type`-valued naturality lemma whose statement is the goal
  (`α.app Y (Z.map f x) = Z'.map f (α.app X x)`).
- Adaptation in `Presheaf/W.lean` (`value_wRestrTree`): the same
  `ConcreteCategory.comp_apply` gap appears in a naturality step, a
  term-mode proof chaining `ConcreteCategory.comp_apply` and
  `ConcreteCategory.congr_hom`. Replace the chain with the term
  `(FunctorToTypes.naturality _ _ α f.op _).symm`; the `.symm` is
  needed because this goal is the naturality equation with sides
  reversed.
- Adaptation in `Univariate/W.lean` (`wElim`, `wUniqueHom`): the algebra
  structure map and the algebra-morphism component are morphisms of
  `Type (max uA uB)`, read through `ConcreteCategory.hom` and compared
  with `ConcreteCategory.hom_ext`. Drop the wrapper, replace
  `ConcreteCategory.hom_ext _ _` with `funext`, and replace
  `ConcreteCategory.congr_hom g.h` with `congrFun g.h`: in v4.29 the
  morphism is the function and its equation is the function equation.
- Adaptation in `Prototypes/PresheafIRProto/Basic.lean`
  (`postcompArityHom`): the arity-hom naturality proof closes with
  `simp only [← ConcreteCategory.comp_apply]; rw [ν.naturality f.op]`.
  Replace both tactics with
  `exact FunctorToTypes.naturality _ _ ν f.op _`, as in
  `Presheaf/Basic.lean` above.
- Adaptation in `Prototypes/PresheafIRProto/Codes.lean`
  (`BaseArity.reindexHom`): the naturality proof strips the coercion
  layers with
  `simp only [TypeCat.Fun.toFun_apply, comp_apply, ConcreteCategory.hom_ofHom]`
  before `exact congrFun (hP.reindex_naturality g f.unop).symm d`.
  Delete the `simp only` line; in v4.29 the goal is already the
  function equation the `exact` closes.
- Adaptation in `Prototypes/PresheafIRProto/Functor.lean`
  (`arityHomEquivNatTrans`): the backward direction re-states
  naturality with `NatTrans.naturality_apply α f.op b`. Replace it
  with `FunctorToTypes.naturality _ _ α f.op b`.
- Adaptation in `CategoryTheory/DiscreteFibration/FiberPresheaf.lean`:
  `fiberPresheaf` wraps its `map` field in `TypeCat.ofHom` and proves
  the two functor laws by `ConcreteCategory.hom_ext _ _`. Drop the
  wrapper and replace `ConcreteCategory.hom_ext _ _` with `funext`; the
  two laws then read `funext fun c => D.restrict_id c` and
  `funext fun c => D.restrict_comp g'.unop g.unop c`. In the same
  module, `fiberPresheafEquiv` reads a functor's identity law through
  `ConcreteCategory.congr_hom (F.map_id _)`; replace that with
  `congrFun (F.map_id _)` at both occurrences.
- Adaptation in `CategoryTheory/DiscreteFibration/Packaged.lean`
  (`fiberPresheafIso`): the naturality component is
  `ConcreteCategory.hom_ext _ _ fun x => by ...`. Replace
  `ConcreteCategory.hom_ext _ _` with `funext`.
- Adaptation in `Prototypes/LargeIR/Basic.lean` (`ofSliceHom`) and
  `Prototypes/LargeIR/Morphism.lean` (`arrowHom`): the naturality
  square's nontrivial case is closed by
  `congrArg TypeCat.ofHom hh.symm` (respectively `w.symm`), transporting
  the function equation across the coercion layer. Drop the
  `congrArg TypeCat.ofHom`; in v4.29 the equation of morphisms is the
  function equation.
- Adaptation in `Prototypes/LargeIR/Grothendieck.lean`: `famFib` passes
  the index map to `Pi.comap` as `⇑h.unop`, and `homGrEquiv` reads a
  morphism's components back as `⇑(CoGrothendieck.homBase f)` and
  `⇑(CoGrothendieck.homFiber f u)`. Drop the three `⇑` coercions; in
  v4.29 each morphism is the function.
- Adaptation in `Mathlib/Data/PFunctor/Presheaf/WalkingArrow.lean`
  (`baseNode`): the compatibility proof closes with
  `exact (Z.map_id_apply _ _).symm` on a presheaf
  `Z : (Fin 2)ᵒᵖ ⥤ Type uZ`, reported as
  `` Invalid field `map_id_apply` ``. Replace it with
  `exact (FunctorToTypes.map_id_apply Z _).symm`, the `Type`-valued
  identity-law lemma whose statement is the goal.
- Adaptation in `Prototypes/QuotientPRA/Basic.lean`,
  `Prototypes/QuotientPRA/Signature.lean` (`W_map_id_apply`),
  `Prototypes/QuotientPRA/InitialModel.lean` (`algNode_unit_freeNode`),
  and `Prototypes/QuotientPRA/FreeArity.lean` (`freeNode`,
  `map_freeNode`): the functor laws of a presheaf of types are applied
  as `Functor.map_comp_apply` and `Functor.map_id_apply`, reported as
  ``Unknown constant `CategoryTheory.Functor.map_comp_apply` `` and
  `` `CategoryTheory.Functor.map_id_apply` ``. Substitute
  `FunctorToTypes.map_comp_apply` and `FunctorToTypes.map_id_apply`,
  whose statements are the same; the latter takes the object
  implicitly, so the explicit object argument is dropped
  (`FunctorToTypes.map_id_apply X t` for
  `Functor.map_id_apply X ⟨termObj i⟩ t`).
- Adaptation in `Prototypes/QuotientPRA/Basic.lean`
  (`naturality_apply`) and `Prototypes/MType/Presheaf.lean`
  (`sliceStep_map`): the term-mode chain of `ConcreteCategory.comp_apply`
  and `ConcreteCategory.congr_hom` of `value_wRestrTree` above proves the
  naturality equation in its own orientation. Replace it with
  `FunctorToTypes.naturality _ _ α g x` (respectively
  `_ _ α f.op y`). The docstring of `naturality_apply` names
  `ConcreteCategory.comp_apply` in a `{name}` role, which fails to
  resolve under v4.29, to explain the chain; drop that sentence with the
  chain.
- Adaptation in `Prototypes/Typechecker.lean` (`interpretation`,
  `interpretation_faithful`): the functor's `map` field wraps the
  restriction in `TypeCat.ofHom`, and faithfulness reads the two
  morphisms back as functions through
  `congrArg (fun k : Fiber X ⟶ Fiber Y ↦ (k : Fiber X → Fiber Y))`.
  Drop the wrapper and pass the hypothesis to `Hom.ext` directly; in
  v4.29 the morphism is the function.

### 4. Eliminator motive or functional argument left as an unreduced beta-redex

- Upstream cause: a proof applies a dependent eliminator with an
  explicit `motive`, or a uniqueness principle at an explicit
  functional argument, and enters the minor premise via
  `fun ... => by ...`. The affected sites are `elimData_valid` in
  `Slice/W.lean` and `wValidBool_eq_true_iff` in `Slice/Decidable.lean`
  (both `WType.rec`), `isHereditarilyNaturalBoolCore_eq_true_iff` in
  `Presheaf/Decidable.lean` (`SlicePFunctor.W.induction`),
  `ofRose_toRose` in `Prototypes/ConcreteSyntax.lean` (`Ast.ind`),
  `length_spell` in `Data/Tree/Ranked/Preorder.lean`,
  `length_fold_le_of_growth` in
  `Prototypes/Computability/CobhamFoldProto/Variable.lean`, and
  `dropEntry_algPara` in
  `Prototypes/Computability/CobhamFoldProto/Destruct.lean` (all three
  `RankedAlphabet.Term.induction`),
  `scanFinal_replicate_false` in
  `Prototypes/Computability/CobhamFoldProto/Layout.lean` (`Nat.rec`),
  `length_lengths` and `sum_lengths` in
  `Prototypes/Computability/BitTree/Elias/Tree.lean` (`tree_ind`, at an
  explicit `P`), `length_stepEnv_le` in
  `Prototypes/Computability/SizeBounded/Basic.lean` and `sem_updEnv`
  and `regs_eq` in
  `Prototypes/Computability/SizeBounded/Logspace/WTree/BitFold.lean`
  (all three `Fin.addCases`),
  `eq_map_of_forall₂` in
  `Prototypes/FreeTopos/Internal/Substitution.lean`
  (`List.Forall₂.rec`), `unit_eq_of_isModelHom` in
  `Prototypes/QuotientPRA/InitialModel.lean` (`FreeArity.W_induction`),
  and `Term.fold_map` in
  `Prototypes/Computability/CobhamFoldProto/Fold.lean`, where the
  unreduced application is not a motive but the carrier map
  `fun t ↦ e (Term.fold R alg t)` supplied to `Term.fold_unique`. Two
  sites in `Prototypes/Computability/SizeBounded/Cost.lean` are of the
  latter kind: `time_evalValueC` passes a value family
  `fun l ↦ (evalSRNC ...).value` to `length_stepEnv_le`, and
  `isPolyBounded_timePoly` passes `p := fun m ↦ (m + 1) + (m + 1)` to
  `isPolyBounded_of_le`; in each the bound obligation on the
  applied lambda is discharged by `omega`, which treats the
  unreduced application and its reduct as distinct atoms. The motive
  sites further include `redecorate_extract` in
  `Prototypes/RoseTree/Decorated.lean` and `elim_isTyStepFast` in
  `Prototypes/FreeTopos/Internal/Compile.lean` (both `RoseTree.ind`, at
  an explicit `P`); `iterate_liftR_id` in
  `Prototypes/LF/Metatheory/Rename.lean`, `HoleRen.iterate` in `Prototypes/LF/Metatheory/HSubstRename.lean`,
  and `numTm_replicate` in `Prototypes/LF/Topos/ProofSound.lean` (all
  three `Nat.rec`); and `varType_append` in
  `Prototypes/LF/Metatheory/Substitution.lean` and `hsubs_tp_fwd`,
  `headDepth_piTele`, and `headDepth_piTele_snd` in
  `Prototypes/LF/Topos/Telescope.lean` (all four `List.rec`;
  `varType_append` and `headDepth_piTele_snd` in both minor premises).
  Bound obligations on an applied index map `fun i ↦ ...`, discharged
  by `omega`, occur in `encCtx_closed` in
  `Prototypes/LF/Topos/Telescope.lean`, twice in `encTy_pred` in
  `Prototypes/LF/Topos/Adequacy.lean`, and in `TmCtx.consTm`,
  `termOf_consTm`, and `termOf_inst` in
  `Prototypes/LF/Topos/ProofSound.lean`. In `left_ne_right` in
  `Prototypes/InteractionNet/RedexDiamond.lean` the unreduced
  application is the type of a hypothesis `he`, obtained by
  `congrArg₂` at the functional argument
  `fun a b ↦ (s.rule (label a) (label b)).isSome` and rewritten by
  `rw [ho, q.rule_eq] at he`.
- v4.29 symptom: the goal is `(fun w => ...) (WType.mk a f)` — the motive
  lambda is not beta-reduced at the constructor — so the opening
  `rw` reports "Did not find an occurrence of the pattern" (the rewritten
  subterm is hidden inside the unapplied lambda). Later mathlib
  elaborates the motive application in reduced form, so upstream needs no
  such step.
- Adaptation: prepend `beta_reduce` as the first tactic of the minor
  premise, exposing the subterm for the existing rewrite. The induction
  hypothesis stays in unreduced form, which is harmless: it is used only
  where its type is needed up to beta. For the hypothesis in
  `left_ne_right`, insert `beta_reduce at he` before the rewrite.

### 5. `simp` rewriting under dependent proof arguments narrowed in v4.33

- Upstream cause: `Presheaf/Carrier.lean`'s `nodeNatural_forgetNode`
  closes its converse direction with
  `exact h.trans (F.restrTree_congr S g (value_down n b) _ _)`. The
  `restrTree_congr` bridge compensates for v4.33's `simp`, which no
  longer rewrites the `value_down` occurrence sitting under
  `restrTree`'s dependent head-index proof argument.
- v4.29 symptom: `simp only [value_down n, map_down g] at h`
  rewrites that occurrence as well, so the bridge's left-hand side no
  longer occurs in `h`: application type mismatch on the `h.trans`
  argument.
- Adaptation: close with `exact h` (drop the `.trans` bridge). The
  `restrTree_congr` lemma compiles under v4.29 and is left unmodified;
  `Prototypes/MType/Presheaf.lean` uses it elsewhere.

### 6. Explicit universe arguments in generalized field notation

- Upstream cause: `Univariate/W.lean`, `Univariate/Initial.lean`, and
  `Slice/Functor.lean` instantiate `PFunctor.functor` at an explicit
  universe list written in generalized field notation on a local
  variable: `P.functor.{uA, uB, max uA uB}` and
  `F.toPFunctor.functor.{uA, uB, uD}`; `FinCat/Hom2.lean`'s
  `Hom₂.toNatTrans` states its result type through
  `F.toFunctor.{v, u}` on the local variables `F` and `G`.
  `Presheaf/Carrier.lean` and `Prototypes/QuotientPRA/Obstruction.lean`
  (in two `variable` blocks) bind a fixed point as
  `S : F.toSlicePFunctor.FixedPoint.{max uA uB}`, and
  `Prototypes/MType/Slice.lean`'s `fixedPoint` states its type as
  `F.FixedPoint.{max uA uB}`.
- v4.29 symptom: ``invalid use of explicit universe parameters, `P` is a
  local variable``. v4.29 binds the universe list to the local variable
  the notation is applied to, rather than to the constant the notation
  resolves to.
- Adaptation: write the application in prefix form, so the universe list
  sits on the constant: `PFunctor.functor.{uA, uB, max uA uB} P`,
  `PFunctor.functor.{uA, uB, uD} F.toPFunctor`, and
  `NatTrans (Hom.toFunctor.{v, u} F) (Hom.toFunctor.{v, u} G)`, and
  `SlicePFunctor.FixedPoint.{max uA uB} F.toSlicePFunctor` and
  `SlicePFunctor.FixedPoint.{max uA uB} F`.

### 7. `rw`'s closing `rfl` runs at reducible transparency

- Upstream cause: `FinSetSkel/Exponential/Closed.lean`'s
  `expHomEquiv_naturality` proves its whiskering step `hten` by
  `rw [comp_get, whiskerLeft_get]` alone.
- v4.29 symptom: `unsolved goals`, on a goal whose two sides are the
  same term at the two spellings `Fin (X ⊗ Z').len` and
  `Fin (X.len * Z'.len)` of the index type. The two are definitionally
  equal — `⊗` is `FinSetSkel.prodObj` on the nose — but not reducibly
  so, and `rw` closes a residual goal only with `with_reducible rfl`.
- Adaptation: append `rfl`, which runs at default transparency:
  `rw [comp_get, whiskerLeft_get]; rfl`.
- Second site: `Prototypes/PresheafIRProto/Codes.lean`'s
  `isFunctorial_pullback` closes its `reindex_id` field with a `rw`
  whose residual goal is `cast ⋯ d = cast ⋯ d`. The two transport
  proofs are definitionally equal by proof irrelevance but not
  reducibly so. Append `rfl` after the `rw`.

### 8. Derived `Repr` instances carry an unused precedence argument

- Upstream cause: `FinSetSkel/Basic.lean` declares the objects with
  `deriving DecidableEq, Repr`, `Prototypes/ConcreteSyntax.lean`
  declares `Ann` with `deriving Repr, DecidableEq, Inhabited`,
  `Prototypes/Computability/SizeBounded/Cost.lean` declares `Account`
  with `deriving DecidableEq, Repr`, and
  `Prototypes/Computability/SizeBounded/Logspace/Rep.lean` declares
  `Rep` with `deriving DecidableEq, Repr, Inhabited`; likewise
  `Prototypes/SuccinctTree.lean` (`Summary`), under
  `Prototypes/Computability/SizeBounded/Logspace/WTree/`,
  `NumScan.lean` (`Numeral.NState`), `Positions.lean` (`Loc`,
  `Node`), `Children.lean` (`ChildReg`), `Events.lean` (`Event`), and
  `Nodes.lean` (`NodeReg`), and
  `Prototypes/Computability/SizeBounded/Logspace/EliasTree/Scanner.lean`
  (`Counters`), `Prototypes/Kernel/Document.lean` (`Line`,
  `Trivia`), and `Prototypes/Kernel/SourceAnnotation.lean` (`Origin`,
  `Note`).
- v4.29 symptom: the `unusedArguments` env-linter reports
  `instReprFinSetSkel.repr argument 2 prec✝ : ℕ` (respectively
  `instReprAnn.repr argument 2 prec✝ : ℕ`,
  `instReprAccount.repr argument 2 prec✝ : ℕ`,
  `instReprRep.repr argument 2 prec✝ : ℕ`, `instReprSummary.repr`,
  `instReprNState.repr`, `instReprLoc.repr`, `instReprNode.repr`,
  `instReprChildReg.repr`, `instReprEvent.repr`,
  `instReprNodeReg.repr`, `instReprCounters.repr`,
  `instReprLine.repr`, `instReprTrivia.repr`, `instReprOrigin.repr`,
  and `instReprNote.repr`)
  under `lake lint`; v4.29's
  `Repr` deriving handler emits a `repr` that ignores the precedence
  argument for a structure whose representation needs no
  parenthesisation.
- Adaptation: suppress the linter on the generated declaration,
  `attribute [nolint unusedArguments] instReprFinSetSkel.repr`
  (respectively `attribute [nolint unusedArguments] instReprAnn.repr`
  and `attribute [nolint unusedArguments] instReprAccount.repr`),
  after the structure (the attribute cannot be attached to a `deriving`
  clause).

### 9. Subobject classifier moved out of `Topos` in v4.33

- Upstream cause: `CategoryTheory/ElementaryTopos.lean`,
  `FinSetSkel/Classifier/Instance.lean`, and
  `Prototypes/Typechecker/Instances.lean` import
  `Mathlib.CategoryTheory.Subobject.Classifier.Defs` and name the
  structure `Subobject.Classifier`; the last also names the class
  `HasSubobjectClassifier`. `Prototypes/FreeTopos/Topos.lean`
  (`classifier`) names the structure and its `mkOfTerminalΩ₀` through
  the same qualifier, reaching the module through
  `CategoryTheory/ElementaryTopos.lean`.
- v4.29 symptom: `unknown module` on the import, and
  ``Unknown identifier `HasSubobjectClassifier` ``. The declarations
  themselves are present: v4.29 has the same `Classifier` structure,
  `Classifier.isTerminalΩ₀`, and a `Classifier.mkOfTerminalΩ₀` of
  identical signature, in `Mathlib.CategoryTheory.Topos.Classifier`
  under the namespace `CategoryTheory` rather than
  `CategoryTheory.Subobject`, and the class under the name
  `HasClassifier`, which upstream retains as a deprecated alias
  (since 2026-03-06).
- Adaptation: import `Mathlib.CategoryTheory.Topos.Classifier` and drop
  the `Subobject.` qualifier. In `ElementaryTopos.lean` the enclosing
  `namespace CategoryTheory` leaves `Classifier C` and
  `Classifier.isTerminalΩ₀` unambiguous; in
  `FinSetSkel/Classifier/Instance.lean` the surrounding
  `namespace FinSetSkel` has a `Classifier` namespace of its own, so
  the mathlib structure is named in full as
  `CategoryTheory.Classifier`, as it is in
  `Prototypes/Typechecker/Instances.lean`, whose `DecisionProblem`
  namespace has a `classifier` definition of its own; there the class
  is renamed to `HasClassifier`. `Prototypes/FreeTopos/Topos.lean`,
  whose `ToposModel` namespace likewise has a `classifier` definition,
  names the structure in full in the same way.

### 10. `simp` leaves a `cast`'s proof argument unfolded

- Upstream cause: `Prototypes/PresheafIRProto/Codes.lean`'s
  `isFunctorial_pullback` proves its `reindex_comp` field by
  `simp only [pullback] at d ⊢` followed by
  `rw [reindex_cast_shape (hh := ...), ← reindex_comp_apply P hP]`. The
  goal carries a `cast` transporting `d` along the shape equality
  `hh`, and `reindex_cast_shape` states that transport with the motive
  `fun u ↦ (P.fam (F.q u.val)).Dir i`.
- v4.29 symptom: `Did not find an occurrence of the pattern`
  `P.reindex ?k (cast ⋯ ?d)`, on a target that visibly contains such a
  subterm. The `simp only [pullback]` rewrites the goal but not the
  proof argument of `cast`, which simp treats as irrelevant, so the
  goal's motive stays
  `fun u ↦ ((P.pullback F.toPresheafPFunctorData).fam ↑u).Dir i`. That
  is the lemma's motive after delta-reducing `BaseArity.pullback`,
  below the transparency at which `rw` matches.
- Adaptation: precede the `rw` with a `change` restating the goal's
  `cast` at the lemma's motive, leaving the rest of the goal to
  unification:

  ```lean
  change _ = P.reindex _ (P.reindex _
    (cast (congrArg (fun u : F.Shape j'' ↦ (P.fam (F.q u.val)).Dir i)
      (congrFun (F.isFunctorial.shapeRestr_comp g h) s)) d))
  ```

  `change` rather than `show`: the `show` tactic is restricted by a
  linter to indicating intermediate goal states, and this restatement
  is a transparency adjustment.

### 11. Conditional-rewrite lemmas renamed in v4.34

- Upstream cause: Lean core `Init/Core.lean` renames `if_pos` to
  `ite_eq_left`, `if_neg` to `ite_eq_right`, `dif_pos` to
  `dite_eq_left`, and `dif_neg` to `dite_eq_right` as of
  `v4.34.0-rc1`, deprecating the four old names (`since := "2026-07-21"`);
  `Init/Data/Option/Lemmas.lean` renames `Option.map_if` to
  `Option.map_ite` and `Option.map_dif` to `Option.map_dite` under the
  same deprecation date. The statements are unchanged; only the names
  move, to read off which branch the conditional collapses to, as the
  pre-existing `ite_eq_left_iff` / `dite_eq_right_iff` family already
  did. Upstream `geb-mathlib` sets `weak.warningAsError = true`, so it
  cannot keep the deprecated names.
- v4.29 symptom: ``Unknown identifier `ite_eq_right` `` (and the three
  others), or ``Unknown constant `Option.map_ite` `` in a `simp` lemma
  list, followed by `unsolved goals` wherever the failed `rw` left
  the goal standing. The affected modules are `Prototypes/CanonicalSExpr.lean`,
  `Prototypes/ConcreteSyntax.lean`, `Prototypes/LargeIR/General.lean`,
  `Prototypes/ReadableSExpr.lean`, `CategoryTheory/FinCat/Basic.lean`,
  `CategoryTheory/FinCat/Hom.lean`,
  `Computability/BellantoniCook/Tree.lean`,
  `Computability/Cobham/RankedTree.lean`,
  `Computability/Cobham/Tree.lean`, `Data/Tree/Ranked/Code.lean`,
  `Data/Tree/Ranked/Preorder.lean`, `Data/W/Basic.lean`,
  `Prototypes/Computability/BitTree/Encoding.lean`,
  `Prototypes/Computability/Mazzanti/Derived.lean`,
  `Prototypes/Computability/Mazzanti/Diagonal.lean`,
  `Prototypes/Computability/SizeBounded/Logspace/Rep.lean`, and, under
  `Prototypes/Computability/CobhamFoldProto/`, `Degenerate.lean`,
  `Destruct.lean`, `Fold.lean`, `Layout.lean`, `SelfDelim.lean`,
  `SmashFree.lean`, and `Variable.lean`; and `Prototypes/BitStream.lean`
  and, under `Prototypes/Computability/SizeBounded/Logspace/WTree/`,
  `BitFold.lean`, `Children.lean`, `Events.lean`, `ExprBase.lean`,
  `NodeExpr.lean`, `Nodes.lean`, `NumArith.lean`, `NumScan.lean`,
  `NumScanExpr.lean`, `Numeral.lean`, `RecognizeExpr.lean`, `Sig.lean`,
  `SigEdge.lean`, `SigLabel.lean`, and `Spell.lean`; and, under
  `Prototypes/Computability/`, `BitTree/Elias/Scanner.lean`,
  `BitTree/Elias/ScannerCorrect.lean`, `BitTree/Elias/ScannerHeader.lean`,
  and `SizeBounded/Logspace/EliasTree/Scanner.lean`; and,
  under `Prototypes/FreeTopos/`, `Unfolding.lean`,
  `Internal/Inversion.lean`, and `Internal/Soundness.lean`, and, under
  `Prototypes/PartialHorn/`, `Completeness.lean` and
  `Definitional.lean`; and `Prototypes/ConcreteSyntax/Decimal.lean`,
  which upstream split from `Prototypes/ConcreteSyntax.lean`,
  `Prototypes/FreeTopos/Internal/ObjectSubst.lean`,
  `Prototypes/FreeTopos/Internal/Typing.lean` (`Option.map_ite`), and,
  under `Prototypes/LF/Topos/`, `Adequacy.lean`, `Complete.lean`,
  `Development.lean`, `ProofCheck.lean`, `ProofSound.lean`, and
  `Telescope.lean`; and, under `Prototypes/InteractionNet/`,
  `FiniteCells.lean`, `GraphRuntime.lean`, `NamedSplice.lean`,
  `WiringCancellation.lean`, `WiringRelocation.lean`,
  `WiringSplice.lean`, and `WiringSubdivision.lean`. Only a
  few of them appear in
  any one build log: lake does not attempt a module whose imports
  failed.
- Adaptation: substitute the v4.29 names throughout the vendored tree.
  The adaptation is mechanical, so re-applying it to a fresh upstream
  source is a re-run rather than a hunk-by-hunk re-anchoring:

  ```sh
  grep -rlZ -e '\bd\?ite_eq_\(left\|right\)\b' -e '\bOption\.map_d\?ite\b' \
      vendor/geb-mathlib | xargs -0 sed -i \
    -e 's/\bOption\.map_dite\b/Option.map_dif/g' \
    -e 's/\bOption\.map_ite\b/Option.map_if/g' \
    -e 's/\bdite_eq_left\b/dif_pos/g'  -e 's/\bdite_eq_right\b/dif_neg/g' \
    -e 's/\bite_eq_left\b/if_pos/g'    -e 's/\bite_eq_right\b/if_neg/g'
  ```

  The word boundaries keep the `…_iff` lemmas of the same stem
  untouched; substituting the `dite` forms first keeps the `ite` forms
  from matching inside them. The substitution is re-run on the adapted
  tree before the patch is regenerated, and its changes to modules on
  the exclusion list are discarded, since those files are deleted
  after the patch applies.

### 12. `Computability.Encoding` alphabet became a parameter

- Upstream cause: `Data/Tree/Ranked/Preorder.lean`'s
  `RankedAlphabet.encoding` builds a `Computability.Encoding R.Term Bool`.
  Mathlib has since moved the alphabet `Γ` out of `Encoding`'s fields and
  into a second type parameter.
- v4.29 symptom: `Function expected at Computability.Encoding R.Term`,
  the structure taking one parameter there, with a `declaration uses ⋯`
  on the downstream `spell_injective` as a cascade.
- Adaptation: drop the second argument and supply the alphabet as the
  structure instance's first field, `Γ := Bool`. The remaining three
  fields and `Encoding.encode_injective` are unchanged between the two
  versions.
- Prose adaptation: the declaration docstring reads "as a
  `Computability.Encoding`, whose three fields they are". Under v4.29 the
  structure has a fourth field, so reword to "as a
  `Computability.Encoding` over the alphabet `Bool`, whose remaining
  three fields they are".

### 13. `unusedArguments` reports a constant function

- Upstream cause:
  `Prototypes/Computability/CobhamFoldProto/Degenerate.lean` defines the
  terminal carrier's encoding, decoding, and algebra — `encUnit`,
  `decUnit`, and `algUnit` — as constant functions, each ignoring an
  argument its type obliges it to take. Constant functions of the same
  kind are `oneFam` and `counterFam` in
  `Prototypes/FinCardUniverse/Value.lean`, `jUnitBool` and `pUnit` in
  `Prototypes/ParanaturalRank.lean`, `univR` in
  `Prototypes/PresheafIRUniv/Basic.lean`, `treeStep` in
  `Prototypes/Computability/SizeBounded/BitTree.lean`, `Rep.unit`
  in `Prototypes/FreeTopos/Represent.lean`, and, under
  `Prototypes/Computability/SizeBounded/Logspace/`, the recursion steps
  `treeStep` in `EliasTree/Expr.lean`, `foldStep` in
  `WTree/BitFold.lean`, and `nsStep` in `WTree/NumScanExpr.lean`, each
  constant in the counter's bit.
- v4.29 symptom: under `lake lint -- Geb`, the `unusedArguments`
  env-linter reports `Geb.CobhamFold.encUnit argument 1`,
  `Geb.CobhamFold.decUnit argument 1`,
  `Geb.CobhamFold.algUnit argument 3`, and the corresponding report for
  each of the other ten. The declarations are unchanged from upstream;
  the report is v4.29's linter.
- Adaptation: insert `@[nolint unusedArguments]` between each
  declaration's docstring and its `def` keyword, as category 2 does for
  `checkUnivs`; `treeStep`, `foldStep`, and `nsStep` already carry
  `@[expose]`, which the suppression joins as
  `@[expose, nolint unusedArguments]`.
  `Prototypes/ParanaturalRank.lean` imports nothing, so
  the attribute is out of scope there: add
  `public import Batteries.Tactic.Lint` to its import block. The
  umbrella is needed rather than `Batteries.Tactic.Lint.Basic`, which
  declares the attribute: the attribute checks that the linter it names
  exists, and `unusedArguments` is declared in
  `Batteries.Tactic.Lint.Misc`.

### 14. Declaration reached upstream through a wider import closure

- Upstream cause:
  `CategoryTheory/DiscreteFibration/Basic.lean` uses
  `Sigma.mk.inj_iff` without importing `Mathlib.Data.Sigma.Basic`,
  reaching it through the transitive closure of its
  `Mathlib.CategoryTheory` imports. `Prototypes/SuccinctTree.lean`
  (`summarize`) likewise uses `le_min_iff` without importing
  `Mathlib.Order.MinMax`.
- v4.29 symptom: `` Unknown constant `Sigma.mk.inj_iff` ``, followed by
  `` Tactic `rcases` failed: `x✝ : ?m…` is not an inductive datatype ``
  wherever the failed term stands as an `obtain` scrutinee. The
  declaration itself is present in v4.29 under the same name, in
  `Mathlib/Data/Sigma/Basic.lean`; only the import closure differs.
  Likewise ``Unknown identifier `le_min_iff` `` for
  `Mathlib/Order/MinMax.lean`.
- Adaptation: add `public import Mathlib.Data.Sigma.Basic`, or
  `public import Mathlib.Order.MinMax`, to the module's import block,
  in alphabetical position.

### 15. `Arrow.mk_eq_mk_iff` states its endpoints through `𝟭 C`

- Upstream cause:
  `CategoryTheory/DiscreteFibration/Packaged.lean`'s
  `IsDiscreteFibration.toDiscreteFibration` obtains a hypothesis
  `hf : p.map q.hom = eqToHom hX ≫ g ≫ eqToHom hY.symm`, where
  `q := H.equiv.symm ⟨(Arrow.mk g, c), rfl⟩`,
  from `Arrow.mk_eq_mk_iff` and discharges the `map_hom` field with
  `simp only [Functor.map_comp, eqToHom_map, hf]` followed by `simp`.
- v4.29 symptom: `This simp argument is unused: hf`, then
  `unsolved goals`; `rw [hf]` reports that its pattern, which prints
  identically to a subterm of the goal, does not occur there. An
  `Arrow C` is a `Comma (𝟭 C) (𝟭 C)`, so `hf`'s endpoints are
  `p.obj ((𝟭 C).obj …)` — visible in the types of `hX` and `hY` — while
  the goal's are `p.obj …`; the two `p.map` applications differ in their
  implicit endpoint arguments.
- Adaptation: normalise the hypothesis and the goal first, prepending
  `simp only [Functor.id_obj] at hf ⊢` to the existing `simp only`.

### 16. `isDefEq` transparency changed in v4.34

- Upstream cause: Lean core narrowed the backward-compatibility option
  `backward.isDefEq.respectTransparency` to
  `backward.isDefEq.respectTransparency.types`, and the underlying
  `isDefEq` change that the option compensates for also makes several
  unifications in `CategoryTheory/Grothendieck/Functor/From.lean`
  succeed under `v4.34.0-rc2` that do not under v4.29. Upstream sets
  the option on `Grothendieck.functorFromData` (in its `.types`
  spelling) and on `Grothendieck.ofFunctorFrom` (in the unnarrowed
  spelling, which both versions accept).
- v4.29 symptom:
  `` Unknown option `backward.isDefEq.respectTransparency.types` `` on
  the `set_option` line, repeated once per syntax linter as
  `linter ... failed: Unknown option ...`; the declaration the option
  guards then elaborates with metavariables, and every later
  declaration mentioning it cascades into `(kernel) application type
  mismatch`, `(kernel) declaration has metavariables`, and
  `` Unknown constant `_inhabitedExprDummy` ``.
- Adaptation, option name: substitute the v4.29 spelling throughout the
  vendored tree. The adaptation is mechanical, so re-applying it to a
  fresh upstream source is a re-run rather than a hunk-by-hunk
  re-anchoring:

  ```sh
  grep -rlZ 'backward\.isDefEq\.respectTransparency\.types' vendor/geb-mathlib \
    | xargs -0 sed -i \
        's/backward\.isDefEq\.respectTransparency\.types/backward.isDefEq.respectTransparency/g'
  ```

- Adaptation, further declarations needing the option: under v4.29 the
  stricter `isDefEq` also blocks rewrites for which upstream needs no
  option. In `Grothendieck.natTransFrom`'s `naturality` field the
  `(nat.fibNat Y.base).naturality f.fiber` argument of the `simp only`
  fails to fire (reported as `This simp argument is unused`), leaving
  the following `rw [..., h, ...]` without its pattern; in
  `Grothendieck.NatTransFromData.comp`'s `coherence` field the opening
  `rw [← Category.assoc, ...]` reports that `?f ≫ ?g ≫ ?h` does not
  occur in a target that visibly contains it. Prepend
  `set_option backward.isDefEq.respectTransparency false in` to each of
  the two declarations, leaving the proofs as upstream writes them.
  Setting the option for the whole module instead is not equivalent: it
  makes the `simp only` in `Grothendieck.functorFromDataToFunctorCat`'s
  `map_comp` field close its goal, so the `rfl` after it reports
  `No goals to be solved`. `Prototypes/FreeTopos/Elementary.lean` has
  three such declarations: `toposData`, whose `chiInv` field's
  `rw [Fork.condition]` does not match the composite with the
  characteristic map; `isPullback_of_iso`, whose
  `rw [← hk, Category.assoc, Fork.condition]` reassociates the wrong
  side and whose `reassoc_of% hkk` reports that `k' ≫ k ≫ ?h` does not
  occur; and `laws`, whose `ev_curry` and `curry_eta` fields' closing
  `← Category.assoc` and `MonoidalClosed.curry_uncurry` report patterns
  that visibly occur. Prepend the same `set_option` to each of the
  three; each is necessary, the module failing without any one of
  them.
- Adaptation, closing `rfl`: two proofs in the module end one
  definitional step short under v4.29, as in category 7.
  `Functor.leftOpEquiv`'s `functor_unitIso_comp` field is left with
  `((𝟙 x).unop.app _).unop = 𝟙 _` after its `simp`, and
  `CoGrothendieck.FunctorFromData.mk`'s `hom_id` field with
  `eqToHom ⋯ = eqToHom ⋯` after its `erw [eqToHom_app]`. Append `rfl`
  to each, which runs at default transparency.

### 17. Mathlib modules moved to new paths

- Upstream cause: mathlib pull request 39703 (2026-08-26) creates a
  `Basic` top-level folder and moves `Mathlib/Logic/IsEmpty/Defs.lean`
  to `Mathlib/Basic/IsEmpty/Defs.lean`, and likewise
  `Mathlib/Logic/Nontrivial/Defs.lean` to
  `Mathlib/Basic/Nontrivial/Defs.lean`. The declarations are unchanged;
  only the module paths move. The same pull request moves
  `Mathlib/Logic/ExistsUnique.lean` to `Mathlib/Basic/ExistsUnique.lean`,
  and mathlib pull request 43176 (2026-08-31) moves
  `Mathlib/Data/Rel.lean` to `Mathlib/Basic/Rel.lean`. Mathlib pull
  request 43253 (2026-09-30) moves `Mathlib/Data/Setoid/Basic.lean` to
  `Mathlib/Order/Setoid/Basic.lean`, leaving a deprecated module at the
  old path.
  `Prototypes/Computability/BitTree/Scanner.lean` imports the new
  `IsEmpty` path, `Prototypes/Typechecker.lean` the new `Nontrivial`
  path, `Prototypes/FreeTopos/UniqueChoice.lean` the new `ExistsUnique`
  path, `Prototypes/FreeTopos/Relations.lean` the new `Rel` path, and
  `Prototypes/Typechecker.lean` the new `Setoid` path.
- v4.29 symptom: `unknown module prefix 'Mathlib.Basic'`: the pinned
  mathlib has no `Mathlib/Basic/` directory, and the modules are
  `Mathlib.Logic.IsEmpty.Defs` (split from `Mathlib.Logic.IsEmpty`
  in mathlib pull request 35137), `Mathlib.Logic.Nontrivial.Defs`,
  `Mathlib.Logic.ExistsUnique`, and `Mathlib.Data.Rel` there. Likewise
  the pinned mathlib has no `Mathlib/Order/Setoid/` directory, the
  module being `Mathlib.Data.Setoid.Basic` there.
- Adaptation: rewrite the imports to `Mathlib.Logic.IsEmpty.Defs`,
  `Mathlib.Logic.Nontrivial.Defs`, `Mathlib.Logic.ExistsUnique`,
  `Mathlib.Data.Rel`, and `Mathlib.Data.Setoid.Basic`.

### 18. `List.sum_le_card_nsmul` renamed to `List.sum_le_length_nsmul`

- Upstream cause: mathlib pull request 43155 (2026-08-27) renames the
  `card` in lemma names about `List.length` to `length`;
  `List.prod_le_pow_card` and its additive companion
  `List.sum_le_card_nsmul` become `List.prod_le_pow_length` and
  `List.sum_le_length_nsmul`. The statements are unchanged.
  `Prototypes/Computability/SizeBounded/Iteration.lean`
  (`srnStorage_le`) uses the additive lemma.
- v4.29 symptom: ``Unknown constant `List.sum_le_length_nsmul` ``,
  followed by `unsolved goals`.
- Adaptation: substitute `List.sum_le_card_nsmul`.

### 19. `ULift.ext` takes its two points implicitly

- Upstream cause: Lean core pull request 15062 (2026-09-08, in
  `v4.35.0-rc1`) adds `ext` theorems for `ULift`, `PULift`, `PLift`,
  and `MProd`, with the two points implicit, superseding mathlib's
  `ULift.ext (x y : ULift α) (h : x.down = y.down)` of
  `Mathlib/Data/ULift.lean`. Upstream's `subsingleton_arityB` in
  `Prototypes/PresheafIRProto/Basic.lean` passes the proof as the
  first explicit argument.
- v4.29 symptom: `Application type mismatch` at the proof argument,
  expected to have type `ULift ?m`, followed by an `omega` failure
  on the goal that the mismatch leaves with metavariables.
- Adaptation: pass the two points as placeholders, `ULift.ext _ _`.

### 20. `Functor.Elements` refactored into structures

- Upstream cause: mathlib pull request 43228 (2026-09-03) makes
  `Functor.Elements` a structure with fields `obj` and `val` (from the
  sigma type `Σ c, F.obj c`), makes its morphisms a structure with
  fields `hom` and `map_val` (from a subtype of the base morphisms),
  and moves the constructor and extensionality lemma to
  `Functor.Elements.homMk` (with implicit endpoints) and
  `Functor.Elements.hom_ext` (from `CategoryOfElements.homMk` with
  explicit endpoints and `Subtype.ext`).
  `CategoryTheory/DiscreteFibration/Elements.lean` reads and builds
  elements and their morphisms through these names.
- v4.29 symptom: ``Invalid field `obj` `` / `` `val` `` /
  `` `hom` `` / `` `map_val` `` on `Sigma` and `Subtype` values,
  ``Unknown constant `CategoryTheory.Functor.Elements.homMk` `` and
  `` `hom_ext` ``, followed by cascading `Not a definitional equality`
  and `Type mismatch` errors in every `rfl` proof about them.
- Adaptation: read the sigma and subtype projections (`.1`, `.2`),
  build an element as the anonymous constructor `⟨op b, x⟩`, and use
  `CategoryOfElements.homMk (Opposite.unop y) (Opposite.unop x)` and
  `Subtype.ext`; the seven sites are the module's `base`, `elt`, `mk`,
  `homBase`, `map_homBase_elt`, `homMk`, and `hom_ext`.

### 21. `PFunctor.Obj.mk` named constructor

- Upstream cause: mathlib pull request 43056 (2026-09-03) adds
  `PFunctor.Obj.mk`, a `match_pattern` definition wrapping the
  anonymous constructor, with `PFunctor.Obj.rec` as the `cases`
  eliminator, so that terms of `P α` no longer rely on the
  definitional unfolding of `PFunctor.Obj` to a sigma type.
  `Prototypes/BitStream.lean` (`layerEquiv`) and
  `Prototypes/MType/Approx.lean` (`zeroEquiv`) pass `Obj.mk`, with `P`
  explicit, to `congrArg`; `Mathlib/Data/PFunctor/Univariate/Obj.lean`
  (`mk_sndOfEq`) states an equation whose left-hand side is
  `Obj.mk a (x.sndOfEq h)`.
- v4.29 symptom: ``Unknown constant `PFunctor.Obj.mk` ``, followed by
  `Missing cases` on the `nomatch` whose scrutinee's type the failed
  application leaves undetermined. The anonymous-constructor and
  `.mk` pattern forms in the same modules elaborate in v4.29 by
  unfolding `PFunctor.Obj` to `Sigma`; only the explicit name fails.
- Adaptation: substitute `Sigma.mk` applied to the shape, the
  expected type of the `congrArg` supplying the index family; in
  `mk_sndOfEq`, `Sigma.mk a (x.sndOfEq h)`, whose sigma type unifies
  with the right-hand side's `P α` by the same unfolding.

### 22. `Relation.EqvGen.mono` stated as an inclusion of relations

- Upstream cause: mathlib pull request 30526 (2026-07-01) restates
  `Relation.EqvGen.mono` from
  `(hrp : ∀ a b, r a b → p a b) (h : EqvGen r a b) : EqvGen p a b`
  to `(hrp : r ≤ p) : EqvGen r ≤ EqvGen p`, so that the endpoints
  become explicit arguments of the inclusion.
  `Prototypes/QuotientPRA/Congruence.lean` (`unit_eq_iff`) applies it
  twice as `Relation.EqvGen.mono ?_ _ _ h`.
- v4.29 symptom: `Function expected at ⋯ but this term has type
  Relation.EqvGen ...`, followed by `No goals to be solved`.
- Adaptation: `Relation.EqvGen.mono ?_ h`, the v4.29 form taking the
  endpoints implicitly. The `rintro` that discharges the hypothesis
  `?_` introduces the same two points and witness under either
  statement.

### 23. `Decidable` restated as a structure in v4.35

- Upstream cause: Lean pull request 8309 (2026-08-20) restates, in
  Lean core `Init/Prelude.lean`, `Decidable`
  from a `class inductive` with constructors `isFalse` and `isTrue` to
  a `class` structure whose `decide` field is the Boolean, as of
  `v4.35.0-rc1`, and defines `Nat.decEq` with `decide := beq n m`.
  Since `==` on `ℕ` is `instBEqOfDecidableEq` in both versions,
  `(m == n) = true` unfolds by projection to `Nat.beq m n = true` under
  `v4.35`. `idxOf?_of_pairwise` in
  `Prototypes/FreeTopos/Internal/Params.lean` passes a hypothesis
  `h : (w == ws[j]) = true` to `Nat.eq_of_beq_eq_true`, whose
  statement, `Nat.beq n m = true → n = m`, is the same in both
  versions.
- v4.29 symptom: `Application type mismatch: The argument h has type
  (w == ws[j]) = true but is expected to have type
  w.beq ws[j] = true`. Under v4.29 `Nat.decEq` is a `match` on
  `Nat.beq n m` returning `isTrue` or `isFalse`, so no such unfolding
  exists. Setting `backward.isDefEq.respectTransparency false`
  (category 16) does not change this.
- Adaptation: `beq_iff_eq.mp h`, which holds for any `LawfulBEq`
  instance and is stated for `==` directly.
- Upstream cause, `instDecidableEqOfLawfulBEq`: the same pull request
  redefines this non-instance of `Init/Core.lean` as
  `Decidable.intro (x == y) ...` and marks it `@[instance_reducible]`.
  `Prototypes/InteractionNet/NamedWiring.lean` enables it with
  `attribute [local instance 5] instDecidableEqOfLawfulBEq`, as its
  docstring directs, and `two_endpoints` closes
  `(List.filter ((fun x ↦ x == name p) ∘ name) all).length = ends.length`,
  where `ends` filters by `decide (name q = name p)`, with `rfl`.
- v4.29 symptom, `instDecidableEqOfLawfulBEq`:
  ``instance `instDecidableEqOfLawfulBEq` must be marked with
  `@[reducible]` or `@[implicit_reducible]` `` at the `attribute` line,
  and ``Tactic `rfl` failed`` at the `rfl`. Under v4.29 the definition
  is a `match` on `x == y` and carries no reducibility attribute, so
  `decide (x = y)` does not unfold to `x == y`.
- Adaptation, `instDecidableEqOfLawfulBEq`: precede the `attribute`
  line with `attribute [local implicit_reducible]
  instDecidableEqOfLawfulBEq`, giving the definition upstream's
  reducibility within the module, and insert
  `simp only [Function.comp_def, Bool.beq_eq_decide_eq]` before the
  `rfl`. `Bool.beq_eq_decide_eq` states `(a == b) = decide (a = b)` for
  any `LawfulBEq` instance.

### 24. `convert` closes function-equation goals that upstream leaves open

- Upstream cause: `CtxRen.lift` in
  `Prototypes/LF/Metatheory/Weakening.lean` and `CtxRenOn.lift` in
  `Prototypes/LF/Metatheory/Strengthen.lean` follow
  `convert this using 2` with two bullets, each proving an equation of
  renaming functions by `funext` and arithmetic; under upstream's
  toolchain `convert` leaves both as goals.
- v4.29 symptom: `No goals to be solved` at the first bullet: under
  v4.29 `convert this using 2` closes both equations itself.
- Adaptation: delete the two bullets, keeping `convert this using 2`
  as the last tactic.

### 25. Equation lemmas of `decPfStep` time out in v4.29

- Upstream cause: `Prototypes/LF/Topos/Proofs.lean` defines
  `decPfStep` by a `match` on a label and a list of children, with
  cases at twenty numeric constants and catch-all cases after them.
  `Prototypes/LF/Topos/ProofSound.lean` unfolds it with
  `simp only [..., decPfStep, ...]` in `sound_funExt`,
  `sound_propExt`, `sound_leib`, `sound_cong`, `sound_natInd`,
  `sound_listInd`, `sound_roseInd`, `sound_lroseInd`, and `sound_hyp`,
  which makes `simp` generate the per-case equation lemmas
  `decPfStep.eq_1`, ... under upstream's toolchain.
- v4.29 symptom: `(deterministic) timeout at whnf, maximum number of
  heartbeats (200000) has been reached`, three times at the
  `decPfStep` argument of each of the nine `simp only` calls. The
  generation runs under the default heartbeat limit whatever
  `maxHeartbeats` is set to around the theorem or around the
  definition. `decPfStep.eq_def` is generated without a timeout.
- Adaptation: name `decPfStep.eq_def` in place of `decPfStep` in each
  of the nine `simp only` calls; `simp` reduces the unfolded `match`
  at the concrete label, as `ProofSound.lean` already does for the
  constants 55 and 56 by `rfl`.

### 26. A list element surfaces as `List.get` after a `Prod` match

- Upstream cause: `check_cong_same` in
  `Prototypes/LF/Topos/ProofCheck.lean` proves a `List.all` of
  `fun (d, i) ↦ ...` over a `zipIdx` by introducing an element
  `l.zipIdx[k]` and rewriting with `List.getElem_zipIdx` and
  `List.getElem_map`.
- v4.29 symptom: `Type mismatch` at the closing `exact`, the goal
  stating the element as `l.zipIdx.get ⟨k, _⟩`, with `This simp
  argument is unused` reported for `List.getElem_zipIdx`,
  `List.getElem_map`, and `zero_add`. The
  `List` instance of `GetElem` is `as.get ⟨i, h⟩` in both versions.
- Adaptation: add `List.get_eq_getElem` to the `simp only` call,
  restoring the `getElem` form the lemmas match.

### 27. `List.nodup_iff_count_of_mem` added to Lean core

- Upstream cause: Lean pull request 12166 (2026-07-22) adds
  `List.nodup_iff_count_of_mem : l.Nodup ↔ ∀ a ∈ l, count a l = 1` to
  `Init/Data/List/Pairwise.lean`. Mathlib's
  `List.nodup_iff_count_eq_one` of `Mathlib/Data/List/Nodup.lean`,
  present at both pins, has the same statement. `nodup_matrix` in
  `Prototypes/InteractionNet/FiniteSum.lean` uses the core lemma, and
  the module's v4.29 import closure does not contain
  `Mathlib.Data.List.Nodup`.
- v4.29 symptom: ``Unknown constant `List.nodup_iff_count_of_mem.mpr` ``,
  followed by `No goals to be solved`.
- Adaptation: substitute `List.nodup_iff_count_eq_one`, and add
  `import Mathlib.Data.List.Nodup` after
  `import Mathlib.Data.Fin.SuccPred`, as in category 14. The import is
  not `public`, since only a proof uses the lemma.

### 28. `unusedArguments` exempts arguments named with a leading underscore

- Upstream cause: batteries pull request 1834 (2026-06-17) makes the
  `unusedArguments` env-linter skip arguments whose names begin with
  `_`. `Wiring.gluedFinite` in
  `Prototypes/InteractionNet/FiniteWiring.lean` and `Wiring.glued` in
  `Prototypes/InteractionNet/WiringGlue.lean` take a hypothesis
  `_unique : order.Nodup` that neither body uses.
- v4.29 symptom: under `lake lint -- Geb`, the `unusedArguments`
  env-linter reports
  `@Geb.InteractionNet.Wiring.gluedFinite argument 7 _unique` and
  `@Geb.InteractionNet.Wiring.glued argument 6 _unique`.
- Adaptation: insert `@[nolint unusedArguments]` between each
  declaration's docstring and its `def` keyword, as in category 13.

### 29. `Wiring.force_force` exceeds the default heartbeat limit in v4.29

- Upstream cause: `force_force` in
  `Prototypes/InteractionNet/WiringSplice.lean`, whose proof ends with
  `split_ifs <;> simp_all`, elaborates under upstream's toolchain at a
  `maxHeartbeats` of 200000, the default, and not at 150000.
- v4.29 symptom: ``(deterministic) timeout at `whnf`, maximum number of
  heartbeats (200000) has been reached`` at the declaration. Under v4.29
  the declaration elaborates at 400000 and not at 200000.
- Adaptation: prepend `set_option maxHeartbeats 400000 in` to the
  declaration's docstring, followed by the explanatory comment that
  mathlib's `linter.style.maxHeartbeats` requires.

### 30. `haveI`/`letI` linter module added in v4.36

- Upstream cause: mathlib pull request 41657 (2026-07-29) adds
  `Mathlib/Tactic/Linter/HaveILetI.lean`, which registers the
  `linter.style.haveILetI` option and re-elaborates the `haveI` and
  `letI` tactics at high priority so as to flag their use on a
  proposition-valued goal. `Prototypes/Typechecker/Instances.lean`
  uses the `letI` tactic and imports the module, as mathlib's import
  minimiser (`lake shake`) requires of a file whose tactics elaborate
  through it.
- v4.29 symptom: `unknown module prefix` for
  `Mathlib.Tactic.Linter.HaveILetI`: the pinned mathlib has no such
  module, and the `haveI` and `letI` tactics are those of Lean core.
- Adaptation: delete the import. The module supplies no declaration the
  file names, and the core tactics elaborate the same terms.

### 31. Universe level of `ULift.down` left unassigned in v4.29

- Upstream cause: `Prototypes/FreeTopos/ArrowValue.lean`'s
  `exists_arrVal_of_dom_cod` recovers a type from the value of an object
  term, a `ULift` of it, as `congrArg ULift.down (by simpa using e)`.
  `simpa` closes the equation of the two lifts through the equation of
  the types, so nothing fixes the universe to which the `ULift` lifts.
- v4.29 symptom: `declaration ... contains universe level metavariables
  at the expression ... in the declaration body`.
- Adaptation: give the level explicitly, `ULift.down.{0}`: the model of
  `Prototypes/FreeTopos/Converse.lean` lifts the objects of a
  `ChosenTopos.{u, v}` as `ULift.{v} T.Obj`, and `relTopos` is a
  `ChosenTopos.{1, 0}`.

### 32. `List.filterMap_congr` takes a list equation in v4.37

- Upstream cause: mathlib pull request 44093 (2026-11-19) restates
  `List.filterMap_congr` with two lists `l l'` and a leading hypothesis
  `hl : l = l'`. `Prototypes/FreeTopos/Internal/Params.lean` applies it
  as `List.filterMap_congr rfl fun v hv ↦ ...` in `foldEnvIn_retype`
  and `foldParams_rename_of_lt`.
- v4.29 symptom: `Application type mismatch` at the `rfl` argument,
  which has type `?a = ?a` where the pinned statement's only explicit
  argument, `h : ∀ x ∈ l, f x = g x`, is expected.
- Adaptation: delete the `rfl` argument at both sites.

### 33. Equation lemmas keep root `let` bindings in v4.37

- Upstream cause: Lean pull request 16208 (v4.37.0-rc1) keeps the
  `have` and `let` bindings at the root of an equation lemma's
  right-hand side when the definition splits no `match`. `inst` in
  `Prototypes/PartialHorn/Basic.lean` binds four `let`s at the root, so
  `rw [..., inst]` in `ax` in `Prototypes/PartialHorn/Completeness.lean`
  leaves them in the goal, and upstream follows the rewrite with
  `dsimp only` to zeta-reduce them.
- v4.29 symptom: `` `dsimp` made no progress ``: the pinned toolchain
  states `inst.eq_1` with every `let` already substituted, so the
  rewrite leaves nothing for `dsimp only` to reduce.
- Adaptation: delete the `dsimp only`.

### 34. `linter.longDeclaration` option absent in v4.29

- Upstream cause: mathlib pull request 45388 (2026-11-27) adds
  `Mathlib/Tactic/Linter/LongDeclaration.lean`, which registers the
  `linter.longDeclaration` option and the linter it enables, a warning
  on a command of more than 200 lines of code. Upstream writes
  `set_option linter.longDeclaration false in` before such commands in
  `Mathlib/Data/PFunctor/IndRec/Category.lean` and, under
  `Prototypes/`, `FreeTopos/Internal/Development.lean`,
  `FreeTopos/Internal/Proofs.lean`, `Kernel/Eval.lean`,
  `LF/Metatheory/Substitution.lean`, `LF/Topos/Adequacy.lean`,
  `LF/Topos/Complete.lean`, `LF/Topos/Compose.lean`,
  `LF/Topos/Telescope.lean`, and `PresheafIRUniv/Basic.lean`.
- v4.29 symptom: ``Unknown option `linter.longDeclaration` `` at each
  such `set_option`, repeated by every linter that runs on the command.
- Adaptation: delete each `set_option linter.longDeclaration false in`
  line. The pinned mathlib has no such linter, so nothing remains to
  suppress.

### 35. `{name}` role naming a declaration of an excluded module

- Upstream cause: the module docstrings of the index modules
  `Prototypes/InteractionNet.lean`, `Prototypes/FreeTopos/Tactics.lean`,
  and `Prototypes/Computability/SizeBounded/Machine.lean`, written as
  Verso markup under `set_option doc.verso true`, name in `{name}`
  roles the six `Geb.InteractionNet.Kernel` theorems
  `graph_normalizes_of_infer`, `graph_terminates_of_infer`,
  `graph_result_eq_of_infer`, `graphRun_of_infer`,
  `graphRun_result_eq_of_infer`, and `graphRun_of_load`,
  `Geb.FreeTopos.Internal.byNorm`, and `Turing.MultiTapeTM`
  respectively. Each is declared in a module that
  [Module exclusion](#module-exclusion) removes, while the index
  module survives with its import of that module deleted.
- v4.29 symptom: `Unknown constant` at each such span: the role
  resolves the constant it names, and the constant is absent.
- Adaptation: rewrite each such span to a `{lit}` span, which renders
  the same text without resolving it, as the refresh script's pass of
  category 1 does for `GebMeta` declarations. That pass identifies its
  spans by the `GebMeta.` prefix; a declaration of an excluded module
  carries no such prefix, so the rewrite is a patch hunk.

### 36. `Nat.repeat` renamed to `Nat.iterate` in v4.38

- Lean pull request 16694 renames `Nat.repeat` to `Nat.iterate`. In
  v4.38, `Nat.iterate f (n + 1) x` reduces to `f (Nat.iterate f n x)`.
  In v4.29, mathlib's `Mathlib/Logic/Function/Iterate.lean` defines
  the same name with the successor case `Nat.iterate f n (f x)`.
- The proofs in `Prototypes/Kernel/Eval.lean` rely on the outermost
  application of `f` in the successor cases of `level` and `iterVal`.
  In v4.29, `apply_succ` and `eval_succ` fail at `rfl`, and the
  induction steps for refinement and `iterVal_rel` fail to typecheck.
- Use v4.29 core's `Nat.repeat` in that file and in `Const.iter` in
  `Prototypes/Kernel/Basic.lean`, so that the denotation used by
  `rel_iter` agrees definitionally with the result of `iterVal_rel`.
  The uses in `LF/Rewrite.lean` and `RoseTree/Unify.lean` need no
  particular unfolding rule.

## Updating the patch for a new upstream

The vendored tree is a pure function of three committed inputs: the
upstream `geb-mathlib` commit, this patch, and the exclusion list in
`scripts/refresh-geb-mathlib.sh` (see [Module exclusion](#module-exclusion)).
`scripts/refresh-geb-mathlib.sh` recomputes it by re-cloning upstream
and re-applying the patch with `git apply`. A patch hunk's context
lines are tied to the upstream revision it was generated against; when
upstream moves, the context drifts and `git apply` rejects the patch
even though the adaptation itself is still valid. (The rejection that
prompted this procedure was a docstring reword upstream that displaced
the category-2 hunk's context.)

To update the patch to a new upstream revision, ahead of the automated
refresh:

1. Clone upstream at the target revision and overlay it on a scratch
   copy of `vendor/geb-mathlib`, exactly as the refresh script does
   (wipe `Geb.lean` and `Geb/`, copy the fresh source in).
2. Re-apply each adaptation category above to the fresh source.
   `patch -F<n>` (or `git apply --3way`) re-anchors a hunk whose
   context drifted but whose removed lines are unchanged. A category
   whose removed lines themselves changed, or a newly-ingested module
   carrying the same v4.29 incompatibility, needs the category extended
   by hand. An upstream module rename leaves the hunks themselves
   valid: rewrite the old path to the new one throughout the patch
   before re-applying, and rename the module in the exclusion list and
   in the category descriptions above.
3. Build and check the result with the same commands CI runs:
   `bash scripts/tests/test-lint-driver.sh`, `lake build Geb`,
   `lake test`, `lake lint -- Geb`, and
   `lake build GebLeanAxiomChecks`. The `Geb` library's
   `globs = ["Geb.*"]` compiles every vendored module whether or not it
   is imported, so a newly-ingested module that might need to be excluded
   surfaces here rather than silently.
4. Regenerate the patch as the diff between the pristine fresh source
   and the adapted tree (for example
   `git diff --no-index <pristine> <adapted>`), preserving the
   `a/vendor/geb-mathlib/...` path prefixes the refresh script expects.

### The no-op condition

A patch update is correct exactly when re-running the refresh against
the same upstream revision is a no-op: the regenerated vendored source
is byte-identical to what the update produced. After the patch and the
regenerated vendored tree are committed together,
`scripts/refresh-geb-mathlib.sh <rev>` followed by
`git diff -- vendor/geb-mathlib` must leave the tree unchanged.
`PROVENANCE.md` participates in the check: it records the upstream
commit SHA and a content checksum of the patch, both of which are
stable under a same-inputs re-run. When a refresh changes nothing but
`PROVENANCE.md` (for example, a new upstream revision touching none of
the mirrored files), the script restores `PROVENANCE.md` so the
refresh workflow opens no pull request.

## Module exclusion

When a vendored module depends on a mathlib definition or theorem that
does not exist in `v4.29.0-rc6` (a genuinely new result, not a rename),
no patch hunk can supply it and `sorry`/`admit` are banned. Such a module
is dropped from the vendored copy via the refresh script's exclusion list
until either `geb-lean` is forward-migrated to `v4.33.0-rc1` or the
consuming exploration is deferred. The same applies to a dependency on
`Cslib`, pinned alongside mathlib at `v4.29.0-rc6`.

A reference to an unknown module does not necessarily require a module to be
excluded: a  declaration that moved between modules or namespaces is a rename,
and category 9 is the worked case. Before excluding a module, locate each
name it needs in the v4.29 tree and compare signatures.

### Mechanism

`EXCLUDED_MODULES` in `scripts/refresh-geb-mathlib.sh` names modules in
Lean dotted form. For each entry the script removes the module's own
file and its submodule directory, then deletes every import of the
entry or of one of its submodules from the surviving files, in any of
the module system's four forms (`import`, `public import`,
`meta import`, `public meta import`) and with or without a trailing
comment, so that no bad import remains. An import left in place names
a file that no longer exists, which `lake` reports while computing the
build's jobs, without naming the importing module. The removal runs
after `git apply`, so each patch hunk still anchors against the
pristine upstream text it was generated from. `PROVENANCE.md` records
the list, the vendored tree being a function of it as well as of the
upstream commit and the patch.

An entry names the narrowest module carrying the unavailable
dependency rather than an ancestor namespace: a sibling added upstream
under an excluded ancestor would be dropped without a signal, whereas
under a retained ancestor it is ingested and any incompatibility of its
own surfaces in the refresh workflow's build.

A module importing an excluded module is excluded in turn: the import
deletion would otherwise leave it referring to declarations it no
longer imports. The exception is a directory's index module, which
carries nothing but imports and survives the deletion of one of them;
`Geb.Prototypes.Computability` is one, retaining its remaining imports
after its `TreeScanner` import is deleted.

A module imported only by excluded modules is excluded as well: the
`Geb` umbrella would no longer import it, directly or through a chain,
so `lake lint -- Geb`, which lints the umbrella's import closure, would
not reach it; `scripts/tests/test-lint-driver.sh` reports such a
module. The list is the least set of modules closed under these two
rules and containing each module that imports an unavailable
dependency, so an entry that a later upstream revision no longer forces
is removed rather than retained.

### Current exclusions

`EXCLUDED_MODULES` is the closure of the modules below under the
importer and orphan rules of [Mechanism](#mechanism), each entry naming
the narrowest module or subtree the rules exclude; `PROVENANCE.md`
lists every entry. Module names are relative to
`Geb.Prototypes.Computability` unless they begin with `Geb`.

The exclusions originate in five cslib modules absent at the pinned
revision `9a159ac` (`v4.29.0-rc6`), in one mathlib module absent at
the pinned revision `5c8398d` (2026-03-10), and in one Lean core module
absent from the pinned toolchain `v4.29.0-rc6`. Lifting any of them
requires advancing the toolchain pin, which governs the cslib and
mathlib pins.

- `Cslib.Computability.Machines.Turing.MultiTape.Deterministic` and
  `Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas`, which
  introduce the `Turing.MultiTapeTM` namespace. The pinned revision's
  only Turing-machine material is
  `Cslib.Computability.Machines.SingleTapeTuring.Basic`.
  `git log --follow --name-status` over cslib records both as additions —
  `MultiTape/Deterministic.lean` in cslib PR #384 and
  `MultiTape/TapeLemmas.lean` in cslib PR #768 — not as renames of
  anything present at the pin, and the pinned tree contains no
  occurrence of `MultiTape`. `TreeScanner.Machine`, `TreeScanner.Steps`,
  `TreeScanner.Bound`, `BitTree.Bound`, `BitTree.BinaryMachine.Bound`,
  `BitTree.BinaryMachine.Machine`, `BitTree.Elias.Bound`,
  `BitTree.Elias.Machine`, `BitTree.EliasBinary.Bound`,
  `BitTreeScanner.Bound`, `BitTreeScanner.Machine`,
  `MultiTape.Computes`, `MultiTape.OfTr`,
  `MultiTape.OutputString`, `MultiTape.Rename`, `MultiTape.RunFrom`,
  `SizeBounded.Machine.Exec`, and `SizeBounded.Machine.Program` import
  one or both.
- `Cslib.Computability.Machines.Turing.MultiTape.Configuration` and
  `Cslib.Computability.Machines.Turing.MultiTape.ConfigBound`, added to
  cslib alongside the other `MultiTape` modules and imported by
  `SizeBounded.Machine.Register` and `Oitavem.Machine.SpaceTime`
  respectively.
- `Cslib.Foundations.Data.PFunctor.Free`, which cslib's history records
  as an addition in cslib PR #477 (2026-06-12); the pinned revision
  (2026-03-12) has no `Cslib/Foundations/Data/PFunctor/` directory. The
  `Cslib.FreeM` of the pinned `Cslib/Foundations/Control/Monad/Free.lean`
  (cslib PR #53) is a different structure, the free monad over an
  arbitrary `F : Type u → Type v` whose `liftBind` constructor takes an
  operation `op : F ι`, where `PFunctor.FreeM.liftBind` takes a shape
  `a : P.A` and a continuation on `P.B a`; it is not a rename.
  `BitTreeScanner.Encoding` instantiates `PFunctor.FreeM` at a
  `PFunctor` shape through `PFunctor.FreeM.rec` and
  `PFunctor.FreeM.liftM`, `Geb.Cslib.Foundations.Data.PFunctor.Free`
  issues `compile_inductive% PFunctor.FreeM`,
  `Geb.Prototypes.Definition.Basic` imports the module, and
  `Geb.Prototypes.InteractionNet.Term` defines its terms as
  `PFunctor.FreeM` over a signature's `PFunctor`.
- `Mathlib.CategoryTheory.Limits.Types.End`, which mathlib's history
  records as an addition in mathlib pull request 38382 (2026-05-12).
  It supplies the explicit end `Limits.Types.end_` in `Type`, with
  `Limits.Types.wedge` and `Limits.Types.wedgeIsLimit`. The pinned
  revision's only end is the `noncomputable` `Limits.end_` of
  `Mathlib/CategoryTheory/Limits/Shapes/End.lean`, a multiequalizer
  chosen through `HasEnd`; it is not a rename.
  `Geb.Prototypes.PHOAS.Category` imports the module.
- `Lean.DocString.View`, which Lean core's history records as an
  addition in Lean pull request 15064 (2026-09-18), the rewrite of the
  Verso docstring parser. It supplies `Lean.Doc.InlineView` and
  `Lean.Doc.BlockView`, views of the parser's syntax; the pinned
  toolchain's `Lean/DocString/` declares neither name and has no
  counterpart, so it is not a rename. `Geb.Prototypes.Kernel.MarkupVerso`
  imports the module.

The rules then exclude the following.

- Whole subtrees, together with their index modules: `TreeScanner`,
  `BitTreeScanner`, and `MultiTape`, whose modules are among those
  above or import them, directly or through a chain; `Oitavem`, whose
  `Word` imports `BitTreeScanner.Encoding` and whose every other module
  imports `Word`, `Machine.SpaceTime`, or an excluded `SizeBounded`
  machine module, directly or through a chain;
  `SizeBounded.Logspace.Machine`, every module of which imports a
  `SizeBounded.Machine` module, directly or through a chain;
  `SizeBounded.Machine.Loop`, `SizeBounded.Machine.Phase`, and
  `SizeBounded.Machine.Primitives`, every module of which imports
  `SizeBounded.Machine.Program`, directly or through a chain;
  `Geb.Prototypes.BitStream.Oitavem`, whose `Sig` and `Stream` import
  `Oitavem.Syntax` and whose other modules import those, directly or
  through a chain; `Geb.Cslib`, whose other modules are index modules
  over its `PFunctor.Free`; and `Geb.Prototypes.Definition`, every
  non-index module of which imports `Basic`, directly or through a
  chain; and `Geb.Prototypes.PHOAS`, whose `Basic` imports
  `Geb.Cslib.Foundations.Data.PFunctor.Free`, whose `Category` imports
  `Mathlib.CategoryTheory.Limits.Types.End`, and whose every module
  other than `Basic` imports `Basic`, directly or through a chain;
  and `Geb.Prototypes.FreeTopos.Internal.Holes`, which imports
  `Geb.Cslib.Foundations.Data.PFunctor.Free` and
  `Geb.Prototypes.FreeTopos.Internal.Conversion`, whose `Conditional`
  imports it, whose `Closed` and `Rose` import `Conditional`, and whose
  `Sequent` is imported only by `Closed`.
- Importers of an excluded module, individually. Under `BitTree`,
  `Machine` imports `TreeScanner.Machine` and `Steps` imports
  `Machine`; the `BinaryMachine` modules `BitStep`, `Carry`,
  `Execution`, `Macro`, `Representation`, `Return`, `Simulation`, and
  `Steps`, the `Elias` modules `Execution` and `MachineAccounting`
  through `MachineSteps`, and the `EliasBinary` modules other than
  `Bound`, `Account`, `Cost`, and `Need` import
  `BinaryMachine.Machine`, `Elias.Machine`, `TreeScanner.Steps`,
  `MultiTape.OutputString`, `BinaryMachine.Representation`, or one
  another. Under `Mazzanti`, `BitTree` imports `BitTree.Machine`,
  `Words` imports `Mazzanti.BitTree`, and `Bound` and `Growth` import
  `Words`. `Kristiansen.MachineBound` imports
  `SizeBounded.Machine.Main`. Under `SizeBounded`, `WordMachine`
  imports `TreeScanner.Machine` and `MachineBound` imports
  `WordMachine`; every module under `SizeBounded.Machine` other than
  `Exec`, `Program`, and `Register` imports `Program`, directly or
  through a chain, except the index modules
  `SizeBounded.Machine` and `SizeBounded.Machine.Compile` and the
  module `SizeBounded.Machine.Compile.Bound`, which imports only
  `SizeBounded.Basic`; `Logspace.EliasTree.Machine` and
  `Logspace.WTree.Machine` import `Logspace.Machine.Main`, and
  `Logspace.WTree.SigMachine` imports `Logspace.WTree.Machine`. Under
  `Geb.Prototypes`, `Typechecker.Oitavem` imports
  `Oitavem.BoundedQuantification` and `Oitavem.Length`;
  `RoseTree.Bits`, `Bootstrap`, and `FreeTopos.Translation` import
  `Oitavem.Word`; `RoseTree.Spine` imports `RoseTree.Bits` and
  `BitTree.EliasBinary.Bound`, `RoseTree.Packed` imports
  `RoseTree.Spine`, and `RoseTree.PackedBits`, `RoseTree.PackedDecode`,
  and `RoseTree.PackedWords` each import the preceding module starting
  with `RoseTree.Packed`. `RoseTree.PackedShared` imports `RoseTree.Packed`.
  `RoseTree.PackedSharedEq` imports `Kernel.Image`,
  `RoseTree.PackedShared`, and `RoseTree.PackedWords`.
  `Kernel.Image` imports both `RoseTree.Packed` and `RoseTree.PackedShared`,
  `Kernel.ImageRetract` imports both `Kernel.Image` and `RoseTree.PackedWords`,
  `Kernel.Command`, `Kernel.LoadCommand`, and `Kernel.Requests` import
  `Kernel.Image`, and `Kernel.ManifestCommand` imports `Kernel.Command`;
  `FreeTopos.Tactics.Hypotheses` and `FreeTopos.Tactics.Induction`
  import `FreeTopos.Translation`, `FreeTopos.Tactics.Search` imports
  both, `FreeTopos.Tactics.Trees` imports `FreeTopos.Tactics.Search`,
  and `FreeTopos.Tactics.Members` imports `FreeTopos.Tactics.Trees`;
  and
  `FreeTopos.TranslationLibrary`, `FreeTopos.TranslationKernel`,
  `FreeTopos.TranslationSound`, and
  `FreeTopos.TranslationSoundClassical` import, in turn, the one
  before, starting from `FreeTopos.Translation`; `FreeTopos.Literals`
  imports `FreeTopos.Translation`, `FreeTopos.Internal.Conversion`
  imports `FreeTopos.Literals`, and `LF.Topos.ProofsMod` imports
  `FreeTopos.Internal.Conversion`; `FreeTopos.Internal.MachineSound`
  imports `FreeTopos.Literals`, `FreeTopos.Internal.ConvDevelopment`
  imports `FreeTopos.Internal.Conversion`, and
  `FreeTopos.Internal.ByMachine` imports
  `FreeTopos.Internal.ConvDevelopment`; `FreeTopos.Internal.Accelerate`
  and `FreeTopos.Internal.Provers` import
  `FreeTopos.Internal.Conversion`, and `FreeTopos.Tactics.Reduction`
  imports `FreeTopos.Internal.Provers`; and
  `FreeTopos.TranslationExtension` imports `FreeTopos.TranslationSound`.
  Under
  `Geb.Prototypes.InteractionNet`, 117 modules import `Term`, directly
  or through a chain; the other 53 import neither `Term` nor any other
  excluded module.
- Orphans, imported only by excluded modules:
  `BitTree.BinaryMachine.Accounting` (by `BitStep` and `Execution`),
  `BitTree.BinaryMachine.Difference` (by `Representation` and `Steps`;
  its import of `Mathlib.Basic.IsEmpty.Defs` alone would fall under
  category 17), `BitTree.Elias.Counter` (by `MachineCounter` and
  `MachineModel`), and `BitTree.EliasBinary.Cost` (by `Represent`),
  with `BitTree.EliasBinary.Account` (by `Cost`) and
  `BitTree.EliasBinary.Need` (by `Account`) in turn.

The index modules `Geb`, `Geb.Prototypes`, and, under
`Geb.Prototypes`, `Computability`, `FreeTopos`, `FreeTopos.Internal`,
`FreeTopos.Tactics`, `InteractionNet`, `Kernel`, `LF.Topos`, and
`RoseTree`, and, under `Geb.Prototypes.Computability`, `BitTree`,
`BitTree.BinaryMachine`, `BitTree.Elias`, `BitTree.EliasBinary`,
`Kristiansen`, `Mazzanti`, `SizeBounded`, `SizeBounded.Machine`,
`SizeBounded.Machine.Compile`, `SizeBounded.Logspace`,
`SizeBounded.Logspace.EliasTree`, and `SizeBounded.Logspace.WTree`,
survive with their imports of excluded modules deleted.

## Tooling notes

- Linting: `lake lint Geb` (a lib name) is not a valid invocation —
  `lake lint` names modules. The refresh lints the single root module:
  `lake lint -- Geb`. `runLinter` loads one flat environment whose
  declaration set covers the root module's import closure, so the
  umbrella module gives whole-tree coverage for one environment's
  memory cost; enumerating every vendored module on the command line
  instead loads an environment per module and exhausts memory.
  `scripts/tests/test-lint-driver.sh` guards both halves of the
  invariant: the workflow keeps the root-module invocation, and no
  vendored `Geb.*` module is orphaned from the `Geb` umbrella (an
  orphan would silently escape the linter).
- Axiom check: the `GebLeanMeta.detectNonstandardAxiom` env_linter
  scans the vendored `Geb.*` tree via the
  `GebLeanAxiomChecks/Vendored.lean` gate
  (`#lint only detectNonstandardAxiom in Geb`), so a patch-introduced
  non-standard axiom fails `lake build GebLeanAxiomChecks`. This
  complements the build under `-DwarningAsError=true` (which rejects
  `sorry`). `propext`, `Quot.sound`, and `Classical.choice` are
  accepted; everything else is fatal.
- Category 2 above retains the `@[nolint checkUnivs]` attributes: only
  the `set_option linter.checkUnivs false in` lines are stripped; the
  `nolint` attributes remain the suppression the universe linter needs.
