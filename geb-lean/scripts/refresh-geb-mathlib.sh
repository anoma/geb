#!/usr/bin/env bash
# Refresh vendor/geb-mathlib from upstream and re-apply the back-port patch.
# Usage: scripts/refresh-geb-mathlib.sh [<source-rev>]   (default: main)
set -euo pipefail

REPO_URL="https://github.com/rokopt/geb-mathlib.git"
SRC_REV="${1:-main}"

# Modules dropped from the vendored copy, each with its submodules and
# every import of it. A module qualifies when it depends on a definition
# absent from the pinned toolchain's dependencies and no patch hunk can
# supply it. See docs/geb-mathlib-backport-notes.md § Module exclusion.
#
# Name the narrowest module that carries the dependency, so that a
# sibling added upstream later is ingested rather than silently dropped.
#
# A module importing an excluded module is excluded in turn, since the
# import deletion below would otherwise leave it referring to
# declarations it no longer imports. The one exception is a directory's
# index module, which carries nothing but imports and survives the
# deletion.
#
# The entries originate in five cslib modules added after the pinned
# v4.29.0-rc6 revision:
# Cslib.Computability.Machines.Turing.MultiTape.{Deterministic,TapeLemmas},
# Cslib.Computability.Machines.Turing.MultiTape.{Configuration,ConfigBound},
# and Cslib.Foundations.Data.PFunctor.Free; in one mathlib module
# added after the pinned revision, Mathlib.CategoryTheory.Limits.Types.End;
# and in one Lean core module added after the pinned toolchain,
# Lean.DocString.View.
# Every entry imports one of them or an excluded module, directly or through a chain of such
# imports, or is imported only by excluded modules, which would leave
# it unreachable from the Geb umbrella (scripts/tests/test-lint-driver.sh
# reports these). docs/geb-mathlib-backport-notes.md § Current
# exclusions derives each entry.
EXCLUDED_MODULES=(
  Geb.Cslib
  Geb.Prototypes.BitStream.Oitavem
  Geb.Prototypes.Bootstrap
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Accounting
  Geb.Prototypes.Computability.BitTree.BinaryMachine.BitStep
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Bound
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Carry
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Difference
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Execution
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Machine
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Macro
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Representation
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Return
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Simulation
  Geb.Prototypes.Computability.BitTree.BinaryMachine.Steps
  Geb.Prototypes.Computability.BitTree.Bound
  Geb.Prototypes.Computability.BitTree.Elias.Bound
  Geb.Prototypes.Computability.BitTree.Elias.Counter
  Geb.Prototypes.Computability.BitTree.Elias.Execution
  Geb.Prototypes.Computability.BitTree.Elias.Machine
  Geb.Prototypes.Computability.BitTree.Elias.MachineAccounting
  Geb.Prototypes.Computability.BitTree.Elias.MachineBit
  Geb.Prototypes.Computability.BitTree.Elias.MachineConfig
  Geb.Prototypes.Computability.BitTree.Elias.MachineCounter
  Geb.Prototypes.Computability.BitTree.Elias.MachineEmpty
  Geb.Prototypes.Computability.BitTree.Elias.MachineEnd
  Geb.Prototypes.Computability.BitTree.Elias.MachineHeader
  Geb.Prototypes.Computability.BitTree.Elias.MachineHeaderBound
  Geb.Prototypes.Computability.BitTree.Elias.MachineModel
  Geb.Prototypes.Computability.BitTree.Elias.MachineNormalize
  Geb.Prototypes.Computability.BitTree.Elias.MachinePayload
  Geb.Prototypes.Computability.BitTree.Elias.MachineRead
  Geb.Prototypes.Computability.BitTree.Elias.MachineSimpleBound
  Geb.Prototypes.Computability.BitTree.Elias.MachineSteps
  Geb.Prototypes.Computability.BitTree.EliasBinary.Account
  Geb.Prototypes.Computability.BitTree.EliasBinary.BitStep
  Geb.Prototypes.Computability.BitTree.EliasBinary.Bound
  Geb.Prototypes.Computability.BitTree.EliasBinary.Cost
  Geb.Prototypes.Computability.BitTree.EliasBinary.Execution
  Geb.Prototypes.Computability.BitTree.EliasBinary.Increment
  Geb.Prototypes.Computability.BitTree.EliasBinary.Layout
  Geb.Prototypes.Computability.BitTree.EliasBinary.LengthRead
  Geb.Prototypes.Computability.BitTree.EliasBinary.Machine
  Geb.Prototypes.Computability.BitTree.EliasBinary.Need
  Geb.Prototypes.Computability.BitTree.EliasBinary.PassOne
  Geb.Prototypes.Computability.BitTree.EliasBinary.Payload
  Geb.Prototypes.Computability.BitTree.EliasBinary.Represent
  Geb.Prototypes.Computability.BitTree.EliasBinary.Simple
  Geb.Prototypes.Computability.BitTree.EliasBinary.SizeRead
  Geb.Prototypes.Computability.BitTree.EliasBinary.Steps
  Geb.Prototypes.Computability.BitTree.EliasBinary.Zeros
  Geb.Prototypes.Computability.BitTree.Machine
  Geb.Prototypes.Computability.BitTree.Steps
  Geb.Prototypes.Computability.BitTreeScanner
  Geb.Prototypes.Computability.Kristiansen.MachineBound
  Geb.Prototypes.Computability.Mazzanti.BitTree
  Geb.Prototypes.Computability.Mazzanti.Bound
  Geb.Prototypes.Computability.Mazzanti.Growth
  Geb.Prototypes.Computability.Mazzanti.Words
  Geb.Prototypes.Computability.MultiTape
  Geb.Prototypes.Computability.Oitavem
  Geb.Prototypes.Computability.SizeBounded.Logspace.EliasTree.Machine
  Geb.Prototypes.Computability.SizeBounded.Logspace.Machine
  Geb.Prototypes.Computability.SizeBounded.Logspace.WTree.Machine
  Geb.Prototypes.Computability.SizeBounded.Logspace.WTree.SigMachine
  Geb.Prototypes.Computability.SizeBounded.Machine.Bound
  Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Basic
  Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Body
  Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Comp
  Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Correct
  Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Family
  Geb.Prototypes.Computability.SizeBounded.Machine.Compile.LoopEval
  Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Srn
  Geb.Prototypes.Computability.SizeBounded.Machine.Compile.SrnInit
  Geb.Prototypes.Computability.SizeBounded.Machine.Compile.Theorem
  Geb.Prototypes.Computability.SizeBounded.Machine.Emit
  Geb.Prototypes.Computability.SizeBounded.Machine.Exec
  Geb.Prototypes.Computability.SizeBounded.Machine.Loop
  Geb.Prototypes.Computability.SizeBounded.Machine.Main
  Geb.Prototypes.Computability.SizeBounded.Machine.Phase
  Geb.Prototypes.Computability.SizeBounded.Machine.Primitives
  Geb.Prototypes.Computability.SizeBounded.Machine.Program
  Geb.Prototypes.Computability.SizeBounded.Machine.Register
  Geb.Prototypes.Computability.SizeBounded.Machine.Seq
  Geb.Prototypes.Computability.SizeBounded.Machine.SeqFin
  Geb.Prototypes.Computability.SizeBounded.Machine.Wrapper
  Geb.Prototypes.Computability.SizeBounded.MachineBound
  Geb.Prototypes.Computability.SizeBounded.WordMachine
  Geb.Prototypes.Computability.TreeScanner
  Geb.Prototypes.Definition
  Geb.Prototypes.FreeTopos.Internal.Accelerate
  Geb.Prototypes.FreeTopos.Internal.ByMachine
  Geb.Prototypes.FreeTopos.Internal.ConvDevelopment
  Geb.Prototypes.FreeTopos.Internal.Conversion
  Geb.Prototypes.FreeTopos.Internal.Holes
  Geb.Prototypes.FreeTopos.Internal.MachineSound
  Geb.Prototypes.FreeTopos.Internal.Provers
  Geb.Prototypes.FreeTopos.Literals
  Geb.Prototypes.FreeTopos.Tactics.Hypotheses
  Geb.Prototypes.FreeTopos.Tactics.Induction
  Geb.Prototypes.FreeTopos.Tactics.Members
  Geb.Prototypes.FreeTopos.Tactics.Reduction
  Geb.Prototypes.FreeTopos.Tactics.Search
  Geb.Prototypes.FreeTopos.Tactics.Trees
  Geb.Prototypes.FreeTopos.Translation
  Geb.Prototypes.FreeTopos.TranslationExtension
  Geb.Prototypes.FreeTopos.TranslationKernel
  Geb.Prototypes.FreeTopos.TranslationLibrary
  Geb.Prototypes.FreeTopos.TranslationSound
  Geb.Prototypes.FreeTopos.TranslationSoundClassical
  Geb.Prototypes.InteractionNet.Allocation
  Geb.Prototypes.InteractionNet.AssemblyEmbedding
  Geb.Prototypes.InteractionNet.AssemblyIso
  Geb.Prototypes.InteractionNet.BoundaryClosure
  Geb.Prototypes.InteractionNet.BoundaryRenaming
  Geb.Prototypes.InteractionNet.BoundarySplice
  Geb.Prototypes.InteractionNet.Calculus
  Geb.Prototypes.InteractionNet.CalculusGraphSimulation
  Geb.Prototypes.InteractionNet.CalculusInterface
  Geb.Prototypes.InteractionNet.Call
  Geb.Prototypes.InteractionNet.ClosedTermReadback
  Geb.Prototypes.InteractionNet.ConfigAgentPairContext
  Geb.Prototypes.InteractionNet.ConfigAgentPairForest
  Geb.Prototypes.InteractionNet.ConfigAppendForest
  Geb.Prototypes.InteractionNet.ConfigAppendOccurrences
  Geb.Prototypes.InteractionNet.ConfigEliminationAllocation
  Geb.Prototypes.InteractionNet.ConfigEliminationContext
  Geb.Prototypes.InteractionNet.ConfigEliminationForest
  Geb.Prototypes.InteractionNet.ConfigEliminationOccurrences
  Geb.Prototypes.InteractionNet.ConfigEliminationSimulation
  Geb.Prototypes.InteractionNet.ConfigGraph
  Geb.Prototypes.InteractionNet.ConfigGraphBoundary
  Geb.Prototypes.InteractionNet.ConfigGraphContext
  Geb.Prototypes.InteractionNet.ConfigGraphIso
  Geb.Prototypes.InteractionNet.ConfigGraphNormal
  Geb.Prototypes.InteractionNet.ConfigGraphPermutation
  Geb.Prototypes.InteractionNet.ConfigGraphRenaming
  Geb.Prototypes.InteractionNet.ConfigHeadForest
  Geb.Prototypes.InteractionNet.ConfigHeadOccurrences
  Geb.Prototypes.InteractionNet.ConfigInteractionAllocation
  Geb.Prototypes.InteractionNet.ConfigInteractionAssembly
  Geb.Prototypes.InteractionNet.ConfigInteractionBoundary
  Geb.Prototypes.InteractionNet.ConfigInteractionContext
  Geb.Prototypes.InteractionNet.ConfigInteractionEmbedding
  Geb.Prototypes.InteractionNet.ConfigInteractionForest
  Geb.Prototypes.InteractionNet.ConfigInteractionLeaves
  Geb.Prototypes.InteractionNet.ConfigInteractionSimulation
  Geb.Prototypes.InteractionNet.ConfigInteractionWiring
  Geb.Prototypes.InteractionNet.ConfigNamelessGraph
  Geb.Prototypes.InteractionNet.ConfigSubstitutionGraph
  Geb.Prototypes.InteractionNet.ConfigVariableEquation
  Geb.Prototypes.InteractionNet.ConstructorReadback
  Geb.Prototypes.InteractionNet.ContractionCoupling
  Geb.Prototypes.InteractionNet.Copying
  Geb.Prototypes.InteractionNet.CopyingNormalization
  Geb.Prototypes.InteractionNet.CouplingCancellation
  Geb.Prototypes.InteractionNet.CouplingComposition
  Geb.Prototypes.InteractionNet.CouplingIdentity
  Geb.Prototypes.InteractionNet.CouplingWires
  Geb.Prototypes.InteractionNet.Data
  Geb.Prototypes.InteractionNet.EquationGraph
  Geb.Prototypes.InteractionNet.EquationGraphSubstitution
  Geb.Prototypes.InteractionNet.Erasure
  Geb.Prototypes.InteractionNet.Evaluation
  Geb.Prototypes.InteractionNet.Execution
  Geb.Prototypes.InteractionNet.ExecutionGraphSimulation
  Geb.Prototypes.InteractionNet.Expression
  Geb.Prototypes.InteractionNet.ForestAttachment
  Geb.Prototypes.InteractionNet.ForestAttachmentContext
  Geb.Prototypes.InteractionNet.ForestIso
  Geb.Prototypes.InteractionNet.ForestSubstitution
  Geb.Prototypes.InteractionNet.GraphAssembly
  Geb.Prototypes.InteractionNet.GraphClosure
  Geb.Prototypes.InteractionNet.GraphContext
  Geb.Prototypes.InteractionNet.HeadPairGraph
  Geb.Prototypes.InteractionNet.Kernel
  Geb.Prototypes.InteractionNet.KernelAdequacy
  Geb.Prototypes.InteractionNet.KernelApplication
  Geb.Prototypes.InteractionNet.KernelContext
  Geb.Prototypes.InteractionNet.KernelControl
  Geb.Prototypes.InteractionNet.KernelEquality
  Geb.Prototypes.InteractionNet.KernelEvaluation
  Geb.Prototypes.InteractionNet.KernelGraph
  Geb.Prototypes.InteractionNet.KernelGraphAdequacy
  Geb.Prototypes.InteractionNet.KernelGraphReadback
  Geb.Prototypes.InteractionNet.KernelPrimitives
  Geb.Prototypes.InteractionNet.KernelRecursors
  Geb.Prototypes.InteractionNet.KernelRules
  Geb.Prototypes.InteractionNet.KernelSaturation
  Geb.Prototypes.InteractionNet.KernelValue
  Geb.Prototypes.InteractionNet.KernelValueShape
  Geb.Prototypes.InteractionNet.Normalization
  Geb.Prototypes.InteractionNet.Observation
  Geb.Prototypes.InteractionNet.Output
  Geb.Prototypes.InteractionNet.PairReconstruction
  Geb.Prototypes.InteractionNet.PairedBoundary
  Geb.Prototypes.InteractionNet.PartialClosureCoupling
  Geb.Prototypes.InteractionNet.PartialClosureIdentity
  Geb.Prototypes.InteractionNet.Preservation
  Geb.Prototypes.InteractionNet.Program
  Geb.Prototypes.InteractionNet.ProgramCorrect
  Geb.Prototypes.InteractionNet.ProgramGraph
  Geb.Prototypes.InteractionNet.RuleBoundaryOccurrences
  Geb.Prototypes.InteractionNet.RuleGraph
  Geb.Prototypes.InteractionNet.RuleInstantiationAllocation
  Geb.Prototypes.InteractionNet.RuleInstantiationCancellation
  Geb.Prototypes.InteractionNet.RuleInstantiationCells
  Geb.Prototypes.InteractionNet.RuleInstantiationForest
  Geb.Prototypes.InteractionNet.RuleInstantiationLeaves
  Geb.Prototypes.InteractionNet.RuleInstantiationSplices
  Geb.Prototypes.InteractionNet.RuleInternalWiring
  Geb.Prototypes.InteractionNet.RuleLeafPartition
  Geb.Prototypes.InteractionNet.RuleOpenForest
  Geb.Prototypes.InteractionNet.SingletonGraph
  Geb.Prototypes.InteractionNet.Substitution
  Geb.Prototypes.InteractionNet.Tasks
  Geb.Prototypes.InteractionNet.Term
  Geb.Prototypes.InteractionNet.TermAttachmentAgent
  Geb.Prototypes.InteractionNet.TermAttachmentVariable
  Geb.Prototypes.InteractionNet.TermCellOrder
  Geb.Prototypes.InteractionNet.TermGraph
  Geb.Prototypes.InteractionNet.TermGraphAttachment
  Geb.Prototypes.InteractionNet.TermGraphNormal
  Geb.Prototypes.InteractionNet.TermGraphReadback
  Geb.Prototypes.InteractionNet.TermGraphRenaming
  Geb.Prototypes.InteractionNet.TermGraphSimulation
  Geb.Prototypes.InteractionNet.TermGraphSubstitution
  Geb.Prototypes.InteractionNet.TermGraphSum
  Geb.Prototypes.Kernel.Command
  Geb.Prototypes.Kernel.Image
  Geb.Prototypes.Kernel.ImageRetract
  Geb.Prototypes.Kernel.LoadCommand
  Geb.Prototypes.Kernel.ManifestCommand
  Geb.Prototypes.Kernel.MarkupVerso
  Geb.Prototypes.Kernel.Requests
  Geb.Prototypes.LF.Topos.ProofsMod
  Geb.Prototypes.PHOAS
  Geb.Prototypes.RoseTree.Bits
  Geb.Prototypes.RoseTree.Packed
  Geb.Prototypes.RoseTree.PackedBits
  Geb.Prototypes.RoseTree.PackedDecode
  Geb.Prototypes.RoseTree.PackedShared
  Geb.Prototypes.RoseTree.PackedSharedEq
  Geb.Prototypes.RoseTree.PackedWords
  Geb.Prototypes.RoseTree.Spine
  Geb.Prototypes.Typechecker.Oitavem
)
ROOT="$(cd "$(dirname "$0")/.." && pwd)"   # geb-lean package root
VENDOR="$ROOT/vendor/geb-mathlib"
PATCH="$ROOT/scripts/geb-mathlib-backport.patch"

# Fail immediately if the back-port patch is missing.
[ -f "$PATCH" ] || { echo "error: back-port patch not found: $PATCH" >&2; exit 1; }

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
git clone --quiet "$REPO_URL" "$TMP/gm"
git -C "$TMP/gm" checkout --quiet "$SRC_REV"
# A content checksum, not a commit hash: the commit that last touched
# the patch is unavailable in a shallow CI checkout and cannot name
# itself when the patch and PROVENANCE.md change in the same commit.
SRC_SHA="$(git -C "$TMP/gm" rev-parse HEAD)"
PATCH_SHA256="$(sha256sum "$PATCH" | cut -d' ' -f1)"
# One sub-list item per entry; a single line would be unreadable.
EXCLUDED_RENDERED="$(printf '\n  - %s' "${EXCLUDED_MODULES[@]}")"

# Complete overwrite of the Geb namespace (no orphaned files).
rm -f "$VENDOR/Geb.lean"; rm -rf "$VENDOR/Geb"
cp "$TMP/gm/Geb.lean" "$VENDOR/Geb.lean"
cp -R "$TMP/gm/Geb" "$VENDOR/Geb"
cp "$TMP/gm/LICENSE" "$VENDOR/LICENSE"

cat > "$VENDOR/PROVENANCE.md" <<EOF
# Vendored geb-mathlib provenance

- Source: $REPO_URL
- Source commit: $SRC_SHA
- Back-port patch: scripts/geb-mathlib-backport.patch (sha256 $PATCH_SHA256)
- Excluded modules, each dropped along with its submodules and every import of it (see scripts/refresh-geb-mathlib.sh):$EXCLUDED_RENDERED
- \`GebMeta\` is not vendored: every import of it is dropped, each \`{citeKey}\` docstring role it supplies is rewritten to its escaped bracketed key, and each \`{name}\` role naming one of its declarations is rewritten to \`{lit}\`; see scripts/refresh-geb-mathlib.sh.
- The files under \`Geb/\` are an unmodified mirror of the source commit except where the back-port patch changes them and where the exclusion above removes them; modified files carry a change notice in their header comment.
EOF

# Apply the back-port patch; a rejection is a hard, reportable failure.
# git apply resolves paths from the git repository root, not from a
# subdirectory; use --directory so the patch paths (vendor/geb-mathlib/...)
# resolve correctly when geb-lean is a subdirectory of a monorepo.
GIT_ROOT="$(git -C "$ROOT" rev-parse --show-toplevel)"
REL="$(realpath --relative-to="$GIT_ROOT" "$ROOT")"
( cd "$GIT_ROOT" && git apply -p1 --directory="$REL" "$PATCH" )

# Drop excluded modules after patching, so every hunk still anchors
# against the pristine upstream text it was generated from.
for mod in "${EXCLUDED_MODULES[@]}"; do
  rm -f "$VENDOR/${mod//.//}.lean"
  rm -rf "$VENDOR/${mod//.//}"
  # An import of an excluded module or of any of its submodules, in any
  # of the module system's four import forms and with or without a
  # trailing comment, would leave the surviving tree with a bad import.
  # The module name's dots are escaped so that each matches only itself.
  find "$VENDOR" -name '*.lean' -exec sed -i -E \
    "/^(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+${mod//./\\.}([.[:space:]]|\$)/d" {} +
done

# GebMeta is not vendored (its env_linter would mis-audit geb-lean). It
# supplies the `{citeKey}` docstring role, which upstream's literate
# modules use under `doc.verso`; the pinned toolchain supports every
# other role such a module writes. Drop each import of GebMeta, in any
# of the module system's four forms; rewrite each `{citeKey}` span to
# the escaped bracketed key, `\[Key\]`, the `doc.verso` spelling of
# mathlib's bare `[Key]` citation form; and rewrite each `{name}` span
# naming a GebMeta declaration to a `{lit}` span, since `{name}`
# resolves its constant and the constant is absent. See
# docs/geb-mathlib-backport-notes.md § 1.
find "$VENDOR" -name '*.lean' -exec sed -i -E \
  -e '/^(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+GebMeta([[:space:]]|$)/d' \
  -e 's/[{]citeKey[}]`([^`]*)`/\\[\1\\]/g' \
  -e 's/[{]name[}]`(GebMeta\.[^`]*)`/{lit}`\1`/g' {} +

# A refresh that changes no vendored content (an upstream revision
# touching none of the mirrored files) leaves at most PROVENANCE.md
# modified. Restore it in that case so the tree is byte-clean and the
# CI workflow's create-pull-request step opens no pull request.
if ! git -C "$GIT_ROOT" status --porcelain -- "$REL/vendor/geb-mathlib" \
    | grep -qv 'PROVENANCE\.md$'; then
  git -C "$GIT_ROOT" checkout -- "$REL/vendor/geb-mathlib/PROVENANCE.md"
  echo "No vendored content changed; refresh is a no-op."
else
  echo "Refreshed vendor/geb-mathlib to $SRC_SHA and applied back-port patch."
fi
