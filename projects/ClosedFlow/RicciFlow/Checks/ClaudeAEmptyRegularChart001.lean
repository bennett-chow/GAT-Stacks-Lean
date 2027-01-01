/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularChart

/-!
# An empty regular chart of any dimension

For every metric flow `F` (universe `0`), every `d : ℕ` and every `s ∈ I`, there is a regular
chart `c : F.RegularChart` with `c.dim = d`, `c.times = {s}` and empty carrier (the empty open
subset of `ℝ^d`). Every condition of `RegularChart` is vacuous on an empty carrier. So the
dimension of a regular chart is not determined by the flow unless the carrier is nonempty.
-/

set_option autoImplicit false

open Set Filter MeasureTheory Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Checks.ClaudeAEmptyRegularChart001

open Bamler

variable {I : Set ℝ}

/-- The empty open subset of `ℝ^d`. -/
abbrev EmptyCarrier (d : ℕ) : Type :=
  (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))

instance (d : ℕ) : IsEmpty (EmptyCarrier d) := ⟨fun x => x.2⟩

instance (d : ℕ) : SigmaCompactSpace (EmptyCarrier d) := inferInstance

/-- The (unique) Riemannian metric on the empty manifold. -/
def emptyMetric (d : ℕ) : SmoothRiemannianMetric (𝓡 d) (EmptyCarrier d) where
  inner x := isEmptyElim x
  symm x := isEmptyElim x
  pos x := isEmptyElim x
  isVonNBounded x := isEmptyElim x
  contMDiff x := isEmptyElim x

/-- **An empty regular chart of dimension `d`** at the single time `s`. -/
def emptyRegularChart (F : MetricFlow.{0} I) (d : ℕ) (s : ℝ) (hs : s ∈ I) :
    F.RegularChart where
  dim := d
  Carrier := EmptyCarrier d
  times := {s}
  ordConnected_times := ordConnected_singleton
  times_subset := singleton_subset_iff.mpr hs
  metric _ := emptyMetric d
  isRicciFlowOn :=
    { locallySmooth := fun _ _ _ _ _ p _ => isEmptyElim p.2
      equation := fun _ _ x => isEmptyElim x }
  slice _ x := isEmptyElim x
  isOpenEmbedding := IsOpenEmbedding.of_isEmpty _
  localIsometry _ p := isEmptyElim p
  heat _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    { jointSmooth := fun q _ => isEmptyElim q.2
      jointCont := fun q _ => isEmptyElim q.2
      sliceSmooth := fun _ _ x => isEmptyElim x
      equation := fun _ _ x => isEmptyElim x }
  conjugate _ _ _ _ _ :=
    ⟨fun _ x => isEmptyElim x, fun _ _ x => isEmptyElim x,
      fun _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ =>
        { jointSmooth := fun q _ => isEmptyElim q.2
          jointCont := fun q _ => isEmptyElim q.2
          sliceSmooth := fun _ _ x => isEmptyElim x
          equation := fun _ _ x => isEmptyElim x }⟩

/-- **Empty regular charts of every dimension exist**: the dimension field of a regular chart is
unconstrained when its carrier is empty. -/
theorem exists_emptyRegularChart_of_dim (F : MetricFlow.{0} I) (d : ℕ) (s : ℝ) (hs : s ∈ I) :
    ∃ c : F.RegularChart, c.dim = d ∧ s ∈ c.times ∧ IsEmpty c.Carrier :=
  ⟨emptyRegularChart F d s hs, rfl, mem_singleton s, inferInstanceAs (IsEmpty (EmptyCarrier d))⟩

end RicciFlow.Checks.ClaudeAEmptyRegularChart001

#print axioms RicciFlow.Checks.ClaudeAEmptyRegularChart001.exists_emptyRegularChart_of_dim
