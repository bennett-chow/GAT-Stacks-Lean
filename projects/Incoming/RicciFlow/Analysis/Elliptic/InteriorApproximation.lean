/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LocalResolutionExtension

/-! # Analytic inputs for the smooth approximation on a resolution

A strict old input has an approximating family, with bounds and
local data. There is no limiting potential or selection of indices in
this hypothesis. The bounded mass used here can have a larger domain
of geometric validity than the mass for continuous comparison.
-/

open Filter Real Set
open scoped Topology ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  {d : ℕ} {C : RegularMassChart X Y d} {τ σ : Measure X}
  {D : I → LeviMean Y} {v : Y → ℝ} {h : ℝ}

/-- A local extension theorem, regular volume law, continuity
principle, integrability and approximate equations with estimates.
The data may depend on the fixed step and its old input. -/
def HasInteriorApproximation (C : RegularMassChart X Y d) (D : I → LeviMean Y)
    (τ σ : Measure X) (h : ℝ) (v : Y → ℝ) : Prop :=
  (∀ x, map (C.chart x) (𝓝 0) = 𝓝 x) ∧
  ∃ (J : Type) (A : PotentialCover C.inclusion J) (m : (X → ℝ) → Measure X) (θ : Measure Y)
    (V : ℕ → Y → ℝ) (K L : X → Set (Fin d → ℂ)) (a b : ℝ) (F : X → ℝ),
    C.HasRegularGeometry τ m A ∧ A.ExtendsLocal ∧
    HasPowerContinuity A.admissible (pushRegularMass C.inclusion m) θ ∧
    HasHigherDensity (σ.map C.inclusion) θ ∧ Measurable F ∧
    σ = τ.withDensity (fun x => ENNReal.ofReal (exp (F x))) ∧
    (∀ x, C.HasInteriorEstimates x V (K x) (L x)) ∧
    (∀ j, ∀ y ∈ range C.inclusion, V j y ∈ Icc a b) ∧
    C.HasPatchMargins D K V ∧ C.HasApproximateLaw V h v F

omit [MeasurableSpace X] in
/-- A continuous image of a countable union of compact sets is
measurable in a Hausdorff space with measurable open sets. -/
theorem measurable_regular_image [SigmaCompactSpace X] [T2Space Y] [OpensMeasurableSpace Y]
    {i : X → Y} (ci : Continuous i) : MeasurableSet (range i) := by
  obtain ⟨K, hk, eq⟩ := isSigmaCompact_range ci
  rw [← eq]
  exact MeasurableSet.iUnion fun n => (hk n).isClosed.measurableSet

/-- With the usual topological hypotheses, the estimates and
local data suffice to supply the resolution limit. -/
theorem HasInteriorApproximation.limit [BorelSpace X] [SigmaCompactSpace X]
    [CompactSpace Y] [T2Space Y] [BorelSpace Y] (p : C.HasInteriorApproximation D τ σ h v)
    (di : IsDenseInducing C.inclusion) (cv : Continuous v) (hh : 0 < h) :
    ∃ u, C.HasResolutionLimit D τ σ h (v ∘ C.inclusion) u := by
  obtain ⟨charts, J, A, m, θ, V, K, L, a, b, F, reg, localExt, cont, vol, mf, ref, est,
    values, margins, law⟩ := p
  have ci := di.continuous
  have ext := ExtendsRegularMetrics.of_local di ci.measurable (measurable_regular_image ci)
    charts reg localExt a b
  obtain ⟨q, lo⟩ := (isCompact_univ.image cv).bddBelow
  obtain ⟨w, _, _, _, lim⟩ := HasResolutionLimit.of_interior_estimates
    (isSigmaCompact_range ci).isLindelof est values margins law ext cont vol ci.measurable
      cv.measurable (fun y => lo (show v y ∈ v '' univ from ⟨y, mem_univ y, rfl⟩)) hh mf ref
  exact ⟨w ∘ C.inclusion, lim⟩

end MeasureTheory.RegularMassChart
