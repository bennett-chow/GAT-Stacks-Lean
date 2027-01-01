/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LeviMean

/-! # Simultaneous lower bounds for local mean tests

Intersect the two neighborhoods and decrease both margins to their
minimum. This is the local strict condition needed for smoothing.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace Real

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {I : Type*}
  {D : I → LeviMean Y} {x : Y} {f g : Y → ℝ} {c δ : ℝ}

/-- Require the mean inequalities on all tests contained in a single
neighborhood, with one common coefficient. -/
def HasMeanBoundAt (D : I → LeviMean Y) (c : ℝ) (x : Y) (f : Y → ℝ) : Prop :=
  ∃ U ∈ 𝓝 x, ContinuousOn f U ∧ ∀ i, (D i).carrier ⊆ U → (D i).Tests c f

/-- A local strictly positive margin, allowed to depend on the point. -/
def HasStrictMeans (D : I → LeviMean Y) (x : Y) (f : Y → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ HasMeanBoundAt D c x f

/-- Shrinking the neighborhood makes all remaining test measures
concentrate on the region of equality. -/
theorem HasMeanBoundAt.congr (h : HasMeanBoundAt D c x f) (e : f =ᶠ[𝓝 x] g) :
    HasMeanBoundAt D c x g := by
  obtain ⟨U, hu, cf, test⟩ := h
  let V := U ∩ {y | f y = g y}
  have hv : V ∈ 𝓝 x := inter_mem hu e
  have eq : EqOn g f V := fun _ hy => hy.2.symm
  refine ⟨V, hv, (cf.mono inter_subset_left).congr eq, fun i hi => ?_⟩
  have ae : g =ᵐ[(D i).μ] f := (D i).supported.mono fun y hy => eq (hi hy)
  unfold LeviMean.Tests
  rw [eq (hi (D i).mem), integral_congr_ae ae]
  exact test i (hi.trans inter_subset_left)

variable [T2Space Y] [OpensMeasurableSpace Y]

/-- A regularized maximum inherits the smaller strict margin. -/
theorem isMaxStableGerm_strictMeans (D : I → LeviMean Y) : IsMaxStableGerm (HasStrictMeans D) := by
  constructor
  · rintro y u v e ⟨a, ha, hu⟩
    exact ⟨a, ha, hu.congr e⟩
  · rintro y u v t ht ⟨a, ha, U, hu, cu, tu⟩ ⟨b, hb, V, hv, cv, tv⟩
    refine ⟨min a b, lt_min ha hb, U ∩ V, inter_mem hu hv, ?_, ?_⟩
    · exact (smoothMax.contDiff t).continuous.comp_continuousOn
        ((cu.mono inter_subset_left).prodMk (cv.mono inter_subset_right))
    · intro i hi
      have hl := hi.trans inter_subset_left
      have hr := hi.trans inter_subset_right
      exact ((tu i hl).mono (min_le_left _ _)).maximum ((tv i hr).mono (min_le_right _ _))
        ht (cu.mono hl) (cv.mono hr)

end Real
