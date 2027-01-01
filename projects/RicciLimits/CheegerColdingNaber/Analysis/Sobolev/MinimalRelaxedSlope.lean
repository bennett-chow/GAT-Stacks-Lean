/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSlope
import CheegerColdingNaber.MeasureTheory.L2Norm

/-! The unique minimal relaxed slope on its actual finite-energy domain. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A minimal relaxed slope is a relaxed slope with least L2 norm. -/
def IsMinimalRelaxedSlope (μ : Measure X) (f g : Lp ℝ 2 μ) : Prop :=
  IsRelaxedSlope μ f g ∧ ∀ h, IsRelaxedSlope μ f h → ‖g‖ ≤ ‖h‖

/-- The actual L2 domain of finite relaxed slope energy. -/
def relaxedSlopeDomain (μ : Measure X) : Set (Lp ℝ 2 μ) :=
  {f | ∃ g, IsRelaxedSlope μ f g}

/-- The unique minimal relaxed slope, defined only on the finite-energy domain. -/
def minimalRelaxedSlope (μ : Measure X) (f : relaxedSlopeDomain μ) : Lp ℝ 2 μ :=
  (existsUnique_minimal_relaxedSlope μ f.val f.property).choose

/-- The canonical selected slope satisfies the exact minimality specification. -/
theorem isMinimalRelaxedSlope_minimalRelaxedSlope
    (μ : Measure X) (f : relaxedSlopeDomain μ) :
    IsMinimalRelaxedSlope μ f.val (minimalRelaxedSlope μ f) :=
  (existsUnique_minimal_relaxedSlope μ f.val f.property).choose_spec.1

/-- A proved norm minimizer is the canonical minimal relaxed slope. -/
theorem IsMinimalRelaxedSlope.eq_minimalRelaxedSlope
    {μ : Measure X} {f : relaxedSlopeDomain μ} {g : Lp ℝ 2 μ}
    (hg : IsMinimalRelaxedSlope μ f.val g) : g = minimalRelaxedSlope μ f :=
  (existsUnique_minimal_relaxedSlope μ f.val f.property).choose_spec.2 g hg

/-- A unit-Lipschitz function whose every relaxed slope has energy at least
one has constant one as its minimal relaxed slope. -/
theorem isMinimalRelaxedSlope_one_of_energy_lower_bound
    (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℝ} (hF : LipschitzWith 1 F) (f : Lp ℝ 2 μ)
    (hf : f =ᵐ[μ] F)
    (hlower : ∀ g : Lp ℝ 2 μ, IsRelaxedSlope μ f g → 1 ≤ ∫ x, g x ^ 2 ∂μ) :
    IsMinimalRelaxedSlope μ f ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))) := by
  let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))
  have hone : oneLp =ᵐ[μ] (fun _ : X => (1 : ℝ)) := (memLp_const (1 : ℝ)).coeFn_toLp
  have hrel : IsRelaxedSlope μ f oneLp := by
    apply subset_closure
    refine ⟨F, 1, hF, hf.symm, ?_⟩
    filter_upwards [hone] with x hx
    rw [hx]
    exact hF.pointwiseLipschitz_toReal_le x
  have hnorm : ‖oneLp‖ ^ 2 = 1 := by
    rw [Lp.norm_sq_eq_integral_sq]
    calc
      (∫ x, oneLp x ^ 2 ∂μ) = ∫ _ : X, (1 : ℝ) ^ 2 ∂μ :=
        integral_congr_ae (hone.fun_comp fun t => t ^ 2)
      _ = 1 := by simp
  refine ⟨hrel, ?_⟩
  intro g hg
  have hge := hlower g hg
  rw [← Lp.norm_sq_eq_integral_sq] at hge
  nlinarith [norm_nonneg oneLp, norm_nonneg g]

end MeasureTheory
