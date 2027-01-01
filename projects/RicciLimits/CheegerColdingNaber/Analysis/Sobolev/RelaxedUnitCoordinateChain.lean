/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSmoothCoordinateEnergy
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Every C1 scalar function of a unit harmonic coordinate has its exact minimal slope. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- A real coordinate with proved unit minimal slope supplies the exact
constant minima for all continuous linear functions of that coordinate. -/
theorem linear_minima_of_unit_real_coordinate
    {F : X → ℝ} (hF : Continuous F) {f : Lp ℝ 2 μ} (hrep : f =ᵐ[μ] F)
    (hf : IsMinimalRelaxedSlope μ f
      ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    (ℓ : ℝ →L[ℝ] ℝ) :
    IsMinimalRelaxedSlope μ
      (ContinuousMap.toLp 2 μ ℝ ⟨ℓ ∘ F, ℓ.continuous.comp hF⟩)
      ((memLp_const ‖ℓ‖).toLp (fun _ : X => ‖ℓ‖)) := by
  have happly (t : ℝ) : ℓ t = ℓ 1 * t := by
    simpa only [smul_eq_mul, mul_one, mul_comm] using ℓ.map_smul t (1 : ℝ)
  have hmap : ℓ = ContinuousLinearMap.toSpanSingleton ℝ (ℓ 1) := by
    apply ContinuousLinearMap.ext
    intro t
    change ℓ t = t * ℓ 1
    rw [happly t, mul_comm]
  have hnorm : ‖ℓ‖ = |ℓ 1| := by
    conv_lhs => rw [hmap, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
  have heqf : (ℓ 1) • f = ContinuousMap.toLp 2 μ ℝ
      ⟨ℓ ∘ F, ℓ.continuous.comp hF⟩ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (ℓ 1) f, hrep,
      ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ)
        ⟨ℓ ∘ F, ℓ.continuous.comp hF⟩] with x h1 h2 h3
    change (ContinuousMap.toLp 2 μ ℝ ⟨ℓ ∘ F, ℓ.continuous.comp hF⟩) x = ℓ (F x) at h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, happly (F x)]
  have heqg : |ℓ 1| • ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))) =
      ((memLp_const ‖ℓ‖).toLp (fun _ : X => ‖ℓ‖) : Lp ℝ 2 μ) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (μ := μ) (p := 2) |ℓ 1|
        ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))),
      (memLp_const (1 : ℝ)).coeFn_toLp (μ := μ) (p := 2),
      (memLp_const ‖ℓ‖).coeFn_toLp (μ := μ) (p := 2)] with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, mul_one, hnorm]
  simpa only [heqf, heqg] using hf.smul (ℓ 1)

/-- Every C1 function of a one-Lipschitz unit coordinate has the exact
absolute-derivative minimal slope, with no monotonicity assumption. -/
theorem isMinimalRelaxedSlope_c1_unit_coordinate
    {F : X → ℝ} (hF : LipschitzWith 1 F) {f : Lp ℝ 2 μ} (hrep : f =ᵐ[μ] F)
    (hf : IsMinimalRelaxedSlope μ f
      ((memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    IsMinimalRelaxedSlope μ
      (ContinuousMap.toLp 2 μ ℝ ⟨ψ ∘ F, hψ.continuous.comp hF.continuous⟩)
      (ContinuousMap.toLp 2 μ ℝ ⟨fun x => ‖fderiv ℝ ψ (F x)‖,
        (hψ.continuous_fderiv (by norm_num)).norm.comp hF.continuous⟩) :=
  isMinimalRelaxedSlope_c1_coordinate_composition hF
    (linear_minima_of_unit_real_coordinate hF.continuous hrep hf) hψ
end MeasureTheory
