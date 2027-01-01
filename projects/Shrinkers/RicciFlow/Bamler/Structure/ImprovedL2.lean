/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ImprovedL2Integral
import RicciFlow.Bamler.Structure.ImprovedL2TimeSlice

/-! # The improved weighted L2 estimates with one uniform constant -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- One positive dimension/entropy constant for both improved estimates. -/
def improvedL2Constant (n : ℕ) (Y : ℝ) : ℝ :=
  max 1 (max (improvedL2TimeConstant n Y) (improvedL2SliceConstant n Y))

theorem improvedL2Constant_pos (n : ℕ) (Y : ℝ) : 0 < improvedL2Constant n Y :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The first improved estimate on exactly the time band in Bamler III
`eq_improved_L2_bound_1`, obtained by restricting the nonnegative energy. -/
theorem integral_improved_weighted_energy_source_band_le_log
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r θ α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    (∫ t in (T - r ^ 2)..(T - θ * r ^ 2),
      let f := kernelPotential S.base.metric K t T p
      let q := normGradSqFun (S.base.metric t) f
      ∫ x, ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) +
        q x + (T - t) * (q x) ^ 2 + (1 / (T - t)) * Real.exp (α * f x) + 1 / (T - t)) *
        Real.exp (2 * α * f x) ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      improvedL2TimeConstant (Module.finrank ℝ E) Y * |Real.log θ| := by
  let f := fun t => kernelPotential S.base.metric K t T p
  let q := fun t => normGradSqFun (S.base.metric t) (f t)
  let F := fun t => ∫ x,
    ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
      (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
      q t x + (T - t) * (q t x) ^ 2 + (1 / (T - t)) * Real.exp (α * f t x) + 1 / (T - t)) *
      Real.exp (2 * α * f t x) ∂conjugateKernelMeasure S.base.metric K T p t
  obtain ⟨hi, hb⟩ := improved_weighted_energy_integrable_and_le_log S hS hflow hcarrier hg hK
    ha hr hTb hθ p hα hN
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hs : T - (11 / 10) * r ^ 2 ≤ T - r ^ 2 := by linarith only [hr2]
  have hd : T - r ^ 2 ≤ T - θ * r ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hθ.2 hr2.le
    linarith only [hh, hr2]
  have hdT : T - θ * r ^ 2 < T := by nlinarith only [mul_pos hθ.1 hr2]
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (T - (11 / 10) * r ^ 2) (T - θ * r ^ 2))] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hτ : 0 ≤ T - t := (sub_pos.mpr (ht.2.trans_lt hdT)).le
    apply integral_nonneg
    intro x
    have hq : 0 ≤ q t x := metric_inner_self_nonneg (S.base.metric t) x
      (gradientFun (S.base.metric t) (f t) x)
    have hA := normSq0S_nonneg (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
    have hH := normSq0S_nonneg (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x)
    positivity
  have hm := intervalIntegral.integral_mono_interval (μ := volume) hs hd le_rfl hp hi
  exact hm.trans hb

/-- Bamler III `Prop_improved_L2`: the full time-integrated and
distinguished-time estimates with one constant chosen before geometry. -/
theorem improved_weighted_L2_estimates
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r θ α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let f := fun t => kernelPotential S.base.metric K t T p
    let q := fun t => normGradSqFun (S.base.metric t) (f t)
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let t₀ := T - r ^ 2
    let τ₀ := T - t₀
    ((∫ t in (T - r ^ 2)..(T - θ * r ^ 2),
      ∫ x, ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
        q t x + (T - t) * (q t x) ^ 2 + (1 / (T - t)) * Real.exp (α * f t x) + 1 / (T - t)) *
        Real.exp (2 * α * f t x) ∂ν t) ≤
      improvedL2Constant (Module.finrank ℝ E) Y * |Real.log θ|) ∧
    ((∫ x, (τ₀ * |metricScalarAt (S.base.metric t₀) x| +
      τ₀ * |laplacian (LeviCivita (S.base.metric t₀)) (S.base.metric t₀) (f t₀) x| +
      τ₀ * q t₀ x + Real.exp (α * f t₀ x) + 1) * Real.exp (2 * α * f t₀ x) ∂ν t₀) ≤
      improvedL2Constant (Module.finrank ℝ E) Y) := by
  have htime : improvedL2TimeConstant (Module.finrank ℝ E) Y ≤
      improvedL2Constant (Module.finrank ℝ E) Y :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hslice : improvedL2SliceConstant (Module.finrank ℝ E) Y ≤
      improvedL2Constant (Module.finrank ℝ E) Y :=
    (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · exact (integral_improved_weighted_energy_source_band_le_log S hS hflow hcarrier hg hK
      ha hr hTb hθ p hα hN).trans (mul_le_mul_of_nonneg_right htime (abs_nonneg _))
  · exact (integral_improved_weighted_energy_at_scale_le S hS hflow hcarrier hg hK
      ha hr hTb p hα hN).trans hslice

end RicciFlow.Bamler.Structure
