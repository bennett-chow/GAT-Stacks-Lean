/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDyadicWindow

/-! # Entropy on the completed pole space -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- Fixed positive gap, fixed physical volume, prescribed representatives. -/
def nativePoleEntropyContract : Prop :=
  ∀ {U : Type*} [TopologicalSpace U] [MeasurableSpace U] (μ : Measure U) [IsFiniteMeasure μ]
    {Y X : Type*} [MetricSpace X] (i : Y → X) (K q : ℝ)
    (P : Y → (U →ᵇ ℝ) → ℝ) (k : X → Lp ℝ 2 μ) (ρ : X → U → ℝ),
    0 < q → nativeHeatRowFamily μ i K q P k →
    (∀ z, ρ z =ᵐ[μ] k z) → (∀ z x, 0 < ρ z x) →
    Continuous (fun z => ∫ x, Real.log (ρ z x) ∂nativeRowMeasure μ (k z))

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

private lemma pole_modulus (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc 0 K, ∀ z ∈ Icc 0 K,
      |y * Real.log y - z * Real.log z| ≤ ε + C * |y - z| := by
  have hc := isCompact_Icc (a := 0) (b := K)
  obtain ⟨M, hm⟩ := hc.exists_bound_of_continuousOn Real.continuous_mul_log.continuousOn
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous Real.continuous_mul_log.continuousOn) ε hε
  refine ⟨2 * |M| / δ, by positivity, fun y hy z hz => ?_⟩
  rcases lt_or_ge (dist y z) δ with h | h
  · have h₁ := hu y hy z hz h
    rw [Real.dist_eq] at h₁
    exact h₁.le.trans (le_add_of_nonneg_right (by positivity))
  · rw [Real.dist_eq] at h
    have h₂ : 2 * |M| ≤ 2 * |M| / δ * |y - z| :=
      (div_mul_cancel₀ (2 * |M|) hd.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left h (by positivity))
    have hy' := hm y hy
    have hz' := hm z hz
    rw [Real.norm_eq_abs] at hy' hz'
    linarith only [hy', hz', h₂, hε, le_abs_self M,
      abs_sub (y * Real.log y) (z * Real.log z)]

/-- The density cap and the physical L¹ row estimate are used only at fixed gap. -/
theorem native_pole_entropy : nativePoleEntropyContract := by
  intro U _ _ μ _ Y X _ i K q P k ρ hq hk he hp
  let f := fun y : ℝ => y * Real.log y
  let H := fun z => ∫ x, f (k z x) ∂μ
  have heq : (fun z => ∫ x, Real.log (ρ z x) ∂nativeRowMeasure μ (k z)) = H := by
    funext z
    rw [(fisher_reweight μ (k z) (he z) (hp z) _).2]
    exact integral_congr_ae ((he z).mono fun x hx => congrArg f hx)
  have hi (z) : Integrable (fun x => f (k z x)) μ := by
    obtain ⟨M, hm⟩ := (isCompact_Icc (a := 0) (b := K)).exists_bound_of_continuousOn
      Real.continuous_mul_log.continuousOn
    refine (integrable_const M).mono'
      (Real.continuous_mul_log.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [(hk.1 z).1] with x hx using hm _ hx
  have hk' (z) : Integrable (⇑(k z)) μ := (Lp.memLp _).integrable (by norm_num)
  rw [heq, continuous_iff_continuousAt]
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let V := μ.real univ
  have hV : 0 ≤ V := measureReal_nonneg
  let δ := ε / (V + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C, hC, hb⟩ := pole_modulus K hd
  have hlt : V * δ < ε := by
    have hh : (V + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith only [hh, hd]
  have hlim : Tendsto (fun y => V * δ + C * (dist y z / Real.sqrt (2 * q))) (𝓝 z)
      (𝓝 (V * δ)) := by
    simpa only [dist_self, zero_div, mul_zero, add_zero] using
      (Continuous.tendsto (f := fun y => V * δ + C * (dist y z / Real.sqrt (2 * q)))
        (by fun_prop) z)
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with y hy
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  unfold H
  rw [← integral_sub (hi y) (hi z)]
  have hij : Integrable (fun x => |k y x - k z x|) μ := ((hk' y).sub (hk' z)).abs
  have hg : Integrable (fun x => δ + C * |k y x - k z x|) μ :=
    (integrable_const δ).add (hij.const_mul C)
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le hg ?_) _
  · filter_upwards [(hk.1 y).1, (hk.1 z).1] with x h₁ h₂
    rw [Real.norm_eq_abs]
    exact hb _ h₁ _ h₂
  · rw [integral_add (integrable_const _) (hij.const_mul _), integral_const,
      smul_eq_mul, integral_const_mul]
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hk.2.2 y z).1 hC)) hy

end DifferentialGeometry.PDE.RicciFlow
end
