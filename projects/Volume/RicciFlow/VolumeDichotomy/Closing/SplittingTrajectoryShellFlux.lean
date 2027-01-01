/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryCapacityFlux

/-! # Spatial cutoff flux from finite shell volume alone

Exact clipping confines the actual gradient to the original shell. No
finite-volume assumption on the outer localization or whole manifold is
needed. The explicit integrability conclusion prevents relying on the
zero convention for a nonintegrable Bochner integral.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Finite measure of the genuine clipping shell gives both integrability
and the linear first-order flux bound on an arbitrary outer localization. -/
theorem splittingTrajectory_capacity_flux_of_finite_shell
    (g : SmoothRiemannianMetric I M) (f χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hrange : ∀ x, χ x ∈ Icc 0 1)
    (hzero : ∀ x, f x ≤ 0 → χ x = 0) (hone : ∀ x, 1 ≤ f x → χ x = 1)
    (ν : Measure M) {K : Set M} (hK : MeasurableSet K)
    (hfin : ν (K ∩ {x | 0 < f x ∧ f x < 1}) < ⊤)
    {A : ℝ} (hgrad : ∀ x, Real.sqrt (normGradSqFun g χ x) ≤ A) :
    IntegrableOn (fun x => Real.sqrt (normGradSqFun g χ x)) K ν ∧
      (∫ x in K, Real.sqrt (normGradSqFun g χ x) ∂ν) ≤
        A * ν.real (K ∩ {x | 0 < f x ∧ f x < 1}) := by
  let S := {x | 0 < f x ∧ f x < 1}
  let N : M → ℝ := fun x => Real.sqrt (normGradSqFun g χ x)
  have hz (x : M) (hx : x ∉ S) : N x = 0 := by
    have hh := splittingTrajectory_capacity_gradient_zero_off_shell
      g f χ hχ hrange hzero hone hx
    change Real.sqrt (g.inner x (gradientFun g χ x) (gradientFun g χ x)) = 0
    rw [hh]
    simp
  have hsupp : Function.support N ⊆ S := by
    intro x hx
    by_contra hn
    exact hx (hz x hn)
  have hN : Continuous N := (normGradSqFun_continuous g hχ).sqrt
  have hi : IntegrableOn N K ν := by
    apply IntegrableOn.of_inter_support hK
    apply IntegrableOn.of_bound
      ((measure_mono (inter_subset_inter_right K hsupp)).trans_lt hfin)
      hN.aestronglyMeasurable A
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hgrad x
  refine ⟨hi, ?_⟩
  have heq : (∫ x in K, N x ∂ν) = ∫ x in K ∩ S, N x ∂ν := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hK inter_subset_left
    intro x hx
    exact hz x (fun h => hx.2 ⟨hx.1, h⟩)
  change (∫ x in K, N x ∂ν) ≤ A * ν.real (K ∩ S)
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const (f := N) (C := A) hfin
    (fun x (_hx : x ∈ K ∩ S) => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hgrad x)
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb)

/-- The same finite-shell result in the original radius variable. -/
theorem splittingTrajectory_radius_flux_of_finite_shell
    (g : SmoothRiemannianMetric I M) (ρ η : M → ℝ)
    (hη : ContMDiff I 𝓘(ℝ) ∞ η) (hrange : ∀ x, η x ∈ Icc 0 1)
    {r C : ℝ} (hr : 0 < r)
    (hzero : ∀ x, ρ x ≤ r → η x = 0) (hone : ∀ x, 2 * r ≤ ρ x → η x = 1)
    (hgrad : ∀ x, Real.sqrt (normGradSqFun g η x) ≤ C / r)
    (ν : Measure M) {K : Set M} (hK : MeasurableSet K)
    (hfin : ν (K ∩ {x | r < ρ x ∧ ρ x < 2 * r}) < ⊤) :
    IntegrableOn (fun x => Real.sqrt (normGradSqFun g η x)) K ν ∧
      (∫ x in K, Real.sqrt (normGradSqFun g η x) ∂ν) ≤
        (C / r) * ν.real (K ∩ {x | r < ρ x ∧ ρ x < 2 * r}) := by
  let f : M → ℝ := fun x => (ρ x - r) / r
  have hz (x : M) (hx : f x ≤ 0) : η x = 0 := by
    apply hzero x
    have hh := (div_le_iff₀ hr).mp hx
    linarith
  have ho (x : M) (hx : 1 ≤ f x) : η x = 1 := by
    apply hone x
    have hh := (le_div_iff₀ hr).mp hx
    linarith
  have hs : {x | 0 < (ρ x - r) / r ∧ (ρ x - r) / r < 1} =
      {x | r < ρ x ∧ ρ x < 2 * r} := by
    ext x
    change (0 < (ρ x - r) / r ∧ (ρ x - r) / r < 1) ↔
      (r < ρ x ∧ ρ x < 2 * r)
    rw [lt_div_iff₀ hr, div_lt_iff₀ hr]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  have hf : ν (K ∩ {x | 0 < f x ∧ f x < 1}) < ⊤ := by
    simpa only [f, hs] using hfin
  simpa only [f, hs] using splittingTrajectory_capacity_flux_of_finite_shell
    g f η hη hrange hz ho ν hK hf hgrad

/-- The codimension-four spatial shell bound pays the linear capacity cost
without any finite-volume premise on the outer localization. -/
theorem splittingTrajectory_radius_capacity_of_finite_shell
    (g : SmoothRiemannianMetric I M) (ρ η : M → ℝ)
    (hη : ContMDiff I 𝓘(ℝ) ∞ η) (hrange : ∀ x, η x ∈ Icc 0 1)
    {r C V : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hzero : ∀ x, ρ x ≤ r → η x = 0) (hone : ∀ x, 2 * r ≤ ρ x → η x = 1)
    (hgrad : ∀ x, Real.sqrt (normGradSqFun g η x) ≤ C / r)
    (ν : Measure M) {K : Set M} (hK : MeasurableSet K)
    (hfin : ν (K ∩ {x | r < ρ x ∧ ρ x < 2 * r}) < ⊤)
    (hvol : ν.real (K ∩ {x | r < ρ x ∧ ρ x < 2 * r}) ≤ V * r * Real.sqrt r) :
    IntegrableOn (fun x => Real.sqrt (normGradSqFun g η x)) K ν ∧
      (∫ x in K, Real.sqrt (normGradSqFun g η x) ∂ν) ≤ C * V * Real.sqrt r := by
  obtain ⟨hi, hb⟩ := splittingTrajectory_radius_flux_of_finite_shell
    g ρ η hη hrange hr hzero hone hgrad ν hK hfin
  refine ⟨hi, hb.trans ?_⟩
  calc
    (C / r) * ν.real (K ∩ {x | r < ρ x ∧ ρ x < 2 * r}) ≤
        (C / r) * (V * r * Real.sqrt r) :=
      mul_le_mul_of_nonneg_left hvol (div_nonneg hC hr.le)
    _ = C * V * Real.sqrt r := by field_simp [hr.ne']

end RicciFlow.VolumeDichotomy.Closing
