/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityRicciHessian

/-! # The integrated Ricci--Hessian soliton identity -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weighted Ricci--Hessian contraction can be replaced exactly by
the tensor soliton defect on the gradient pair and the scalar soliton
error. The anchor is arbitrary and no mass normalization is used. -/
theorem integral_density_ricci_hessian_soliton_identity
    (g : SmoothRiemannianMetric I M) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) (W : ℝ) :
    let f := perelmanPotential n τ u
    let D := fun x => metricRicciAt g x + hessTensorAt g f x - (1 / (2 * τ)) • metricTensor0S g x
    (∫ x, u x * (2 * τ * inner0S g x 2 (metricRicciAt g x) (hessTensorAt g f x) -
      2 * τ * D x (vec2 (gradientFun g f x) (gradientFun g f x)) +
      (-τ * (normGradSqFun g f x + metricScalarAt g x) + f x - W) *
        (laplacian (LeviCivita g) g f x - normGradSqFun g f x))
      ∂riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential n τ u
  let q := normGradSqFun g f
  let L := laplacian (LeviCivita g) g f
  let z := fun x => L x - q x
  let R := metricScalarAt g
  let H := fun x => inner0S g x 2 (metricRicciAt g x) (hessTensorAt g f x) -
    metricRicciAt g x (vec2 (gradientFun g f x) (gradientFun g f x)) -
    (1 / 2 : ℝ) * R x * z x
  let Q := fun x => q x * z x + g.inner x (gradientFun g q x) (gradientFun g f x)
  let F := fun x => f x * z x + q x
  have hf := perelmanPotential_contMDiff n hτ hu hpos
  have hq := normGradSqFun_contMDiff g hf
  have hL := contMDiff_laplacian_leviCivita g hf
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := hL.sub hq
  have hQ : Continuous Q := ((hq.mul hz).add
    (contMDiff_g_inner_of_smooth_sections g (gradG g ⟨q, hq⟩) (gradG g ⟨f, hf⟩))).continuous
  have hF : Continuous F := ((hf.mul hz).add hq).continuous
  have hH : Continuous H := by
    have hd := divergence_g_contMDiff g (ricDriftVec g hf)
    have ha := tangentSectionAction_contMDiff (ricDriftVec g hf) hf
    apply (hd.sub ha).continuous.congr
    intro x
    rw [ricDriftDiv g hf x, ricDriftAct g hf x, hessianSec_eq_hessTensorAt]
    rw [← laplacian_levi_eq g hf]
    dsimp only [H, R, z, L, q, inner02, normGradSqFun]
    change inner0S g x 2 (metricRicciAt g x) (hessTensorAt g f x) -
      1 / 2 * metricScalarAt g x * laplacian (LeviCivita g) g f x -
      (metricRicciAt g x (vec2 (gradientFun g f x) (gradientFun g f x)) -
        1 / 2 * metricScalarAt g x * g.inner x (gradientFun g f x) (gradientFun g f x)) = _
    simp only [gradient_eq_gradFun]
    ring
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable (fun x => u x * v x) μ :=
    (hu.continuous.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHi := hi hH
  have hQi := hi hQ
  have hFi := hi hF
  have hzi := hi hz.continuous
  have hH0 : (∫ x, u x * H x ∂μ) = 0 := integral_density_ricci_hessian_identity g n hτ hu hpos
  have hQ0 : (∫ x, u x * Q x ∂μ) = 0 := integral_density_test_drift_identity g n hτ hu hpos hq
  have hF0 : (∫ x, u x * F x ∂μ) = 0 := integral_density_test_drift_identity g n hτ hu hpos hf
  have hz0 : (∫ x, u x * z x ∂μ) = 0 := by
    have hh := integral_density_test_drift_identity g n hτ hu hpos (contMDiff_const (c := (1 : ℝ)))
    simpa only [gradientFun_const, map_zero, zero_apply, one_mul, add_zero] using hh
  have he : (∫ x, 2 * τ * (u x * H x) - τ * (u x * Q x) + u x * F x - W * (u x * z x) ∂μ) = 0 := by
    erw [integral_sub (((hHi.const_mul (2 * τ)).sub (hQi.const_mul τ)).add hFi) (hzi.const_mul W),
      integral_add ((hHi.const_mul (2 * τ)).sub (hQi.const_mul τ)) hFi,
      integral_sub (hHi.const_mul (2 * τ)) (hQi.const_mul τ),
      integral_const_mul, integral_const_mul, integral_const_mul, hH0, hQ0, hF0, hz0]
    ring
  convert he using 1
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [H, Q, F, z, L, R]
  rw [inner_gradient_normGradSq_eq_two_hess g hf x]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
    hessTensorAt_apply, metricTensor0S_apply]
  change u x * (2 * τ * inner0S g x 2 (metricRicciAt g x) (hessTensorAt g f x) -
    2 * τ * (metricRicciAt g x (vec2 (gradientFun g f x) (gradientFun g f x)) +
      hessFun g f x (gradientFun g f x) (gradientFun g f x) -
      (1 / (2 * τ)) * q x) +
      (-τ * (q x + metricScalarAt g x) + f x - W) * (laplacian (LeviCivita g) g f x - q x)) = _
  field_simp [hτ.ne']
  ring

end DifferentialGeometry.PDE.RicciFlow.Entropy
