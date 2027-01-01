/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Curvature.RicciFlatThree
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciNaturalityCross

/-! Flatness of an actual Ricci-flat three-manifold times a line. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A Ricci-flat product of a three-manifold and a Euclidean line is flat. -/
theorem metricRm04At_prod_real_eq_zero_of_ricciTensor_eq_zero
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (hRic : ∀ x : M × ℝ, ∀ v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x,
      ricciTensor (g.prod (euclideanMetric (E := ℝ))) x v w = 0) (x : M × ℝ) :
    metricRm04At (g.prod (euclideanMetric (E := ℝ))) x = 0 := by
  have hRicg (y : M) (v w : TangentSpace I y) : ricciTensor g y v w = 0 := by
    have hh := hRic (y, 0) (v, 0) (w, 0)
    rw [ricciTensor_productMetric g (euclideanMetric (E := ℝ)) (y, 0) (v, 0) (w, 0)] at hh
    have hz : ricciTensor (euclideanMetric (E := ℝ)) (0 : ℝ) 0 0 = 0 := by
      change ricciTensorBilin (euclideanMetric (E := ℝ)) (0 : ℝ) 0 0 = 0
      simp only [map_zero]
    change ricciTensor g y v w + ricciTensor (euclideanMetric (E := ℝ)) (0 : ℝ) 0 0 = 0 at hh
    rw [hz, add_zero] at hh
    exact hh
  ext v
  rw [metricRm04At_productMetric_apply,
    metricRm04At_eq_zero_of_ricciTensor_eq_zero_finrank_three g hdim x.1 (hRicg x.1),
    metricRm04At_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ)) (by simp) x.2]
  change (0 : ℝ) + 0 = 0
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

omit [I.Boundaryless] [J.Boundaryless] in
/-- Flatness transports through the actual derivative of a smooth metric isometry,
including a change of manifold model. -/
theorem metricRm04At_eq_zero_of_pullbackCross_eq_zero
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (hflat : ∀ x, metricRm04At (Diffeomorph.pullbackMetricCross g Φ) x = 0) (y : N) :
    metricRm04At g y = 0 := by
  obtain ⟨x, rfl⟩ := Φ.surjective y
  let dΦ := Diffeomorph.mfderivToContinuousLinearEquiv Φ (by simp) x
  have hd (v : TangentSpace I x) : dΦ v = mfderiv I J (Φ : M → N) x v := by
    exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace J (Φ x) => L v)
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ) (x := x) (by simp))
  ext v
  have hv : v = vec4 (I := J) (v 0) (v 1) (v 2) (v 3) := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  change metricRm04StandardAt g (Φ x) (v 0) (v 1) (v 2) (v 3) = 0
  have hh := metricRm04Standard_pullbackCross g Φ x
    (dΦ.symm (v 0)) (dΦ.symm (v 1)) (dΦ.symm (v 2)) (dΦ.symm (v 3))
  rw [metricRm04StandardAt_apply, hflat x] at hh
  simpa only [← hd, ContinuousLinearEquiv.apply_symm_apply, zero_apply] using hh.symm

end DifferentialGeometry.Geometry.Curvature
