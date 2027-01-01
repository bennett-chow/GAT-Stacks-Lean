/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Product
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Parallel curvature on a round surface times a flat plane

This module proves model geometry, not the geometric compactness and
classification argument identifying a rank-one limit with that model.
-/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

section SpaceForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

set_option maxHeartbeats 1600000 in
-- Smooth slot expansion elaborates many dependent tensor and connection arguments.
set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
/-- Constant space-form curvature is parallel, by metric compatibility. -/
theorem covStep_curvature_eq_zero_of_space_form
    (g : SmoothRiemannianMetric I M) (K : ℝ)
    (hRm : ∀ (x : M) (v : Fin 4 → TangentSpace I x),
      metricRm04 g x v = K * (g.inner x (v 1) (v 2) * g.inner x (v 0) (v 3) -
        g.inner x (v 0) (v 2) * g.inner x (v 1) (v 3))) :
    covStep g 4 (metricRm04 g) = 0 := by
  classical
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 5 x
  intro slots
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (slots 0)
  choose V hV using fun i : Fin 4 => ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (slots i.succ)
  have hslots : slots = Fin.cons (X x) (fun i => V i x) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hX.symm
    · exact (hV j).symm
  change covStep g 4 (metricRm04 g) x slots = 0
  rw [hslots, covStep_eval_smooth_slots]
  have hinner (i j : Fin 4) : MDifferentiableAt I 𝓘(ℝ)
      (fun y => g.inner y (V i y) (V j y)) x := by
    have hh := (tensor0SField_eval_smooth_slots_contMDiffAt
      (I := I) (metricTensorField g) ![V i, V j] x).mdifferentiableAt (by simp)
    simpa only [metricTensorField_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hh
  have hmc (i j : Fin 4) :
      mvfderiv I (fun y => g.inner y (V i y) (V j y)) x (X x) =
      g.inner x ((LeviCivita g) (V i) x (X x)) (V j x) +
        g.inner x (V i x) ((LeviCivita g) (V j) x (X x)) := by
    exact IsMetricCompatible.mvfderiv_inner
      (leviCivitaConnectionOfMetric_isMetricCompatible g) (X x)
      ((V i).contMDiff.mdifferentiableAt (by simp))
      ((V j).contMDiff.mdifferentiableAt (by simp))
  have hfun : (fun y => metricRm04 g y (fun i => V i y)) =
      (fun y => K * (g.inner y (V 1 y) (V 2 y) * g.inner y (V 0 y) (V 3 y) -
        g.inner y (V 0 y) (V 2 y) * g.inner y (V 1 y) (V 3 y))) :=
    funext fun y => hRm y _
  rw [hfun]
  have hd := mvfderiv_const_mul_apply K (X x)
    (((hinner 1 2).mul (hinner 0 3)).sub ((hinner 0 2).mul (hinner 1 3)))
  simp only [Pi.mul_apply, Pi.sub_apply] at hd
  rw [hd]
  rw [_root_.mvfderiv_sub ((hinner 1 2).mul (hinner 0 3))
    ((hinner 0 2).mul (hinner 1 3))]
  simp only [sub_apply]
  simp only [Pi.mul_def]
  rw [Operator.mvfderiv_mul (X x) (hinner 1 2) (hinner 0 3),
    Operator.mvfderiv_mul (X x) (hinner 0 2) (hinner 1 3)]
  simp_rw [hmc, hRm]
  simp [Fin.sum_univ_succ, Function.update, LeviCivita]
  ring

omit [I.Boundaryless] in
/-- Every positive curvature derivative vanishes for a constant-curvature metric. -/
theorem curvCovDeriv_eq_zero_of_space_form
    (g : SmoothRiemannianMetric I M) (K : ℝ)
    (hRm : ∀ (x : M) (v : Fin 4 → TangentSpace I x),
      metricRm04 g x v = K * (g.inner x (v 1) (v 2) * g.inner x (v 0) (v 3) -
        g.inner x (v 0) (v 2) * g.inner x (v 1) (v 3))) (j : ℕ) :
    curvCovDeriv g (j + 1) = 0 := by
  induction j with
  | zero =>
      rw [curvCovDeriv_succ, curvStep_eq_covStep]
      exact covStep_curvature_eq_zero_of_space_form g K hRm
  | succ j ih => rw [curvCovDeriv_succ, ih, curvStep_eq_covStep, covStep_zero]

end SpaceForm

section RoundModel

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

/-- A concrete unit round two-sphere with two flat line factors. -/
def roundFlatMetric (g₁ g₂ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) :=
  ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).prod g₁).prod g₂

/-- All positive curvature derivatives of the genuine round two-sphere vanish. -/
theorem curvCovDeriv_round_eq_zero (j : ℕ) :
    curvCovDeriv (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) (j + 1) = 0 := by
  apply curvCovDeriv_eq_zero_of_space_form _ 1
  intro x v
  have hh := metricRm_of_sec (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) x 1
    (fun A B => by simpa only [one_mul] using roundMetric_sec_value x A B)
    (v 0) (v 1) (v 2) (v 3)
  have hv : vec4 (v 0) (v 1) (v 2) (v 3) = v := by
    ext i
    fin_cases i <;> rfl
  simpa only [metricRm04_apply, metricRm04StandardAt, tensor04StandardAt, hv] using hh

set_option backward.isDefEq.respectTransparency false in
/-- The genuine covariant curvature tensors vanish in every positive order on the model. -/
theorem curvCovDeriv_roundFlatMetric_eq_zero
    (g₁ g₂ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) (j : ℕ) :
    curvCovDeriv (roundFlatMetric g₁ g₂) (j + 1) = 0 := by
  apply DFunLike.ext
  rintro ⟨⟨y, a⟩, b⟩
  apply tensor0SSpace_ext
  intro v
  rw [roundFlatMetric, curvCovDeriv_prod_horizontal, curvCovDeriv_prod_horizontal,
    curvCovDeriv_round_eq_zero]
  rfl

/-- The round surface times a flat plane has zero curvature derivatives in every positive order. -/
theorem curvDerivNorm_roundFlatMetric_eq_zero
    (g₁ g₂ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) (j : ℕ)
    (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × ℝ) :
    curvDerivNorm (j + 1) (roundFlatMetric g₁ g₂) x = 0 := by
  rcases x with ⟨⟨y, a⟩, b⟩
  rw [roundFlatMetric, curvDerivNorm_prod_real, curvDerivNorm_prod_real]
  unfold curvDerivNorm curvDerivNormSq
  rw [curvCovDeriv_round_eq_zero]
  change √(normSq0S _ y (j + 1 + 4) 0) = 0
  rw [(normSq0S_eq_zero_iff _ y _ 0).mpr rfl, Real.sqrt_zero]

/-- Positive homotheties preserve the vanishing of every positive derivative. -/
theorem curvDerivNorm_scaled_roundFlatMetric_eq_zero
    (g₁ g₂ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) (c : ℝ) (hc : 0 < c)
    (j : ℕ) (x : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × ℝ) :
    curvDerivNorm (j + 1) (scaleMetric c hc (roundFlatMetric g₁ g₂)) x = 0 := by
  rw [curvDerivNorm_scaleMetric, curvDerivNorm_roundFlatMetric_eq_zero, zero_div]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- A local isometric realization of the scaled round-flat product has zero positive jets.
The source may itself be an open chart, so this is a local geometric statement. -/
theorem curvDerivNorm_local_roundFlat_eq_zero
    (g₁ g₂ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) (c : ℝ) (hc : 0 < c)
    (φ : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) × ℝ)
    (hφ : IsLocalDiffeomorph I ((𝓡 2).prod 𝓘(ℝ, ℝ) |>.prod 𝓘(ℝ, ℝ)) ∞ φ)
    (j : ℕ) (x : M) :
    curvDerivNorm (j + 1)
      (localPullMetric (scaleMetric c hc (roundFlatMetric g₁ g₂)) φ hφ) x = 0 := by
  rw [curvDerivNorm_localPullMetric, curvDerivNorm_scaled_roundFlatMetric_eq_zero]

end RoundModel
end RicciFlow.VolumeDichotomy
