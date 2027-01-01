/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.RadialDerivative
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # Stability on a moving end coordinate domain

The stationary equation passes to any local diffeomorphic pullback, including
an open chart in the regular set of an orbifold. It also passes through constant
metric and tensor rescalings. Thus its Lie derivative formulation is available
before passage to the cylindrical limit.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [CompleteSpace F] [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [J.Boundaryless] [T2Space N]
local notation "ST" => Tensor0SField (I := I) (M := M) (n := ∞)
local notation "TT" => Tensor0SField (I := J) (M := N) (n := ∞)

theorem stability_of_generator_derivative (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    (A : ST 2) (h : ∀ x {n : ℕ} (b : Module.Basis (Fin n) ℝ (TangentSpace I x)),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) → ∀ u v,
      covStep g 2 A x (Fin.cons (gradFun g p x) (vec2 (I := I) u v)) =
        roughCurvatureHeat g A b u v) : SteadyStabilityEquation g p A := by
  intro x n b hb u v
  have he := h x b hb u v
  rw [roughCurvatureHeat_eq, zero_drift_roughLaplacian] at he
  change (roughLap0STensor g (covStep g 3 (covStep g 2 A) x) -
    tensor0SCurry (I := I) 2 x (covStep g 2 A x) (gradFun g p x)) _ = _
  rw [Tensor0SSpace.sub_apply, tensor0S_curry_apply_cons]
  linarith only [he]

theorem steadyStability_scaled (g : SmoothRiemannianMetric I M) (p : C^∞⟮I, M; ℝ⟯)
    (A : ST 2) (hA : SteadyStabilityEquation g p A) {c : ℝ} (hc : 0 < c) (m : ℝ) :
    SteadyStabilityEquation (scaleMetric c hc g) p (m • A) := by
  apply stability_of_generator_derivative
  intro x n b hb u v
  let e := unscaledFrame b c hc
  have he := orthonormal_unscaledFrame g hc b hb
  have hbase : covStep g 2 A x (Fin.cons (gradFun g p x) (vec2 (I := I) u v)) =
      roughCurvatureHeat g A e u v := by
    rw [roughCurvatureHeat_eq]
    exact SteadyStabilityEquation.generator_derivative hA x e he u v
  change iterCov (scaleMetric c hc g) 2 (m • A) 1 x _ = _
  rw [Tensor.iterCov_scaleMetric, Tensor.iterCov_smul, roughCurvatureHeat_scaled]
  have hgrad : gradFun (scaleMetric c hc g) p x = c⁻¹ • gradFun g p x :=
    gradientFun_scale c hc g p x
  change m * covStep g 2 A x (Fin.cons (gradFun (scaleMetric c hc g) p x) (vec2 (I := I) u v)) = _
  rw [hgrad, ← tensor0S_curry_apply_cons, map_smul]
  change m * (c⁻¹ * (tensor0SCurry 2 x (covStep g 2 A x) (gradFun g p x)
    (vec2 (I := I) u v))) = _
  rw [tensor0S_curry_apply_cons, hbase]
  ring

omit [J.Boundaryless] in
/-- Pullback of the stationary tensor equation through a local diffeomorphism.
The source may be an arbitrary coordinate neighborhood. -/
theorem steadyStability_localPull (g : SmoothRiemannianMetric J N) (p : C^∞⟮J, N; ℝ⟯)
    (Φ : M → N) (hΦ : IsLocalDiffeomorph I J ∞ Φ) (A : ST 2) (B : TT 2)
    (hAB : ∀ x v, A x v = B (Φ x) (fun i => mfderiv I J Φ x (v i)))
    (hB : SteadyStabilityEquation g p B) :
    SteadyStabilityEquation (localPullMetric g Φ hΦ) (p.comp ⟨Φ, hΦ.contMDiff⟩) A := by
  let G := localPullMetric g Φ hΦ
  let q := p.comp ⟨Φ, hΦ.contMDiff⟩
  apply stability_of_generator_derivative
  intro x n b hb u v
  let d := mfderiv I J Φ x
  let e := hΦ.mfderivToContinuousLinearEquiv (by simp) x
  have hed : e.toContinuousLinearMap = d := hΦ.mfderivToContinuousLinearEquiv_coe (by simp) x
  let b' := b.map e.toLinearEquiv
  have he (j) : b' j = d (b j) := congrArg (fun L : TangentSpace I x →L[ℝ] _ => L (b j)) hed
  have hb' (i j) : g.inner (Φ x) (b' i) (b' j) = if i = j then 1 else 0 := by
    rw [he, he]
    exact hb i j
  have hgrad : d (gradFun G q x) = gradFun g p (Φ x) := by
    rw [← hed]
    change e (gradientFun G (p ∘ Φ) x) = _
    rw [gradientFun_localPull g Φ hΦ p x (p.contMDiff.mdifferentiableAt (by simp))]
    exact e.apply_symm_apply _
  have hmap (w z : TangentSpace I x) : (fun i => d (vec2 (I := I) w z i)) =
      vec2 (I := J) (d w) (d z) := by
    funext i
    fin_cases i <;> rfl
  have hcov : covStep G 2 A x (Fin.cons (gradFun G q x) (vec2 (I := I) u v)) =
      covStep g 2 B (Φ x) (Fin.cons (gradFun g p (Φ x)) (vec2 (I := J) (d u) (d v))) := by
    apply (Tensor.iter_cov_localPullMetric g Φ hΦ A B hAB 1 x _).trans
    apply congrArg (covStep g 2 B (Φ x))
    funext i
    refine Fin.cases hgrad (fun j => ?_) i
    exact congrFun (hmap u v) j
  change covStep G 2 A x (Fin.cons (gradFun G q x) (vec2 (I := I) u v)) = _
  rw [hcov, SteadyStabilityEquation.generator_derivative hB (Φ x) b' hb',
    roughCurvatureHeat_eq, zero_drift_roughLaplacian, zero_drift_roughLaplacian,
    rough_tensor_trace_in_basis G b hb, rough_tensor_trace_in_basis g b' hb']
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    symm
    apply (Tensor.iter_cov_localPullMetric g Φ hΦ A B hAB 2 x _).trans
    apply congrArg (fun vs => iterCov g 2 B 2 (Φ x) vs)
    funext a
    fin_cases a <;> first | exact (he i).symm | rfl
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hAB, metricRm04StandardAt_localPullMetric, he, he]
    exact congrArg (fun vs => _ * B (Φ x) vs) (hmap (b i) (b j)).symm

end BryantLaw
