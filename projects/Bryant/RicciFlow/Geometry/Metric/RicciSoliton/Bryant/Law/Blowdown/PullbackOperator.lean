/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.SteadyOperator
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CylinderCovariant
import DifferentialGeometry.Geometry.Curvature.RicciPullback
import DifferentialGeometry.Geometry.Metric.Tensor.Pullback

/-! # Diffeomorphism naturality of the Lichnerowicz operator

The same formula applies to a canonical-flow diffeomorphism and to a
diffeomorphism of open subsets used as a geometric convergence map.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [CompleteSpace F] [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [J.Boundaryless] [T2Space N]
local notation "ST" => Tensor0SField (I := I) (M := M) (n := ∞)
local notation "TT" => Tensor0SField (I := J) (M := N) (n := ∞)

/-- The frame at the image point obtained by transport of a tangent basis. -/
def imageFrame {ι : Type*} (Φ : M ≃ₘ⟮I, J⟯ N) {x : M} (b : Module.Basis ι ℝ (TangentSpace I x)) :
    Module.Basis ι ℝ (TangentSpace J (Φ x)) :=
  b.map (Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x).toLinearEquiv

omit [FiniteDimensional ℝ E] [CompleteSpace E] [FiniteDimensional ℝ F] [CompleteSpace F]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [IsManifold J ∞ N] [J.Boundaryless] [T2Space N] in
@[simp] theorem imageFrame_apply {ι : Type*} (Φ : M ≃ₘ⟮I, J⟯ N) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (i : ι) :
    imageFrame Φ b i = mfderiv I J Φ x (b i) :=
  congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace J (Φ x) => L (b i))
    (Φ.mfderivToContinuousLinearEquiv_coe (by decide))

omit [CompleteSpace E] [FiniteDimensional ℝ F] [CompleteSpace F]
  [I.Boundaryless] [J.Boundaryless] [T2Space N] in
theorem orthonormal_imageFrame {ι : Type*} [DecidableEq ι]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, (Diffeomorph.pullbackMetricCross g Φ).inner x (b i) (b j) =
      if i = j then 1 else 0) (i j : ι) :
    g.inner (Φ x) (imageFrame Φ b i) (imageFrame Φ b j) = if i = j then 1 else 0 := by
  rw [imageFrame_apply, imageFrame_apply, ← Diffeomorph.pullbackMetricCross_inner]
  exact hb i j

omit [I.Boundaryless] [J.Boundaryless] in
/-- The zero-drift covariant rough Laplacian commutes with diffeomorphisms,
including diffeomorphisms between different manifolds. -/
theorem pullback_rough_laplacian (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    {k : ℕ} (A : ST k) (B : TT k)
    (hAB : ∀ x v, A x v = B (Φ x) (fun i => mfderiv I J Φ x (v i)))
    (x : M) (v : Fin k → TangentSpace I x) :
    weightedRoughLaplacian0S (Diffeomorph.pullbackMetricCross g Φ) 0 A x v =
      weightedRoughLaplacian0S g 0 B (Φ x) (fun i => mfderiv I J Φ x (v i)) := by
  let G := Diffeomorph.pullbackMetricCross g Φ
  obtain ⟨b,hb⟩ := Tensor0SBundle.exists_orthonormal_basis G x
  let c := imageFrame Φ b
  have hc := orthonormal_imageFrame g Φ b hb
  rw [zero_drift_roughLaplacian, zero_drift_roughLaplacian, rough_tensor_trace_in_basis G b hb,
    rough_tensor_trace_in_basis g c hc]
  apply Finset.sum_congr rfl
  intro i _
  have hder := Tensor.iter_cov_pullback g Φ A B hAB 2 x (Fin.cons (b i) (Fin.cons (b i) v))
  apply hder.trans
  apply congrArg (fun u => iterCov g k B 2 (Φ x) u)
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (imageFrame_apply Φ b i).symm
  refine Fin.cases ?_ (fun _ => ?_) j
  · exact (imageFrame_apply Φ b i).symm
  rfl

/-- The full Lichnerowicz Laplacian commutes with pullback, including both
Ricci actions in its curvature reaction. -/
theorem pullback_frameLichnerowicz (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (A : ST 2) (B : TT 2) (hAB : ∀ x v, A x v = B (Φ x) (fun i => mfderiv I J Φ x (v i)))
    (x : M) {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (v w : TangentSpace I x) :
    frameLichnerowicz (Diffeomorph.pullbackMetricCross g Φ) A b v w =
      frameLichnerowicz g B (imageFrame Φ b) (mfderiv I J Φ x v) (mfderiv I J Φ x w) := by
  let d := mfderiv I J Φ x
  have hvec (u z : TangentSpace I x) :
      (fun i => d (vec2 (I := I) u z i)) = vec2 (I := J) (d u) (d z) := by
    funext i
    fin_cases i <;> rfl
  have hv (u z : TangentSpace I x) :
      A x (vec2 (I := I) u z) = B (Φ x) (vec2 (I := J) (d u) (d z)) := by
    rw [hAB]
    exact congrArg (B (Φ x)) (hvec u z)
  have hr (u) : d (ricciSharp (Diffeomorph.pullbackMetricCross g Φ) x u) =
      ricciSharp g (Φ x) (d u) := ricciSharp_pullbackMetricCross g Φ x u
  unfold frameLichnerowicz
  rw [pullback_rough_laplacian g Φ A B hAB]
  simp only [imageFrame_apply, metricRm04Standard_pullbackCross, hv, hr]
  rw [show (fun i => mfderiv I J Φ x (vec2 (I := I) v w i)) = _ from hvec v w]

end BryantLaw
