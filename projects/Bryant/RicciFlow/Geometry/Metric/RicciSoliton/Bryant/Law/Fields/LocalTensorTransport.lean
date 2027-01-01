/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.PullbackOperator
import DifferentialGeometry.Geometry.Metric.Tensor.IsometryNorm
import DifferentialGeometry.Geometry.Operator.GradientPullback
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens

/-! # Covariant jets and drift Laplacians under a local isometry

A smooth local isometry is a diffeomorphism between open sets near each point.
Transport of all covariant jets across those open sets gives the rough
Laplacian by orthonormal contraction and the drift by one gradient contraction.
-/

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace BryantLaw
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (E₄) M] [IsManifold I₄ ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace (E₄) N] [IsManifold I₄ ∞ N] [T2Space N]
  (g : SmoothRiemannianMetric I₄ M) (h : SmoothRiemannianMetric I₄ N) (F : M → N)
  (hF : IsLocalDiffeomorph I₄ I₄ ∞ F)
  (hmetric : ∀ y (u v : TangentSpace I₄ y), g.inner y u v =
    h.inner (F y) (mfderiv I₄ I₄ F y u) (mfderiv I₄ I₄ F y v))
  {k : ℕ} (A : Tensor0SField (I := I₄) (M := M) ∞ k)
  (B : Tensor0SField (I := I₄) (M := N) ∞ k)
  (hAB : ∀ y v, A y v = B (F y) (fun i => mfderiv I₄ I₄ F y (v i)))

include hF hmetric hAB

/-- An arbitrary covariant jet can be evaluated before or after transport
through the local metric isometry. -/
theorem local_isometry_iterCov (l : ℕ) (x : M) (v : Fin (k + l) → TangentSpace I₄ x) :
    iterCov g k A l x v = iterCov h k B l (F x) (fun i => mfderiv I₄ I₄ F x (v i)) := by
  obtain ⟨e, hx, he⟩ := hF x
  let U : TopologicalSpace.Opens M := ⟨e.source, e.open_source⟩
  have hU : (U : Set M) ⊆ e.source := Subset.rfl
  let V : TopologicalSpace.Opens N := ⟨e '' (U : Set M), image_opens_isOpen e hU⟩
  let D : U ≃ₘ⟮I₄, I₄⟯ V := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo e hU
  have hD (y : U) : (D y).val = F y.val := (he y.property).symm
  have hd (y : U) (u : E₄) :
      mfderiv I₄ I₄ D y u = mfderiv I₄ I₄ F y.val u := by
    have het : F =ᶠ[𝓝 y.val] e := Filter.eventually_of_mem (e.open_source.mem_nhds y.property) he
    have heq := het.mfderiv_eq (I := I₄) (I' := I₄)
    have := DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo e
      (show (U : Set M) ⊆ e.source from Subset.rfl) y u
    exact this.trans (congrArg (fun L : E₄ →L[ℝ] E₄ => L u) heq).symm
  have hmetric' (y : U) (a b : E₄) : g.inner y.val a b =
      h.inner (D y).val (mfderiv I₄ I₄ D y a) (mfderiv I₄ I₄ D y b) := by
    rw [hD, hd, hd]
    exact hmetric y.val a b
  have hAB' (y : U) (v : Fin k → E₄) : A y.val v =
      B (D y).val (fun i => mfderiv I₄ I₄ D y (v i)) := by
    simp_rw [hd]
    rw [hD]
    exact hAB _ v
  have H := Tensor.iter_cov_of_metric_isometry_on_opens g h U V D hmetric' A B hAB' l ⟨x, hx⟩ v
  have H₁ : iterCov g k A l x v = iterCov h k B l (D ⟨x, hx⟩).val
      (fun i => mfderiv I₄ I₄ F x (v i)) :=
    H.trans (congrArg (fun w => iterCov h k B l (D ⟨x, hx⟩).val w)
      (funext fun i => hd ⟨x, hx⟩ (v i)))
  rw [hD ⟨x, hx⟩] at H₁
  exact H₁

/-- The weighted rough Laplacian commutes with an isometric sheet of any
cover, in every covariant rank. -/
theorem local_isometry_weightedRough (p : C^∞⟮I₄, M; ℝ⟯) (q : C^∞⟮I₄, N; ℝ⟯)
    (hp : ∀ x, p x = q (F x)) (x : M) (v : Fin k → TangentSpace I₄ x) :
    weightedRoughLaplacian0S g p A x v =
      weightedRoughLaplacian0S h q B (F x) (fun i => mfderiv I₄ I₄ F x (v i)) := by
  let D := (hF x).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let c := b.map D.toLinearEquiv
  have hc' (i) : c i = mfderiv I₄ I₄ F x (b i) := by
    change D (b i) = _
    exact congrArg (fun L : E₄ →L[ℝ] E₄ => L (b i))
      ((hF x).mfderivToContinuousLinearEquiv_coe (by simp))
  have hc (i j) : h.inner (F x) (c i) (c j) = if i = j then 1 else 0 := by
    rw [hc', hc', ← hmetric]
    exact hb i j
  have hg : mfderiv I₄ I₄ F x (gradFun g p x) = gradFun h q (F x) := by
    have heq : (p : M → ℝ) = q ∘ F := funext hp
    rw [heq]
    exact mfderiv_gradientFun_eq_of_pullback_inner g h F x ((hF x).mdifferentiableAt (by simp))
      (hmetric x) D.surjective q (q.contMDiff.mdifferentiable (by simp) _)
  change (roughLap0STensor g (iterCov g k A 2 x) -
    tensor0SCurry (I := I₄) k x (iterCov g k A 1 x) (gradFun g p x)) v =
    (roughLap0STensor h (iterCov h k B 2 (F x)) -
      tensor0SCurry (I := I₄) k (F x) (iterCov h k B 1 (F x)) (gradFun h q (F x))) _
  change roughLap0STensor g (iterCov g k A 2 x) v -
    (tensor0SCurry (I := I₄) k x (iterCov g k A 1 x) (gradFun g p x)) v =
    roughLap0STensor h (iterCov h k B 2 (F x)) _ -
      (tensor0SCurry (I := I₄) k (F x) (iterCov h k B 1 (F x)) (gradFun h q (F x))) _
  simp only [tensor0S_curry_apply_cons]
  rw [rough_tensor_trace_in_basis g b hb, rough_tensor_trace_in_basis h c hc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply (local_isometry_iterCov g h F hF hmetric A B hAB 2 x _).trans
    apply congrArg (fun w => iterCov h k B 2 (F x) w)
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (hc' i).symm
    refine Fin.cases ?_ (fun _ => ?_) j
    · exact (hc' i).symm
    rfl
  · apply (local_isometry_iterCov g h F hF hmetric A B hAB 1 x _).trans
    apply congrArg (fun w => iterCov h k B 1 (F x) w)
    funext j
    exact Fin.cases hg (fun _ => rfl) j

end BryantLaw
