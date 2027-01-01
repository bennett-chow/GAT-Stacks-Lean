import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothCoefficients.Connection
import RicciFlow.CheegerNaber2015.Splitting.Euclidean
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-! Realize the smooth limiting Euclidean parameters as a local pullback metric. -/
noncomputable section
open Set Manifold Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {n : ℕ} {a r : ℝ} {G : C(coordinateBall n r, MetricCoefficients n)}

set_option backward.isDefEq.respectTransparency false in
theorem exists_flat_projection_metric (har : a ≤ r)
    (he : Euc n → Euc n) (hsm : ContDiffOn ℝ ∞ he (ball 0 a))
    (hD : ∀ z (hz : z ∈ ball 0 a) (v w : Euc n),
      ⟪fderiv ℝ he z v, fderiv ℝ he z w⟫ = G ⟨z, ball_subset_ball har hz⟩ v w)
    (hpos : ∀ z v, v ≠ 0 → 0 < G z v v) :
    ∃ q : SmoothRiemannianMetric (𝓡 n) (coordinateBall n a), IsCoefficientMetric G har q ∧
      (∀ i j, ∀ z : coordinateBall n a, q.inner z
        (gradFun q (fun x : coordinateBall n a => he x.val i) z)
        (gradFun q (fun x : coordinateBall n a => he x.val j) z) =
          (if i = j then 1 else 0)) ∧
      ∀ j, ∀ z : coordinateBall n a, ∀ v w, hessFun q
        (fun x : coordinateBall n a => he x.val j) z v w = 0 := by
  let e : coordinateBall n a → Euc n := fun x => he x.val
  have hes : ContMDiff (𝓡 n) (𝓡 n) ∞ e := by
    intro x
    exact contMDiffAt_subtype_iff.mpr (hsm.contDiffAt (isOpen_ball.mem_nhds x.property)).contMDiffAt
  have hed (x : coordinateBall n a) (v : Euc n) :
      mfderiv (𝓡 n) (𝓡 n) e x v = fderiv ℝ he x.val v := by
    have h := mfderiv_comp_apply x
      ((hsm.contDiffAt (isOpen_ball.mem_nhds x.property)).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 n) (U := coordinateBall n a) (n := ∞))
        |>.mdifferentiableAt (by simp)) v
    rw [mfderiv_subtype_val_apply (I := 𝓡 n) (coordinateBall n a), mfderiv_eq_fderiv] at h
    exact h
  have heL : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e := by
    intro x
    let B := mfderiv (𝓡 n) (𝓡 n) e x
    have hi : Function.Injective B := by
      intro v w hv
      apply sub_eq_zero.mp
      by_contra hn
      have hq := hpos ⟨x.val,ball_subset_ball har x.property⟩ (v-w) hn
      have hvw : B (v-w) = 0 := by rw [map_sub,hv,sub_self]
      rw [← hD x.val x.property, ← hed x (v-w), hvw] at hq
      simp at hq
    have hs := (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hi
    let L := (LinearEquiv.ofBijective B.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      isOpen_univ (mem_univ _) hes.contMDiffOn ⟨L,rfl⟩
  let q := localPullMetric euclideanMetric e heL
  have hq : IsCoefficientMetric G har q := by
    intro z v w
    change (localPullMetric euclideanMetric e heL).inner z v w = _
    rw [localPullMetric_inner, euclideanMetric_inner]
    exact (congrArg₂ (fun u v : Euc n => ⟪u, v⟫) (hed z v) (hed z w)).trans (hD z z.property v w)
  let P (j : Fin n) := (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ)
  have hg0 (j : Fin n) (z : Euc n) :
      gradFun euclideanMetric (P j) z = EuclideanSpace.single j 1 := by
    have hP : (P j : Euc n → ℝ) = inner ℝ (EuclideanSpace.single j 1) := by
      funext v
      simp [P,EuclideanSpace.inner_single_left]
    rw [hP, gradient_inner_euclideanMetric]
  have hg (j : Fin n) (x : coordinateBall n a) :
      gradFun q (fun z : coordinateBall n a => he z.val j) x =
      (heL.mfderivToContinuousLinearEquiv (by simp) x).symm (EuclideanSpace.single j 1) := by
    have h := gradientFun_localPull euclideanMetric e heL (P j) x
      ((P j).differentiableAt.mdifferentiableAt)
    rw [gradient_eq_gradFun, gradient_eq_gradFun, hg0] at h
    exact h
  refine ⟨q,hq,fun i j z => ?_,fun j z v w => ?_⟩
  · rw [hg, hg, localPullMetric_inner, ← heL.mfderivToContinuousLinearEquiv_coe (by simp)]
    change @inner ℝ (Euc n) _ ((heL.mfderivToContinuousLinearEquiv (by simp) z)
      ((heL.mfderivToContinuousLinearEquiv (by simp) z).symm (EuclideanSpace.single i 1)))
      ((heL.mfderivToContinuousLinearEquiv (by simp) z)
      ((heL.mfderivToContinuousLinearEquiv (by simp) z).symm (EuclideanSpace.single j 1))) = _
    simp [EuclideanSpace.inner_single_left]
  · let F : C^∞⟮𝓡 n, Euc n; ℝ⟯ := ⟨P j,(P j).contDiff.contMDiff⟩
    have h := hessFun_localPull euclideanMetric e heL F z v w
    apply h.trans
    have hz := congrArg (fun T => T (vec2 (I := 𝓡 n) (x := e z)
      (mfderiv (𝓡 n) (𝓡 n) e z v) (mfderiv (𝓡 n) (𝓡 n) e z w)))
      (hessTensorAt_euclideanMetric_linear (P j) (e z))
    exact hz

end DifferentialGeometry.HarmonicRadius
