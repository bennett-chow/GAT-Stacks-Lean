/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.ParameterIsometry
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicIsometry
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-! An exact Euclidean metric ball supplies an actual harmonic coordinate chart. -/
noncomputable section
open Manifold Set Filter Metric
open scoped Topology Manifold ContDiff ENNReal InnerProductSpace
namespace DifferentialGeometry
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Riemannian
variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
local notation "E" => Coordinates n

theorem isEllipticChart_of_local_euclidean_distance (g : SmoothRiemannianMetric (𝓡 n) M)
    {r : ℝ} (hr : 0 < r) (e : OpenPartialHomeomorph E M) (hs : e.source = ball 0 r)
    (hD : ∀ x ∈ e.source, ∃ V ∈ 𝓝 x, ∀ z ∈ V, ∀ w ∈ V,
      riemannianEDistOf g (e z) (e w) = edist z w) :
    IsEllipticChart g (1 / 2) 2 (e 0) r e := by
  have hd (x : E) (hx : x ∈ e.source) : ∃ V ∈ 𝓝 x, ∀ z ∈ V, ∀ w ∈ V,
      riemannianEDistOf g (e z) (e w) = riemannianEDistOf euclideanMetric z w := by
    obtain ⟨V, hV, H⟩ := hD x hx
    exact ⟨V, hV, fun z hz w hw => (H z hz w hw).trans (IsRiemannianManifold.out (I := 𝓡 n) z w)⟩
  have hsm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := by
    intro z hz
    obtain ⟨V, hV, H⟩ := hd z hz
    exact (contMDiffAt_of_local_riemannianEDistOf_eq euclideanMetric g e hz hV H).contMDiffWithinAt
  have hinv : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
    intro y hy
    obtain ⟨V, hV, H⟩ := hd (e.symm y) (e.map_target hy)
    have hW := inter_mem ((e.symm.continuousAt hy).preimage_mem_nhds hV)
      (e.open_target.mem_nhds hy)
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_of_local_riemannianEDistOf_eq g euclideanMetric e.symm hy hW
    intro a ha b hb
    simpa only [e.right_inv ha.2, e.right_inv hb.2] using (H _ ha.1 _ hb.1).symm
  have hm (z : E) (hz : z ∈ e.source) (u v : E) : g.inner (e z)
      (mfderiv (𝓡 n) (𝓡 n) e z u) (mfderiv (𝓡 n) (𝓡 n) e z v) = euclideanMetric.inner z u v := by
    obtain ⟨V, hV, H⟩ := hd z hz
    exact inner_mfderiv_of_local_riemannianEDistOf_eq euclideanMetric g e hz hV H u v
  let φ : PartialDiffeomorph (𝓡 n) (𝓡 n) E M ∞ :=
    {e with contMDiffOn_toFun := hsm, contMDiffOn_invFun := hinv}
  have hcf (i j : Fin n) (z : E) (hz : z ∈ ball 0 r) :
      coefficient g e i j z = if i = j then 1 else 0 :=
    (hm z (hs ▸ hz) _ _).trans (orthonormal_iff_ite.mp
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)) i j)
  have hh : IsChart g (e 0) r e := by
    refine ⟨hr, hs.ge, rfl, hs ▸ hsm, hinv.mono (by rw [← hs]; exact e.image_source_eq_target.le),
      ?_, ?_⟩
    · rintro i _ ⟨z, hz, rfl⟩
      let f : E → ℝ := fun w => w i
      have hcoord := laplacian_comp_symm_eq_of_partialDiffeomorph_inner euclideanMetric g φ
        (x := z) (hs ▸ hz) (by
          filter_upwards [e.open_source.mem_nhds (hs ▸ hz)] with y hy u v
          exact (hm y hy u v).symm) (f := f)
        (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt
      let v (j : Fin n) := EuclideanSpace.single j (1 : ℝ)
      have h := isComponentSplittingOnBall_euclidean_orthonormal (v := v)
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ)) z (by norm_num : (0 : ℝ) < 1)
        zero_lt_one
      have hy : z ∈ riemannianBallOf euclideanMetric z 1 := by
        change riemannianEDistOf _ _ _ < _; rw [riemannianEDistOf_self]; norm_num
      have heq : inner ℝ (v i) = f := by
        funext w; simp [v, f, EuclideanSpace.inner_single_left]
      exact hcoord.trans (heq ▸ h.harmonic i z hy)
    · intro i j k
      have hder (z : E) (hz : z ∈ ball 0 r) : fderiv ℝ (coefficient g e i j) z = 0 := by
        have heq : coefficient g e i j =ᶠ[𝓝 z] fun _ => if i = j then 1 else 0 :=
          Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) (fun y hy => hcf i j y hy)
        rw [heq.fderiv_eq]; simp
      simp [uniformNormOn, hcf, hder]
  refine ⟨hh, by norm_num, by norm_num, ?_, ?_⟩
  all_goals
    intro z hz v
    rw [hm z (hs ▸ hz)]
    first
    | change (1 / 2 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
    | change ⟪v, v⟫_ℝ ≤ (2 : ℝ) ^ 2 * ‖v‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v‖]

theorem isEllipticChart_of_euclidean_distance (g : SmoothRiemannianMetric (𝓡 n) M)
    {r : ℝ} (hr : 0 < r) (e : OpenPartialHomeomorph E M) (hs : e.source = ball 0 r)
    (hD : ∀ z ∈ e.source, ∀ w ∈ e.source, riemannianEDistOf g (e z) (e w) = edist z w) :
    IsEllipticChart g (1 / 2) 2 (e 0) r e :=
  isEllipticChart_of_local_euclidean_distance g hr e hs (fun _ hx =>
    ⟨e.source, e.open_source.mem_nhds hx, hD⟩)

end DifferentialGeometry
