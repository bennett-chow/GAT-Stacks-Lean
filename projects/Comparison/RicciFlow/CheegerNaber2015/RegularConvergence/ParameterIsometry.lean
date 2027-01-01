/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicRecovery.FlatParameters

/-! Recover smooth parameter isometries in a regular manifold piece of a metric limit. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Riemannian
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- An injective continuous map of a closed Euclidean disk into a manifold of
the same dimension yields a chart on the entire open disk, with its given values. -/
theorem exists_manifold_chart_of_injective_closedBall_map {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {N : Type*}
    [TopologicalSpace N] [ChartedSpace E N]
    {a : ℝ} (ha : 0 ≤ a)
    (F : closedBall (0 : E) a → N) (hF : Continuous F) (hinj : Function.Injective F) :
    ∃ e : OpenPartialHomeomorph E N, e.source = ball (0 : E) a ∧
      ∀ x : closedBall (0 : E) a, x.val ∈ ball (0 : E) a → e x = F x := by
  classical
  let f (x : E) := if hx : x ∈ closedBall 0 a then F ⟨x, hx⟩ else F ⟨0, mem_closedBall_self ha⟩
  have he (x : closedBall (0 : E) a) : f x = F x := dite_eq_left x.property
  have hco : ContinuousOn f (ball 0 a) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hi : Continuous (inclusion (ball_subset_closedBall (x := (0 : E)) (ε := a))) :=
      continuous_subtype_val.subtype_mk _
    exact (hF.comp hi).congr (fun x => (he ⟨x, ball_subset_closedBall x.property⟩).symm)
  have hI : InjOn f (ball 0 a) := by
    intro x hx y hy H
    let x' : closedBall (0 : E) a := ⟨x, ball_subset_closedBall hx⟩
    let y' : closedBall (0 : E) a := ⟨y, ball_subset_closedBall hy⟩
    exact congrArg Subtype.val (hinj ((he x').symm.trans (H.trans (he y'))))
  let J := hI.toPartialEquiv f (ball 0 a)
  have hopen : IsOpenMap ((ball (0 : E) a).domRestrict f) := by
    intro V hV
    have hset : ((ball (0 : E) a).domRestrict f) '' V =
        f '' (Subtype.val '' V) := by rw [image_image]; rfl
    rw [hset]
    have hsub : Subtype.val '' V ⊆ ball (0 : E) a := by rintro _ ⟨z, _, rfl⟩; exact z.property
    exact DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn (E := E)
      (isOpen_ball.isOpenMap_subtype_val V hV) (hco.mono hsub) (hI.mono hsub)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict J hco hopen isOpen_ball, rfl,
    fun x _ => he x⟩

theorem exists_smooth_manifold_parameter_isometry {n : ℕ} [NeZero (Module.finrank ℝ (Euc n))]
    {N : Type*} [MetricSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle (𝓡 n) N)]
    (H : SmoothRiemannianMetric (𝓡 n) N)
    (hlocal : ∀ y : N, ∃ V ∈ 𝓝 y, ∀ z ∈ V, ∀ w ∈ V, riemannianEDistOf H z w = edist z w)
    {r s a m : ℝ} (ha : 0 < a) (has : a < s) (hsr : s < r) (hm : 0 < m)
    (G : C(coordinateBall n r, MetricCoefficients n)) (hS : ∀ z v w, G z v w = G z w v)
    (hE : ∀ z v, m ^ 2 * ‖v‖ ^ 2 ≤ G z v v)
    (hQ : ∀ i j, ContDiffOn ℝ ∞ (limitEntry G i j) (ball 0 r))
    (F : closedBall (0 : Euc n) a → N) (hF : Continuous F)
    (hd : ∀ z w, edist (F z) (F w) =
      coefficientEDist G hsr.le (innerParameter has z) (innerParameter has w)) :
    ∃ e : OpenPartialHomeomorph (Euc n) N, e.source = ball (0 : Euc n) a ∧
      (∀ z : closedBall (0 : Euc n) a, z.val ∈ ball (0 : Euc n) a → e z = F z) ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      ∀ x (hx : x ∈ ball (0 : Euc n) a) (v w : Euc n),
        H.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w) =
          G ⟨x, ball_subset_ball (has.trans hsr).le hx⟩ v w := by
  have hi : Function.Injective F := by
    intro z w h
    have hh := edist_le_inv_mul_coefficientEDist hsr.le G hm hE (innerParameter has z)
      (innerParameter has w)
    rw [← hd, h, edist_self, mul_zero] at hh
    exact Subtype.ext (edist_le_zero.mp hh)
  obtain ⟨e, he, heF⟩ := exists_manifold_chart_of_injective_closedBall_map ha.le F hF hi
  have hP (z : coordinateBall n r) (v : Euc n) (hv : v ≠ 0) : 0 < G z v v :=
    (mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hE z v)
  obtain ⟨gr, hgr⟩ := exists_coefficientMetric G (le_refl r) hS hP hQ
  obtain ⟨g, _, _, hg⟩ := exists_complete_metric_extension_of_lower_bound (coordinateBall n r) gr
    (ha.trans has) (show s < (s + r) / 2 by linarith) (sq_pos_of_pos hm)
    (closedBall_subset_ball (show (s + r) / 2 < r by linarith)) (fun z v => by
      rw [hgr z v v]; exact hE z v)
  let O := coordinateBall n s
  have hg' : IsCoefficientMetric G hsr.le (g.restrictOpen O) := by
    intro z v w
    have hz : ‖(z : Euc n)‖ ≤ s := (mem_ball_zero_iff.mp z.property).le
    exact (hg z hz v w).trans (hgr _ v w)
  have hnear (x : Euc n) (hx : x ∈ ball 0 a) : ∃ V ∈ 𝓝 x, ∀ z ∈ V, ∀ w ∈ V,
      riemannianEDistOf H (e z) (e w) = riemannianEDistOf g z w := by
    obtain ⟨W, hW, hdist⟩ := Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq
      g O ⟨x, ball_subset_ball has.le hx⟩
    obtain ⟨V, hV, hVH⟩ := hlocal (e x)
    have hpre : e ⁻¹' V ∈ 𝓝 x := (e.continuousAt (he.symm ▸ hx)).tendsto hV
    refine ⟨(W ∩ ball 0 a) ∩ e ⁻¹' V,
      inter_mem (inter_mem hW (isOpen_ball.mem_nhds hx)) hpre, fun z hz w hw => ?_⟩
    let z' : closedBall (0 : Euc n) a := ⟨z, ball_subset_closedBall hz.1.2⟩
    let w' : closedBall (0 : Euc n) a := ⟨w, ball_subset_closedBall hw.1.2⟩
    rw [hVH _ hz.2 _ hw.2, heF z' hz.1.2, heF w' hw.1.2, hd, ← hg'.riemannianEDistOf_eq]
    exact hdist _ _ hz.1.1 hw.1.1
  have hsm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := by
    intro x hx
    obtain ⟨V, hV, hh⟩ := hnear x (he ▸ hx)
    exact (contMDiffAt_of_local_riemannianEDistOf_eq g H e hx hV hh).contMDiffWithinAt
  have hinv : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
    intro y hy
    obtain ⟨V, hV, hd⟩ := hnear (e.symm y) (he ▸ e.map_target hy)
    have hpre : e.symm ⁻¹' V ∈ 𝓝 y := (e.symm.continuousAt hy).tendsto hV
    have hW := inter_mem hpre (e.open_target.mem_nhds hy)
    apply (contMDiffAt_of_local_riemannianEDistOf_eq H g e.symm hy hW ?_).contMDiffWithinAt
    intro z hz w hw
    have hh := hd (e.symm z) hz.1 (e.symm w) hw.1
    rwa [e.right_inv hz.2, e.right_inv hw.2, eq_comm] at hh
  refine ⟨e, he, heF, hsm, hinv, fun x hx v w => ?_⟩
  obtain ⟨V, hV, hh⟩ := hnear x hx
  have hD := inner_mfderiv_of_local_riemannianEDistOf_eq g H e (he.symm ▸ hx) hV hh v w
  have hxs : x ∈ O := ball_subset_ball has.le hx
  have h' := hg x (mem_ball_zero_iff.mp hxs).le v w
  exact hD.trans (h'.trans (hgr _ v w))

end DifferentialGeometry.HarmonicRadius
