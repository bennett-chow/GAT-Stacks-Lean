/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceHessianNeighborhood
import RicciFlow.VolumeDichotomy.SurfaceConvexSmoothing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Smoothing a single level by finitely many convex barriers

A small quadratic penalty separates a touching lower support from the level
on the transition annulus of a cutoff. There the smooth positive part already
vanishes. Consequently multiplication by the cutoff preserves the Hessian sign
throughout the entire sublevel, including the cutoff's transition region.
-/
noncomputable section
open Set Metric Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

private theorem plane_hess_zero (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (x v : ℂ) : hessFun g (fun _ => (0:ℝ)) x v v = 0 := by
  have h := hessFun_smul g (0:ℝ) (fun _ : ℂ => (0:ℝ))
  have he := congrArg (fun H => H x v v) h
  simp only [zero_smul] at he
  exact he

private theorem exists_local_convex_barrier
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (F : ℂ → ℝ) {b c : ℝ} (hbc : b < c)
    {p : ℂ} (hp : F p = c) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hfe : f p = F p)
    (hsupport : ∀ᶠ x in 𝓝 p, f x ≤ F x)
    (hpos : ∀ v : ℂ, v ≠ 0 → 0 < hessFun g f p v v) :
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ h x) ∧ 0 < h p ∧
      (∀ x, F x ≤ b → h x = 0) ∧
      ∀ x, F x ≤ c → ∀ v : ℂ, 0 ≤ hessFun g h x v v ∧
        (0 < h x → v ≠ 0 → 0 < hessFun g h x v v) := by
  let q := fun x : ℂ => ‖x-p‖^2
  have hq : ContDiff ℝ ∞ q := (contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)
  obtain ⟨ε,hε,hclose⟩ := exists_pos_hessFun_perturbation_plane g hf hq p hpos
  obtain ⟨R,hR,hgood⟩ := Metric.mem_nhds_iff.mp (hclose.and hsupport)
  let ρ : ContDiffBump p := ⟨R/4,R/2,by positivity,by linarith⟩
  have hi : 0 < ρ.rIn := ρ.rIn_pos
  obtain ⟨δ,hδ,hsmall⟩ := exists_between (lt_min (sub_pos.mpr hbc) (mul_pos hε (sq_pos_of_pos hi)))
  have hd1 := hsmall.trans_le (min_le_left ..)
  have hd2 := hsmall.trans_le (min_le_right ..)
  let s := fun x => (δ-c) + (f x - (ε • q) x)
  have hqε : ContDiff ℝ ∞ (ε • q) := contDiff_const.smul hq
  have hdiff : ContDiff ℝ ∞ (fun y => f y - (ε • q) y) := hf.sub hqε
  have hs : ContDiff ℝ ∞ s := contDiff_const.add hdiff
  let h := fun x => ρ x * smoothConvexPositivePart (s x)
  have hh : ContDiff ℝ ∞ h := ρ.contDiff.mul (smoothConvexPositivePart_contDiff.comp hs)
  have hout {x : ℂ} (hx : x ∈ tsupport ρ) : x ∈ ball p R := by
    rw [ρ.tsupport_eq] at hx
    exact closedBall_subset_ball (by change R/2 < R; linarith) hx
  have hcut (x : ℂ) (hx : x ∈ ball p R) (hxc : F x ≤ c) (hinner : x ∉ ball p ρ.rIn) :
      s x < 0 := by
    have hg := (hgood hx).2
    have hd : ρ.rIn ≤ ‖x-p‖ := not_lt.mp (mt mem_ball_iff_norm.mpr hinner)
    have hsq : ρ.rIn^2 ≤ ‖x-p‖^2 := sq_le_sq' (by linarith [norm_nonneg (x-p)]) hd
    change δ-c + (f x - ε*‖x-p‖^2) < 0
    linarith [mul_le_mul_of_nonneg_left hsq hε.le]
  refine ⟨h, hh, ρ.hasCompactSupport.mul_right,
    fun x => mul_nonneg ρ.nonneg (smoothConvexPositivePart_nonneg _), ?_, ?_, ?_⟩
  · have hone := ρ.one_of_mem_closedBall (mem_closedBall_self hi.le)
    have hsp : s p = δ := by simp [s,q,hfe,hp]
    change 0 < ρ p * smoothConvexPositivePart (s p)
    rw [hone, hsp, one_mul]
    exact smoothConvexPositivePart_pos hδ
  · intro x hxb
    by_cases hx : x ∈ tsupport ρ
    · have hfx := (hgood (hout hx)).2
      have hxneg : s x ≤ 0 := by
        change δ-c + (f x - ε*‖x-p‖^2) ≤ 0
        linarith [mul_nonneg hε.le (sq_nonneg ‖x-p‖)]
      exact (by simp [h,smoothConvexPositivePart_eq_zero hxneg])
    · simp [h,image_eq_zero_of_notMem_tsupport hx]
  · intro x hxc v
    by_cases hx : x ∈ ball p ρ.rIn
    · have hg := hgood ((ball_subset_ball (by change R/4 ≤ R; linarith)) hx)
      have hlocal : h =ᶠ[𝓝 x] fun y => smoothConvexPositivePart (s y) := by
        filter_upwards [ρ.eventuallyEq_one_of_mem_ball hx] with y hy
        change ρ y = 1 at hy
        simp [h,hy]
      rw [hessFun_congr g hlocal, hlocal.self_of_nhds]
      have hH : v ≠ 0 → 0 < hessFun g s x v v := by
        intro hv
        rw [show s = fun y => (δ-c) + (f y - (ε • q) y) from rfl,
          Connection.hessFun_add_const g (δ-c) isOpen_univ
            hdiff.contMDiff.contMDiffOn (mem_univ x),
          hessFun_sub_of_contMDiff g hf.contMDiff hqε.contMDiff x v v]
        have hscaled := congrArg (fun B => B x v v) (hessFun_smul g ε q)
        have heq : hessFun g (ε • q) x v v = ε * hessFun g q x v v := hscaled
        exact sub_pos.mpr (heq.trans_lt (hg.1 v hv))
      refine ⟨hessFun_smoothConvexPositivePart_nonneg g hs.contMDiff x v (fun _ => ?_),
        fun hhpos hv => hessFun_smoothConvexPositivePart_pos g hs.contMDiff x v ?_ (hH hv)⟩
      · by_cases hv : v = 0
        · subst v
          change 0 ≤ (hessFun g s x (0 : TangentSpace 𝓘(ℝ,ℂ) x)) 0
          simp
        · exact (hH hv).le
      · exact smoothConvexPositivePart_pos_iff.mp hhpos
    · have hz : h =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
        by_cases hxS : x ∈ tsupport ρ
        · have hn := hcut x (hout hxS) hxc hx
          filter_upwards [hs.continuous.continuousAt (Iio_mem_nhds hn)] with y hy
          simp [h,smoothConvexPositivePart_eq_zero (le_of_lt hy)]
        · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxS] with y hy
          simp [h,hy]
      rw [hessFun_congr g hz, hz.self_of_nhds, plane_hess_zero]
      simp

set_option maxHeartbeats 1000000 in
-- Finite-sum induction elaborates the intrinsic Hessian at each varying base point.
/-- A compact level with strict smooth lower supports admits a finite smooth
separator. It is zero on the lower sublevel and strictly positive on the
level. Its Hessian is nonnegative throughout the closed sublevel and positive
definite wherever the separator is positive there. -/
theorem exists_convex_barrier_of_compact_supported_level
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (F : ℂ → ℝ) {b c : ℝ} (hbc : b < c)
    (hc : IsCompact {p | F p = c})
    (hsupport : ∀ p : ℂ, F p = c → ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ f p = F p ∧
      (∀ᶠ x in 𝓝 p, f x ≤ F x) ∧ ∀ v : ℂ, v ≠ 0 → 0 < hessFun g f p v v) :
    ∃ H : ℂ → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ (∀ x, 0 ≤ H x) ∧
      (∀ x, F x ≤ b → H x = 0) ∧ (∀ x, F x = c → 0 < H x) ∧
      ∀ x, F x ≤ c → ∀ v : ℂ, 0 ≤ hessFun g H x v v ∧
        (0 < H x → v ≠ 0 → 0 < hessFun g H x v v) := by
  classical
  let L := {p | F p = c}
  have hlocal (p : L) : ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ x, 0 ≤ h x) ∧ 0 < h p ∧ (∀ x, F x ≤ b → h x = 0) ∧
      ∀ x, F x ≤ c → ∀ v : ℂ, 0 ≤ hessFun g h x v v ∧
        (0 < h x → v ≠ 0 → 0 < hessFun g h x v v) := by
    obtain ⟨f,hf,he,hle,hpos⟩ := hsupport p p.property
    exact exists_local_convex_barrier g F hbc p.property hf he hle hpos
  choose h hs hcpt hn hp hz hH using hlocal
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun i : L => {x | 0 < h i x})
    (fun i => isOpen_lt continuous_const (hs i).continuous) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,hp ⟨x,hx⟩⟩)
  have hsum (s : Finset L) (x v : ℂ) : hessFun g (fun y => ∑ i ∈ s, h i y) x v v =
      ∑ i ∈ s, hessFun g (h i) x v v := by
    induction s using Finset.induction_on with
    | empty => simp [plane_hess_zero]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hadd := hessFun_add_of_contMDiff g (hs a).contMDiff
        (ContDiff.sum (s := s) (fun i _ => hs i)).contMDiff x v v
      exact hadd.trans (congrArg (fun u => hessFun g (h a) x v v + u) ih)
  have hcpts : HasCompactSupport (fun y => ∑ i ∈ t, h i y) := by
    have heq : (fun y => ∑ i ∈ t, h i y) = ∑ i ∈ t, h i := by
      ext y
      simp only [Finset.sum_apply]
    rw [heq]
    exact HasCompactSupport.finset_sum (fun i _ => hcpt i)
  refine ⟨fun y => ∑ i ∈ t, h i y, ContDiff.sum (fun i _ => hs i), hcpts,
    fun x => Finset.sum_nonneg (fun i _ => hn i x), fun x hx => by simp [hz _ x hx],
    fun x hx => ?_, fun x hx v => ?_⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hi,hxi⟩ := mem_iUnion.mp hi
    exact Finset.sum_pos' (fun j _ => hn j x) ⟨i,hi,hxi⟩
  · rw [hsum]
    refine ⟨Finset.sum_nonneg (fun i _ => (hH i x hx v).1), fun hh hv => ?_⟩
    have hex : ∃ i ∈ t, 0 < h i x := by
      by_contra! hall
      exact hh.not_ge (Finset.sum_nonpos hall)
    obtain ⟨i,hi,hip⟩ := hex
    exact Finset.sum_pos' (fun j _ => (hH j x hx v).1) ⟨i,hi,(hH i x hx v).2 hip hv⟩

end RicciFlow.VolumeDichotomy
