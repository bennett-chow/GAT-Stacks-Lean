/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Nonnegative solutions of the Euclidean eikonal equation

A continuous nonnegative function with unit gradient on its positive set is the distance
to its nonempty zero set. If the zero set is discrete and the gradient is continuous away
from it, there is a unique center. The argument uses compact minimization on a ball.
-/

noncomputable section
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace EuclideanEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {t : E → ℝ}

/-- First variation of a squared distance minus a squared height. -/
private theorem contact {a y : E} {c : ℝ} (ht : DifferentiableAt ℝ t y)
    (hmin : IsLocalMin (fun p => ‖p - a‖ ^ 2 - (t p - c) ^ 2) y) :
    y - a = (t y - c) • gradient t y := by
  have hd := hmin.hasFDerivAt_eq_zero <|
    (((hasFDerivAt_id y).sub_const a).norm_sq.sub ((ht.hasFDerivAt.sub_const c).pow 2))
  apply ext_inner_right ℝ
  intro v
  have hv := DFunLike.congr_fun hd v
  simp only [sub_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zero_apply,
    id_eq, innerSL_apply_apply, Nat.reduceSub, pow_one, two_smul, smul_eq_mul,
    ht.hasGradientAt.fderiv_apply] at hv
  rw [real_inner_smul_left]
  linarith

/-- On the ball reaching the nearest zero, the mean value inequality gives the upper bound. -/
private theorem le_infDist (hne : ∃ p, t p = 0)
    (ht : Continuous t) (hn : ∀ p, 0 ≤ t p)
    (hd : ∀ p, 0 < t p → DifferentiableAt ℝ t p)
    (hg : ∀ p, 0 < t p → ‖gradient t p‖ = 1) (x : E) : t x ≤ infDist x {p | t p = 0} := by
  let Z := {p | t p = 0}
  have hz : IsClosed Z := isClosed_eq ht continuous_const
  by_cases hx : t x = 0
  · rw [hx]
    exact infDist_nonneg
  let r := infDist x Z
  have hr : 0 < r := (hz.notMem_iff_infDist_pos hne).mp hx
  have pos (p : E) (hp : p ∈ ball x r) : 0 < t p :=
    lt_of_le_of_ne (hn p) (Ne.symm (ball_infDist_subset_compl hp : p ∉ Z))
  have bound (p : E) (hp : p ∈ ball x r) : ‖fderiv ℝ t p‖ ≤ 1 := by
    have h := hg p (pos p hp)
    simpa [gradient] using h.le
  obtain ⟨a, ha, hra⟩ := hz.exists_infDist_eq_dist hne x
  have est : ∀ p ∈ ball x r, t x - t p ≤ dist p x := by
    intro p hp
    have h := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hd y (pos y hy)) bound hp (mem_ball_self hr)
    rw [Real.norm_eq_abs, one_mul, norm_sub_rev] at h
    simpa only [dist_eq_norm] using (le_abs_self _).trans h
  have ha' : a ∈ closure (ball x r) := by
    rw [closure_ball x hr.ne', mem_closedBall, dist_comm]
    exact hra.ge
  have h := le_on_closure est (continuous_const.sub ht).continuousOn
    (continuous_id.dist continuous_const).continuousOn ha'
  change t a = 0 at ha
  simpa [ha, dist_comm a x, ← hra] using h

/-- If the height at the center is below the radius of the zero-free ball, then the
squared-distance difference has a negative minimum in the interior of the clipped ball.
First variation and the unit-gradient identity force its value there to be zero. -/
private theorem infDist_le
    (ht : Continuous t) (hn : ∀ p, 0 ≤ t p)
    (hd : ∀ p, 0 < t p → DifferentiableAt ℝ t p)
    (hg : ∀ p, 0 < t p → ‖gradient t p‖ = 1) (x : E) : infDist x {p | t p = 0} ≤ t x := by
  let Z := {p | t p = 0}
  by_contra! hlt
  let r := infDist x Z
  have hx : t x < r := hlt
  let K := closedBall x r ∩ {p | t p ≤ r}
  let G := fun p => ‖p - x‖ ^ 2 - (t p - r) ^ 2
  have hK : IsCompact K :=
    (isCompact_closedBall x r).inter_right (isClosed_le ht continuous_const)
  have hxK : x ∈ K := ⟨mem_closedBall_self ((hn x).trans hx.le), hx.le⟩
  have hG : Continuous G :=
    ((continuous_id.sub continuous_const).norm.pow 2).sub ((ht.sub continuous_const).pow 2)
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨x, hxK⟩ hG.continuousOn
  have hnegative : G y < 0 := (hmin hxK).trans_lt (by
    simp only [G, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub, neg_lt_zero]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne))
  change ‖y - x‖ ^ 2 - (t y - r) ^ 2 < 0 at hnegative
  have hgap : ‖y - x‖ < r - t y := by
    have hy' : t y ≤ r := hy.2
    apply (sq_lt_sq₀ (norm_nonneg _) (sub_nonneg.mpr hy')).mp
    linarith only [hnegative]
  have hyball : y ∈ ball x r := by
    rw [mem_ball, dist_eq_norm]
    linarith [hn y]
  have hylt : t y < r := by linarith [norm_nonneg (y - x)]
  have hypos : 0 < t y := by
    have hnot : y ∉ Z := ball_infDist_subset_compl hyball
    exact lt_of_le_of_ne (hn y) (Ne.symm hnot)
  have hloc : K ∈ 𝓝 y := inter_mem
    (mem_of_superset (isOpen_ball.mem_nhds hyball) ball_subset_closedBall)
    (mem_of_superset ((isOpen_lt ht continuous_const).mem_nhds hylt)
      (fun p (hp : t p < r) => hp.le))
  have heq := congrArg norm (contact (hd y hypos) (hmin.isLocalMin hloc))
  rw [norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hylt), hg y hypos, mul_one] at heq
  linarith

/-- A nonnegative solution of the unit-gradient equation away from its zeros is their distance. -/
theorem eq_infDist_zeroSet (ht : Continuous t) (hn : ∀ p, 0 ≤ t p)
    (hne : ∃ p, t p = 0) (hd : ∀ p, 0 < t p → DifferentiableAt ℝ t p)
    (hg : ∀ p, 0 < t p → ‖gradient t p‖ = 1) (x : E) :
    t x = infDist x {p | t p = 0} :=
  le_antisymm (le_infDist hne ht hn hd hg x) (infDist_le ht hn hd hg x)

/-- A continuous nonnegative Euclidean eikonal solution with a nonempty discrete zero set
is distance to one point. Continuous differentiability suffices on the positive set. -/
theorem existsUnique_center (ht : Continuous t) (hn : ∀ x, 0 ≤ t x) (hne : ∃ x, t x = 0)
    [DiscreteTopology {x : E // t x = 0}] (hs : ContDiffOn ℝ 1 t {x | 0 < t x})
    (hg : ∀ x, 0 < t x → ‖gradient t x‖ = 1) :
    ∃! a : E, t a = 0 ∧ ∀ x, t x = dist x a := by
  let Z := {x | t x = 0}
  have hz : IsClosed Z := isClosed_eq ht continuous_const
  have hs' (x : E) (hx : 0 < t x) : ContDiffAt ℝ 1 t x :=
    (hs x hx).contDiffAt ((isOpen_lt continuous_const ht).mem_nhds hx)
  have hd (x : E) (hx : 0 < t x) := (hs' x hx).differentiableAt (by decide)
  have hdist := eq_infDist_zeroSet ht hn hne hd hg
  let P := fun x => x - t x • gradient t x
  have fixes (z : E) (hz' : t z = 0) : P z = z := by simp [P, hz']
  have hnorm (x : E) : ‖t x • gradient t x‖ = t x := by
    by_cases hx : t x = 0
    · simp [hx]
    · rw [norm_smul, hg x (lt_of_le_of_ne (hn x) (Ne.symm hx)), mul_one,
        Real.norm_eq_abs, abs_of_nonneg (hn x)]
  have lands (x : E) : P x ∈ Z := by
    by_cases hx : t x = 0
    · rwa [fixes x hx]
    obtain ⟨a, ha, he⟩ := hz.exists_infDist_eq_dist hne x
    have hem : t x = dist x a := (hdist x).trans he
    have upper (p : E) : t p ≤ ‖p - a‖ := by
      rw [hdist p, ← dist_eq_norm]
      exact infDist_le_dist_of_mem ha
    have hmin : IsLocalMin (fun p => ‖p - a‖ ^ 2 - (t p - 0) ^ 2) x := by
      apply Filter.Eventually.of_forall
      intro p
      have hp := sq_le_sq₀ (hn p) (norm_nonneg (p - a))
      have hx' := hem.trans (dist_eq_norm x a)
      simp only [sub_zero, ← hx', sub_self]
      exact sub_nonneg.mpr (hp.mpr (upper p))
    have hc := contact (hd x (lt_of_le_of_ne (hn x) (Ne.symm hx))) hmin
    rw [sub_zero] at hc
    simpa [P, ← hc] using ha
  have hP : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : t x = 0
    · have hsmall : Tendsto (fun y => t y • gradient t y) (𝓝 x) (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simpa only [hnorm, hx] using (ht.continuousAt : ContinuousAt t x).tendsto
      change Tendsto P (𝓝 x) (𝓝 (P x))
      rw [fixes x hx]
      simpa only [P, id_eq, sub_zero] using (tendsto_id (x := 𝓝 x)).sub hsmall
    · have hc := (hs' x (lt_of_le_of_ne (hn x) (Ne.symm hx))).continuousAt_fderiv (by decide)
      exact continuousAt_id.sub (ht.continuousAt.smul
        ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp hc))
  let : DiscreteTopology Z := ‹DiscreteTopology {x : E // t x = 0}›
  let Q (x : E) : Z := ⟨P x, lands x⟩
  have hQ : Continuous Q := hP.subtype_mk lands
  obtain ⟨a, ha⟩ := hne
  have hcenter (x : E) : P x = a :=
    (congrArg Subtype.val (TotallyDisconnectedSpace.eq_of_continuous Q hQ x a)).trans (fixes a ha)
  refine ⟨a, ⟨ha, fun x => ?_⟩, fun b hb => ?_⟩
  · rw [← hcenter x, dist_eq_norm]
    simpa [P] using (hnorm x).symm
  · exact (fixes b hb.1).symm.trans (hcenter b)

end EuclideanEikonal
