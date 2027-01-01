/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.LeviConvolution
import RicciFlow.Analysis.Distribution.JointApproximation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Local joint smoothing for a compact set of spatial directions

The direction can vary along a disk. Choose a single radius before
evaluating the reflected test at any point and any such direction.
-/

open Function Set Metric
open scoped ContDiff Convolution

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {R : ℝ} {J : E → E}
  {b : E → E → ℝ} {u : E → ℝ → ℝ}

private theorem compact_neg_invariant (m : Measure E) [m.IsAddHaarMeasure] : m.IsNegInvariant :=
  inferInstance

omit [MeasurableSpace E] [BorelSpace E] in
private theorem compact_radius {K O : Set E} (hc : IsCompact K) (ho : IsOpen O) (hs : K ⊆ O)
    {u g : E → ℝ} (hu : Continuous u) (hg : Continuous g) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, closedBall x r ⊆ O ∧
      ∀ y ∈ ball x r, dist (u y) (u x) ≤ δ ∧ dist (g y) (g x) ≤ δ := by
  obtain ⟨d, pd, sub⟩ := hc.exists_cthickening_subset_open ho hs
  have ht : IsCompact (cthickening d K) := hc.cthickening
  obtain ⟨s, ps, us⟩ := Metric.uniformContinuousOn_iff.mp
    (ht.uniformContinuousOn_of_continuous hu.continuousOn) δ hd
  obtain ⟨t, pt, gt⟩ := Metric.uniformContinuousOn_iff.mp
    (ht.uniformContinuousOn_of_continuous hg.continuousOn) δ hd
  let r := min d (min s t)
  have pr : 0 < r := by unfold r; positivity
  refine ⟨r, pr, ?_⟩
  intro x hx
  have near : closedBall x r ⊆ cthickening d K :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans
      ((closedBall_subset_cthickening_singleton x d).trans
        (cthickening_subset_of_subset d (singleton_subset_iff.mpr hx)))
  refine ⟨near.trans sub, ?_⟩
  intro y hy
  have px := near (mem_closedBall_self pr.le)
  have py := near (ball_subset_closedBall hy)
  have small : dist y x < min s t := (mem_ball.mp hy).trans_le (min_le_right _ _)
  exact ⟨(us y py x px (small.trans_le (min_le_left _ _))).le,
    (gt y py x px (small.trans_le (min_le_right _ _))).le⟩

/-- The spatial coefficients are jointly continuous in point and
direction. Use compactness on the product to avoid any bound on the
parameter components of the tested vector. -/
theorem HasPositiveJointCurrent.smooth_on_directions (h : HasPositiveJointCurrent μ U R J b u)
    (joint : Continuous (uncurry b)) {S : Set E} (cs : IsCompact S) (ns : S.Nonempty)
    (ho : IsOpen U) {K : Set (E × ℝ × ℝ)} (hc : IsCompact K)
    (hs : K ⊆ U ×ˢ (Ioo (-R) R ×ˢ univ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ F : E × ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ p ∈ K, |F p - u p.1 p.2.1| ≤ δ ∧
      ∀ v ∈ S, ∀ a c, -δ ≤ b p.1 v / 2 + Real.leviTest J F v a c p.1 p.2.1 p.2.2 := by
  let ν := μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ (Measure.prod volume volume)
  have : ν.IsNegInvariant := compact_neg_invariant ν
  let w := fun p : E × ℝ × ℝ => u p.1 p.2.1
  let G := fun p : (E × ℝ × ℝ) × E => b p.1.1 p.2 / 2
  have hw : Continuous w := h.1.comp (continuous_fst.prodMk continuous_snd.fst)
  have hg : Continuous G :=
    (joint.comp (continuous_fst.fst.prodMk continuous_snd)).div_const _
  obtain ⟨r, hr, small⟩ := compact_radius (hc.prod cs)
    ((ho.prod (isOpen_Ioo.prod isOpen_univ)).prod isOpen_univ)
    (Set.prod_mono hs (subset_univ _)) (hw.comp continuous_fst) hg hd
  have localize (x : E × ℝ × ℝ) (hx : x ∈ K) :
      closedBall x r ⊆ U ×ˢ (Ioo (-R) R ×ˢ (univ : Set ℝ)) ∧
      ∀ y ∈ ball x r, dist (w y) (w x) ≤ δ ∧
        ∀ v ∈ S, dist (b y.1 v / 2) (b x.1 v / 2) ≤ δ := by
    obtain ⟨v, hv⟩ := ns
    constructor
    · intro y hy
      exact ((small (x, v) ⟨hx, hv⟩).1 (show (y, v) ∈ closedBall (x, v) r by
        simpa [mem_closedBall, Prod.dist_eq, hr.le] using hy)).1
    · intro y hy
      have nr (u : E) : (y, u) ∈ ball (x, u) r := by
        simpa [mem_ball, Prod.dist_eq, hr] using hy
      exact ⟨((small (x, v) ⟨hx, hv⟩).2 _ (nr v)).1, fun u hu =>
        ((small (x, u) ⟨hx, hu⟩).2 _ (nr u)).2⟩
  let k : ContDiffBump (0 : E × ℝ × ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f := k.normed ν
  have hf : ContDiff ℝ ∞ f := k.contDiff_normed
  have cf : HasCompactSupport f := k.hasCompactSupport_normed
  let F := f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ν] w
  refine ⟨F, cf.contDiff_convolution_left _ hf hw.locallyIntegrable, ?_⟩
  intro x hx
  obtain ⟨inside, mod⟩ := localize x hx
  have value : dist (F x) (w x) ≤ δ := ContDiffBump.dist_normed_convolution_le
    (φ := k) hw.aestronglyMeasurable (fun y hy => (mod y hy).1)
  rw [Real.dist_eq] at value
  refine ⟨value, ?_⟩
  intro v hv a c
  let B := fun p : E × ℝ × ℝ => b p.1 v / 2
  have hb : Continuous B := ((h.2.1 v).comp continuous_fst).div_const _
  let φ := fun y => f (x - y)
  have hφ : ContDiff ℝ ∞ φ := hf.comp (contDiff_const.sub contDiff_id)
  have cφ : HasCompactSupport φ := cf.comp_homeomorph (Homeomorph.subLeft x)
  have sφ : tsupport φ ⊆ closedBall x r := by
    intro y hy
    have e : x - y ∈ tsupport (k.normed ν) :=
      tsupport_comp_subset_preimage f (continuous_const.sub continuous_id) hy
    rw [k.tsupport_normed_eq, mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm] at e
    exact e
  have test := h.pairing hφ cφ (sφ.trans inside) (fun y => k.nonneg_normed _) v a c
  let A := fun p : E × ℝ × ℝ => Real.leviTest J φ v a c p.1 p.2.1 p.2.2
  obtain ⟨hl, sl⟩ := Real.leviTest_regular J hφ v a c
  have cl : HasCompactSupport A := cφ.of_isClosed_subset (isClosed_tsupport _) sl
  have ip : Integrable (fun p => φ p * b p.1 v / 2) ν :=
    ((hφ.continuous.mul ((h.2.1 v).comp continuous_fst)).integrable_of_hasCompactSupport
      cφ.mul_right).div_const _
  have il : Integrable (fun p => w p * A p) ν :=
    (hw.mul hl).integrable_of_hasCompactSupport cl.mul_left
  rw [integral_add ip il] at test
  have bound := ContDiffBump.dist_normed_convolution_le (φ := k) (μ := ν)
    hb.aestronglyMeasurable (x₀ := x) (ε := δ) (fun y hy => (mod y hy).2 v hv)
  rw [Real.dist_eq, convolution_eq_swap] at bound
  have up : (∫ p, φ p * b p.1 v / 2 ∂ν) - B x ≤ δ := by
    have aux := (abs_le.mp bound).2
    change (∫ p, φ p * (b p.1 v / 2) ∂ν) - B x ≤ δ at aux
    simpa only [← mul_div_assoc] using aux
  unfold F
  rw [Real.leviTest_convolution hf cf hw]
  change -δ ≤ B x + ∫ p, w p * A p ∂ν
  linarith

end MeasureTheory
