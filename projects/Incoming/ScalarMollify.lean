/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarRadial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

/-! # Scale independence for the weak Laplace equation on a chart

K is a compact subset of the isomorphism open in holomorphic coordinates.
Only its restriction of the given function need be integrable.
-/

open Set Metric Filter MeasureTheory
open scoped ContDiff Topology Laplacian

namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {K : Set E} {w : E → ℝ} {a : ℝ → ℝ}

/-- Weak harmonicity tested strictly inside the compact restriction. -/
def scalarWeakLaplace (μ : Measure E) (K : Set E) (w : E → ℝ) : Prop :=
  ∀ η : E → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ interior K →
    (∫ y in K, w y * Δ η y ∂μ) = 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem weighted_deriv (hK : IsCompact K) (hw : IntegrableOn w K μ)
    {g v : ℝ → E → ℝ} {r : ℝ} (hr : 0 < r) (hc : ∀ s, Continuous (g s))
    (hv : ContinuousOn (fun p : ℝ × E => v p.1 p.2) (Ioi 0 ×ˢ K))
    (hd : ∀ {s : ℝ}, 0 < s → ∀ y, HasDerivAt (fun t => g t y) (v s y) s) :
    HasDerivAt (fun s => ∫ y in K, w y * g s y ∂μ) (∫ y in K, w y * v r y ∂μ) r := by
  have ht : ContinuousOn (v r) K :=
    hv.comp (Continuous.prodMk_right r).continuousOn (fun _ hy => ⟨hr, hy⟩)
  obtain ⟨l, hl, hlr⟩ := exists_between hr
  let u := r + 1
  have hru : r < u := lt_add_one _
  have hpos (s : ℝ) (hs : s ∈ Icc l u) : 0 < s := hl.trans_le hs.1
  have hi : Integrable (fun y => w y * g r y) (μ.restrict K) := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image (hc r).norm.continuousOn
    refine hw.integrable.mul_bdd (hc r).aestronglyMeasurable (c := B) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact hB (mem_image_of_mem _ hy)
  have hloc : ContinuousOn (fun p : ℝ × E => v p.1 p.2) (Icc l u ×ˢ K) :=
    hv.mono fun _ hp => ⟨hpos _ hp.1, hp.2⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).bddAbove_image hloc.norm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict K) (F := fun s y => w y * g s y)
    (F' := fun s y => w y * v s y) (bound := fun y => ‖w y‖ * M)
    (Icc_mem_nhds hlr hru) (Eventually.of_forall fun s =>
      hw.integrable.aestronglyMeasurable.mul (hc s).aestronglyMeasurable) hi
    (hw.integrable.aestronglyMeasurable.mul (ht.aestronglyMeasurable hK.measurableSet))
    ?_ (hw.integrable.norm.mul_const M) ?_).2
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    intro s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hM (mem_image_of_mem _ (show (s, y) ∈ Icc l u ×ˢ K from ⟨hs, hy⟩))) (norm_nonneg _)
  · exact Eventually.of_forall fun y s hs =>
      (hd (hpos _ hs) y).const_mul (w y)

/-- Pass the scale derivative through the integral on a proper interval
of scales. The dominating function is M |w|. -/
theorem scalarMollify_deriv (hK : IsCompact K) (hw : IntegrableOn w K μ)
    (ha : ContDiff ℝ ∞ a) (x : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => ∫ y in K, w y * scalarRadial a s x y ∂μ)
      (∫ y in K, w y * Δ (scalarRadialTest a r x) y ∂μ) r := by
  let v := fun (s : ℝ) (y : E) => Δ (scalarRadialTest a s x) y
  refine weighted_deriv (g := fun s => scalarRadial a s x) (v := v) hK hw hr ?_ ?_
    (fun hs y => scalarRadial_hasDerivAt ha hs x y)
  · intro s
    have hc : ContDiff ℝ ∞ (fun y : E => ‖y - x‖ ^ 2 / s ^ 2) :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _
    exact (ha.comp hc).continuous.div_const _
  · have hc : Continuous a := ha.continuous
    have hd : Continuous (deriv a) := ha.continuous_deriv (by simp)
    refine ContinuousOn.congr (f := fun p : ℝ × E =>
      -((Module.finrank ℝ E : ℝ) * a (‖p.2 - x‖ ^ 2 / p.1 ^ 2) +
        2 * (‖p.2 - x‖ ^ 2 / p.1 ^ 2) * deriv a (‖p.2 - x‖ ^ 2 / p.1 ^ 2)) /
        (p.1 ^ Module.finrank ℝ E * p.1)) ?_
        (fun p hp => scalarRadialTest_laplacian ha hp.1 x p.2)
    intro p hp
    have hp' : 0 < p.1 := hp.1
    apply ContinuousAt.continuousWithinAt
    have hs : ContinuousAt (fun z : ℝ × E => ‖z.2 - x‖ ^ 2 / z.1 ^ 2) p :=
      ((continuous_snd.sub continuous_const).norm.pow 2).continuousAt.div
        (continuous_fst.pow 2).continuousAt (pow_ne_zero _ hp'.ne')
    have h1 := hc.continuousAt.comp hs
    have h2 := hd.continuousAt.comp hs
    exact ((continuousAt_const.mul h1).add ((continuousAt_const.mul hs).mul h2)).neg.div
      ((continuous_fst.pow (Module.finrank ℝ E)).mul continuous_fst).continuousAt
      (mul_ne_zero (pow_ne_zero _ hp'.ne') hp'.ne')

/-- At each interior point of the smaller ball all scales in (0,R)
give exactly the same mollified value. -/
theorem scalarMollify_eq (hK : IsCompact K) (hw : IntegrableOn w K μ)
    (hweak : scalarWeakLaplace μ K w) (ha : ContDiff ℝ ∞ a)
    (hz : ∀ s : ℝ, 1 ≤ s → a s = 0) {x₀ x : E} {R r s : ℝ}
    (hball : ball x₀ (2 * R) ⊆ K) (hx : x ∈ ball x₀ R)
    (hr : r ∈ Ioo 0 R) (hs : s ∈ Ioo 0 R) :
    (∫ y in K, w y * scalarRadial a r x y ∂μ) =
    (∫ y in K, w y * scalarRadial a s x y ∂μ) := by
  let F := fun t => ∫ y in K, w y * scalarRadial a t x y ∂μ
  have hd (t : ℝ) (ht : t ∈ Ioo 0 R) : HasDerivAt F 0 t := by
    have hin : tsupport (scalarRadialTest a t x) ⊆ interior K := by
      refine (scalarRadialTest_support hz ht.1 x).trans
        ((closedBall_subset_ball' ?_).trans (interior_maximal hball isOpen_ball))
      linarith only [ht.2, mem_ball.mp hx]
    have h := scalarMollify_deriv hK hw ha x ht.1
    rw [hweak _ (scalarRadialTest_smooth ha t x) hin] at h
    exact h
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hr hs

end MMPCheck
