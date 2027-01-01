/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! # Lower bound on the mean on a fixed regular compact set

Take the actual smooth measure on the physical locus and restrict to K
in the isomorphism open. Local boundedness of both signs of the velocity
is used only for differentiation at individual positive times. Uniformly
as t tends down to zero only an upper bound on the integral is needed.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace MMPCheck

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {φ v : ℝ → X → ℝ} {K : Set X} {T : ℝ}

/-- Differentiate under the integral strictly inside the given interval. -/
theorem scalar_mean_hasDerivAt (hK : IsCompact K)
    (hφ : ContinuousOn (fun p : ℝ × X => φ p.1 p.2) (Ioo 0 T ×ˢ K))
    (hv : ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Ioo 0 T ×ˢ K))
    (hd : ∀ s ∈ Ioo 0 T, ∀ x ∈ K, HasDerivAt (fun r => φ r x) (v s x) s)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    IntegrableOn (v t) K μ ∧
    HasDerivAt (fun r => ∫ x in K, φ r x ∂μ) (∫ x in K, v t x ∂μ) t := by
  obtain ⟨l, hl, hlt⟩ := exists_between ht.1
  obtain ⟨u, htu, hu⟩ := exists_between ht.2
  have hsub : Icc l u ⊆ Ioo 0 T := fun _ hs =>
    ⟨hl.trans_le hs.1, hs.2.trans_lt hu⟩
  have hslice (s : ℝ) (hs : s ∈ Ioo 0 T) : ContinuousOn (φ s) K :=
    hφ.comp (Continuous.prodMk_right s).continuousOn (fun _ hx => ⟨hs, hx⟩)
  have hv' : ContinuousOn (v t) K :=
    hv.comp (Continuous.prodMk_right t).continuousOn (fun _ hx => ⟨ht, hx⟩)
  have hi (s : ℝ) (hs : s ∈ Ioo 0 T) : Integrable (φ s) (μ.restrict K) :=
    (hslice s hs).integrableOn_compact hK
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (φ s) (μ.restrict K) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hi s hs).aestronglyMeasurable
  have hc : IsCompact (Icc l u ×ˢ K) := isCompact_Icc.prod hK
  have hloc : ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Icc l u ×ˢ K) :=
    hv.mono (fun _ hx => ⟨hsub hx.1, hx.2⟩)
  obtain ⟨M, hM⟩ := hc.bddAbove_image hloc.norm
  have ih : Integrable (v t) (μ.restrict K) := hv'.integrableOn_compact hK
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict K) (F := φ) (F' := v) (bound := fun _ => M)
    (Icc_mem_nhds hlt htu) hmeas (hi _ ht) ih.aestronglyMeasurable ?_
    (integrableOn_const hK.measure_ne_top) ?_
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    intro s hs
    exact hM (mem_image_of_mem _ (show (s, x) ∈ Icc l u ×ˢ K from ⟨hs, hx⟩))
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact fun s hs => hd s (hsub hs) x hx

/-- A bound from above for the derivative near zero gives a lower
bound for the values, without prescribing any initial number. -/
theorem scalar_mean_of_derivative_upper {F V : ℝ → ℝ} {C : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt F (V t) t ∧ V t ≤ C) :
    ∃ m : ℝ, ∀ᶠ t in 𝓝[>] 0, m ≤ F t := by
  obtain ⟨r, hr, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  let B := max C 0
  have hb : 0 ≤ B := le_max_right _ _
  have hd (t : ℝ) (ht : t ∈ Ioc 0 r) :
      HasDerivAt (fun s => F s - B * s) (V t - B) t := by
    have hB : HasDerivAt (fun s : ℝ => B * s) B t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul B
    exact (hs ht).1.sub hB
  have hanti : AntitoneOn (fun s => F s - B * s) (Ioc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact sub_nonpos.mpr ((hs (interior_subset ht)).2.trans (le_max_left _ _))
  refine ⟨F r - B * r, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r from hr)] with t ht
  exact (hanti (Ioo_subset_Ioc_self ht) ⟨hr, le_rfl⟩ ht.2.le).trans
    (sub_le_self _ (mul_nonneg hb ht.1.le))

/-- The scalar equation in the eigenvalues of ω(t) relative to A₀.
The fixed density ratio is ρ = 𝒱 / A₀ⁿ. No lower bound on an eigenvalue
uniform in time enters the estimate. -/
theorem scalar_speed_upper {n : ℕ} (e : Fin n → ℝ) (he : ∀ i, 0 < e i)
    {ρ : ℝ} (hρ : 0 < ρ) :
    2 * Real.log ((∏ i, e i) / ρ) ≤ 2 * (∑ i, e i) + 2 * |Real.log ρ| := by
  have hp : 0 < ∏ i, e i := Finset.prod_pos fun i _ => he i
  have hs : (∑ i, Real.log (e i)) ≤ ∑ i, e i := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact (Real.log_le_sub_one_of_pos (he i)).trans (sub_le_self _ zero_le_one)
  rw [Real.log_div hp.ne' hρ.ne', Real.log_prod (fun i _ => (he i).ne')]
  linarith only [hs, neg_le_abs (Real.log ρ)]

/-- For the geometric application, tr is the complex trace relative to
A₀, L is log(𝒱 / A₀ⁿ), and v is ∂ₜφ. Use a nonnegative cutoff equal to
one near K in the weak current test. Its normalized pairing W bounds
the integral of tr on K and has a finite limit. -/
theorem scalar_mean_lower (hT : 0 < T) (hK : IsCompact K)
    (hφ : ContinuousOn (fun p : ℝ × X => φ p.1 p.2) (Ioo 0 T ×ˢ K))
    (hv : ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Ioo 0 T ×ˢ K))
    (hd : ∀ s ∈ Ioo 0 T, ∀ x ∈ K, HasDerivAt (fun r => φ r x) (v s x) s)
    {tr : ℝ → X → ℝ} {L : X → ℝ}
    (htr : ∀ t ∈ Ioo 0 T, ContinuousOn (tr t) K) (hL : ContinuousOn L K)
    (hvel : ∀ t ∈ Ioo 0 T, ∀ x ∈ K, v t x ≤ 2 * tr t x + 2 * |L x|)
    {W : ℝ → ℝ} {w : ℝ}
    (hW : ∀ᶠ t in 𝓝[>] 0, (∫ x in K, tr t x ∂μ) ≤ W t)
    (hw : Tendsto W (𝓝[>] 0) (𝓝 w)) :
    ∃ m : ℝ, ∀ᶠ t in 𝓝[>] 0, m ≤ ∫ x in K, φ t x ∂μ := by
  let C := 2 * (w + 1) + 2 * ∫ x in K, |L x| ∂μ
  apply scalar_mean_of_derivative_upper
    (V := fun t => ∫ x in K, v t x ∂μ) (C := C)
  filter_upwards [Ioo_mem_nhdsGT hT, hW, hw.eventually (gt_mem_nhds
    (show w < w + 1 by linarith))] with t ht hwt hw'
  obtain ⟨hi, hder⟩ := scalar_mean_hasDerivAt (μ := μ) hK hφ hv hd ht
  refine ⟨hder, ?_⟩
  have h1 : Integrable (fun x => 2 * tr t x) (μ.restrict K) :=
    ((htr t ht).integrableOn_compact hK).integrable.const_mul _
  have h2 : Integrable (fun x => 2 * |L x|) (μ.restrict K) :=
    (hL.integrableOn_compact hK).integrable.abs.const_mul _
  calc
    (∫ x in K, v t x ∂μ) ≤ ∫ x in K, 2 * tr t x + 2 * |L x| ∂μ := by
      apply integral_mono_ae hi.integrable (h1.add h2)
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hvel t ht x hx
    _ = 2 * (∫ x in K, tr t x ∂μ) + 2 * ∫ x in K, |L x| ∂μ := by
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
    _ ≤ C := by
      unfold C
      exact add_le_add (mul_le_mul_of_nonneg_left
        (hwt.trans (show W t < w + 1 from hw').le) (by linarith)) le_rfl

end MMPCheck
