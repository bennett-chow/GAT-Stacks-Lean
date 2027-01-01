/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.ConstantFrame
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.FirstJetRescale
import Mathlib.Topology.MetricSpace.Thickening

/-! # Uniformly elliptic principal parts at moving blowup centers -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius

theorem exists_positiveDefinite_matrix_subsequence {I : Type*} [Fintype I]
    (a : ℕ → I → I → ℝ) {K B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ s i j, |a s i j| ≤ K) (hsymm : ∀ s i j, a s i j = a s j i)
    (he : ∀ s (d : I → ℝ), ∑ i, d i ^ 2 ≤ B * (∑ i, ∑ j, a s i j * d i * d j)) :
    ∃ (σ : ℕ → ℕ) (A : Matrix I I ℝ), StrictMono σ ∧ A.PosDef ∧
      ∀ i j, Tendsto (fun s => a (σ s) i j) atTop (𝓝 (A i j)) := by
  classical
  have hmem (s) : a s ∈ closedBall (0 : I → I → ℝ) |K| := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    exact fun j => (hb s i j).trans (le_abs_self K)
  obtain ⟨A, _, σ, hσ, hconv⟩ := (isCompact_closedBall ..).tendsto_subseq hmem
  have hA (i j) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv i) j
  refine ⟨σ, A, hσ, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_, hA⟩
  · ext i j
    change star (A j i) = A i j
    rw [star_trivial]
    exact tendsto_nhds_unique (hA j i) ((hA i j).congr' (Eventually.of_forall fun s => hsymm _ _ _))
  · intro d hd
    have hne : ∃ i, d i ≠ 0 := by
      by_contra! hall
      exact hd (funext hall)
    have hpos : 0 < ∑ i, d i ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _)
        (hne.imp fun i hi => ⟨Finset.mem_univ i, sq_pos_of_ne_zero hi⟩)
    have hle : ∑ i, d i ^ 2 ≤ B * (∑ i, ∑ j, A i j * d i * d j) :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          ((hA i j).mul_const (d i)).mul_const (d j))) (fun s => he (σ s) d)
    have hp := pos_of_mul_pos_right (hpos.trans_le hle) hB
    convert hp using 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U S : Set E} {c : ℕ → E} {r : ℕ → ℝ}

theorem eventually_mapsTo_zoom_of_isCompact (hU : IsOpen U) (hS : IsCompact S) (hs : S ⊆ U)
    (hc : ∀ s, c s ∈ S) (hr : ∀ s, 0 ≤ r s) (hrt : Tendsto r atTop (𝓝 0))
    (K : Set E) (hK : Bornology.IsBounded K) : ∀ᶠ s in atTop, MapsTo (zoom (c s) (r s)) K U := by
  obtain ⟨δ, hδ, hth⟩ := hS.exists_thickening_subset_open hU hs
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : E)
  have hz := hrt.mul_const R
  rw [zero_mul] at hz
  filter_upwards [hz.eventually_lt_const hδ] with s h z hzK
  apply hth
  apply mem_thickening_iff.mpr ⟨c s, hc s, ?_⟩
  simpa only [zoom, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (hr s)] using (mul_le_mul_of_nonneg_left
      (mem_closedBall_zero_iff.mp (hR hzK)) (hr s)).trans_lt h

theorem tendstoUniformlyOn_comp_zoom {f : ℕ → E → ℝ} {A : ℝ} {L : ℝ≥0}
    (hf : ∀ s, LipschitzOnWith L (f s) U) (hc : ∀ s, c s ∈ U) (hr : ∀ s, 0 ≤ r s)
    (hrt : Tendsto r atTop (𝓝 0)) (ha : Tendsto (fun s => f s (c s)) atTop (𝓝 A))
    {K : Set E} (hK : Bornology.IsBounded K) (hm : ∀ᶠ s in atTop, MapsTo (zoom (c s) (r s)) K U) :
    TendstoUniformlyOn (fun s => f s ∘ zoom (c s) (r s)) (fun _ => A) atTop K := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : E)
  have hh := (hrt.const_mul (L : ℝ)).mul_const R
  rw [mul_zero, zero_mul] at hh
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hm, hh.eventually_lt_const (half_pos hε),
    (Metric.tendsto_nhds.mp ha) _ (half_pos hε)] with s hs hsmall hnear z hz
  have hdist := (hf s).dist_le_mul (c s) (hc s) _ (hs hz)
  have hzdist : dist (c s) (zoom (c s) (r s) z) = r s * ‖z‖ := by
    rw [dist_comm, zoom, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (hr s)]
  rw [hzdist] at hdist
  have hR' := mem_closedBall_zero_iff.mp (hR hz)
  have hh' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR' (hr s)) L.coe_nonneg
  rw [mul_assoc] at hsmall
  apply (dist_triangle A (f s (c s)) _).trans_lt
  exact lt_of_lt_of_le (add_lt_add (dist_comm A _ ▸ hnear)
    (hdist.trans_lt (hh'.trans_lt hsmall))) (le_of_eq (add_halves ε))

end DifferentialGeometry.HarmonicRadius
