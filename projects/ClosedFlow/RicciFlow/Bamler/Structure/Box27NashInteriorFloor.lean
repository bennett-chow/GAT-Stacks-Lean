/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27NashProofFloor

/-! # The Nash floor at row points converging to an interior limit point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_conv_P_star` (l.4476) and
l.646–671, at an interior point `x₁` of the limit (not the added final point `x_∞`). This
generalizes `Box27NashProofFloor.lean`.

* `NoncollapsedRFLimit.row_wasserstein_ne_top`: on a row pair, `d_{W_1}(μ_{k,s}, ν_{x;s}) < ∞`
  (through a row pole, `box210RowPole`).
* `NoncollapsedRFLimit.exists_interior_good_time`: for row points `(x'_k, t'_k) → (x₁, t₁)`
  within `L.C` (`PointConvergesWithin`) and a window `[a, b]` of limit times with `b < t₁`,
  along any frequent index set there is a common good time `s ∈ (a, b)` where both the
  conjugate flows and the kernels are `e`-close after embedding; so the row and limit
  distances `d_{W_1}(μ_s, ν_s)` differ by at most `2e` in both directions.
* `NoncollapsedRFLimit.eventually_interior_wasserstein_lt`: **`Lem_conv_P_star` at an interior
  point.** Eventually, for every row time `s ≤ a`,
  `d_{W_1}(μ_{k,s}, ν_{x'_k;s}) < d_{W_1}(μ_{∞,b}, ν_{x₁;b}) + 2`. The limit term is at the
  right end `b` of the window: `s ↦ d_{W_1}(μ_{∞,s}, ν_{x₁;s})` is nondecreasing
  (`conjugate_kernel_wassersteinOnePrimal_mono`), so it dominates the value at the good time.
* `NoncollapsedRFLimit.interior_limit_wasserstein_ne_top`: the limit term is finite at every
  limit time `b < t₁`.
* `NoncollapsedRFLimit.exists_row_nashFloor_of_lt_at`: `exists_row_nashFloor` with the bound
  `3` replaced by any `D : ℝ≥0` and the final time `0` replaced by any anchor time `t₀`
  (`A = 1 + D`, `d = t₀ - a'`); `exists_row_nashFloor_of_lt` is the case `t₀ = 0`.
* `NoncollapsedRFLimit.eventually_interior_nashFloor`: the floor
  `𝒩_{x'_k, t'_k}(τ) ≥ -Y` eventually, at row points converging to an interior point, for
  `t₁ - τ` a limit time (with `D = d_{W_1}(μ_{∞,b}, ν_{x₁;b}) + 2`). Compare
  `box210BoundsRowFloor` (`Box210RowPole.lean`), the same conclusion for `J = ∅` by the route
  of `exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Row transport distances are finite**: on the `k`-th row pair,
`d_{W_1}(μ_{k,s}, ν_{x;s}) < ∞`, through a row pole at finite distance from `μ_k`
(`box210RowPole`, `wassersteinOnePrimal_conjugate_kernel_ne_top_of_dirac`). -/
theorem NoncollapsedRFLimit.row_wasserstein_ne_top {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (k : ℕ)
    (s t : (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times) (hs : s ≤ t)
    (x : (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow.Slice t) :
    wassersteinOnePrimal ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).conjugate.probability s)
      ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow.kernelProbability s t hs x) ≠ ∞ := by
  have hτ₀ := L.τ₀_pos
  have hneg : max (-τ₀ / 2) (t : ℝ) < 0 :=
    max_lt (by linarith) ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).subset t.2).1
  obtain ⟨tp, yp, htp⟩ := box210RowPole L.toSmoothSeq k hτ₀ (L.τ₀_lt k) hneg one_pos
  exact ne_of_eq_of_ne (wassersteinOnePrimal_support_conjugate_kernel (L.toSmoothSeq.μ k) s t hs x)
    (wassersteinOnePrimal_conjugate_kernel_ne_top_of_dirac (L.toSmoothSeq.rowFlow k)
      (isHConcentrated_metricFlowOfRicciFlowOn _ _ _) _ s t tp hs
      (le_trans (show (s : ℝ) ≤ t from hs)
        ((le_max_right (-τ₀ / 2) (t : ℝ)).trans htp.1)) x.val yp
      ENNReal.ofReal_ne_top htp.2.2.1)

/-- **A common good time for `Lem_conv_P_star` at an interior point.** See the module
docstring. -/
theorem NoncollapsedRFLimit.exists_interior_good_time {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {J : Set ℝ}
    (X : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (hc : L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J)
    {a b : ℝ} (hab : a < b) (hwin : Icc a b ⊆ L.limit.times) (hbt : b < ((X none).time : ℝ))
    {B : ℕ → Prop} (hB : ∃ᶠ k in atTop, B k) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ s, ∃ hs : s ∈ Ioo a b, ∃ m, B m ∧
      ∃ (hsn : s ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some m)).times)
        (hst : s < ((X (some m)).time : ℝ)),
      wassersteinOnePrimal
          ((pairFamily L.toSmoothSeq Tinf L.limit (some m)).conjugate.probability ⟨s, hsn⟩)
          ((pairFamily L.toSmoothSeq Tinf L.limit (some m)).flow.kernelProbability ⟨s, hsn⟩
            (X (some m)).time hst.le (X (some m)).point) ≤
        wassersteinOnePrimal
          (L.limit.conjugate.probability ⟨s, hwin (Ioo_subset_Icc_self hs)⟩)
          (L.flow.kernelProbability ⟨s, hwin (Ioo_subset_Icc_self hs)⟩ (X none).time
            (hs.2.trans hbt).le (X none).point) + (e + e) ∧
      wassersteinOnePrimal
          (L.limit.conjugate.probability ⟨s, hwin (Ioo_subset_Icc_self hs)⟩)
          (L.flow.kernelProbability ⟨s, hwin (Ioo_subset_Icc_self hs)⟩ (X none).time
            (hs.2.trans hbt).le (X none).point) ≤
        wassersteinOnePrimal
          ((pairFamily L.toSmoothSeq Tinf L.limit (some m)).conjugate.probability ⟨s, hsn⟩)
          ((pairFamily L.toSmoothSeq Tinf L.limit (some m)).flow.kernelProbability ⟨s, hsn⟩
            (X (some m)).time hst.le (X (some m)).point) + (e + e) := by
  obtain ⟨ns, hns, hBn⟩ := extraction_of_frequently_atTop hB
  have hμc := L.converges.conjugateFlowConvergesWithinOnCompacts a b hwin
  have hywin : Icc a b ⊆ (pairFamily L.toSmoothSeq Tinf L.limit none).times ∩
      Iio ((X none).time : ℝ) := fun t ht => ⟨hwin ht, ht.2.trans_lt hbt⟩
  have hνc := ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).2 a b hywin
  obtain ⟨κ, hκ, Nμ, hNμ, hμstrict⟩ := hμc.exists_subsequence_ae_strict hns
  obtain ⟨ψ, hψ, Ny, hNy, hystrict⟩ := hνc.exists_subsequence_ae_strict (hns.comp hκ)
  have hnull : volume (Nμ ∪ Ny) = 0 := measure_union_null hNμ hNy
  obtain ⟨s, hs, hsbad⟩ := exists_mem_Ioo_notMem_of_volume_eq_zero hnull hab
  have hsc : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hsA : s ∈ limitTimes Tinf := L.limit.subset (hwin hsc)
  obtain ⟨hμmem, hμW⟩ := hμstrict s ⟨⟨hwin hsc, hsA, hsc⟩, fun h => hsbad (Or.inl h)⟩
  obtain ⟨hymem, hyW⟩ := hystrict s ⟨⟨hywin hsc, hsA, hsc⟩, fun h => hsbad (Or.inr h)⟩
  have hall := ((hψ.tendsto_atTop.eventually hμmem).and hymem).and
    ((hψ.tendsto_atTop.eventually (hμW e he)).and (hyW e he))
  obtain ⟨k, ⟨hμm, hym⟩, hμe, hye⟩ := hall.exists
  set m := ns (κ (ψ k)) with hm
  have hsn : s ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some m)).times := hμm.1
  have hst : s < ((X (some m)).time : ℝ) := hym.1.2
  set C' := L.C.restrictTime (inter_subset_left : limitTimes Tinf ∩ Icc a b ⊆ limitTimes Tinf)
    with hC'
  have hc' : s ∈ C'.commonTimes (some m) none := hμm.2
  have hi := C'.isometry_embedding (some m) ⟨s, hc'.1⟩
  have hj := C'.isometry_embedding none ⟨s, hc'.2⟩
  have e1 : wassersteinOnePrimal
      (((pairFamily L.toSmoothSeq Tinf L.limit (some m)).conjugate.probability ⟨s, hsn⟩).map
        (C'.embedding (some m) ⟨s, hc'.1⟩))
      ((L.limit.conjugate.probability ⟨s, hwin hsc⟩).map (C'.embedding none ⟨s, hc'.2⟩)) ≤ e :=
    hμe hsn (hwin hsc) hc'
  have e2 : wassersteinOnePrimal
      (((pairFamily L.toSmoothSeq Tinf L.limit (some m)).flow.kernelProbability ⟨s, hsn⟩
        (X (some m)).time hst.le (X (some m)).point).map (C'.embedding (some m) ⟨s, hc'.1⟩))
      ((L.flow.kernelProbability ⟨s, hwin hsc⟩ (X none).time (hs.2.trans hbt).le
        (X none).point).map (C'.embedding none ⟨s, hc'.2⟩)) ≤ e :=
    hye ⟨hsn, hst⟩ (hywin hsc) hc'
  refine ⟨s, hs, m, hBn (κ (ψ k)), hsn, hst, ?_, ?_⟩
  · exact (wassersteinOnePrimal_le_add_map_costs _ _ _ _ hi hj).trans
      (add_le_add le_rfl (add_le_add e1 e2))
  · exact (wassersteinOnePrimal_le_add_map_costs _ _ _ _ hj hi).trans
      (add_le_add le_rfl (add_le_add ((wassersteinOnePrimal_comm _ _).trans_le e1)
        ((wassersteinOnePrimal_comm _ _).trans_le e2)))

/-- **`Lem_conv_P_star` at an interior point.** See the module docstring. -/
theorem NoncollapsedRFLimit.eventually_interior_wasserstein_lt {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {J : Set ℝ}
    (X : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (hc : L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J)
    {a b : ℝ} (hab : a < b) (hwin : Icc a b ⊆ L.limit.times) (hbt : b < ((X none).time : ℝ)) :
    ∀ᶠ k in atTop, ∀ (s : (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
      (s : ℝ) ≤ a → ∀ hs : s ≤ (X (some k)).time,
        wassersteinOnePrimal
          ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).conjugate.probability s)
          ((pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow.kernelProbability s
            (X (some k)).time hs (X (some k)).point) <
        wassersteinOnePrimal
          (L.limit.conjugate.probability ⟨b, hwin (right_mem_Icc.2 hab.le)⟩)
          (L.flow.kernelProbability ⟨b, hwin (right_mem_Icc.2 hab.le)⟩ (X none).time hbt.le
            (X none).point) + 2 := by
  by_contra hbad
  rw [not_eventually] at hbad
  obtain ⟨s, hs, m, hBm, hsn, hst, hup, -⟩ :=
    L.exists_interior_good_time X hc hab hwin hbt hbad (e := 2⁻¹) (by norm_num)
  simp only [not_forall, not_lt] at hBm
  obtain ⟨s₀, hs₀a, hs₀, hW3⟩ := hBm
  have hmono := conjugate_kernel_wassersteinOnePrimal_mono
    (pairFamily L.toSmoothSeq Tinf L.limit (some m)).flow
    (pairFamily L.toSmoothSeq Tinf L.limit (some m)).conjugate s₀ ⟨s, hsn⟩ (X (some m)).time
    (show (s₀ : ℝ) ≤ s from hs₀a.trans hs.1.le) hst.le (X (some m)).point
  have hmonoL := conjugate_kernel_wassersteinOnePrimal_mono L.flow L.limit.conjugate
    ⟨s, hwin (Ioo_subset_Icc_self hs)⟩ ⟨b, hwin (right_mem_Icc.2 hab.le)⟩ (X none).time
    (show s ≤ b from hs.2.le) hbt.le (X none).point
  have hfin := L.row_wasserstein_ne_top m s₀ (X (some m)).time hs₀ (X (some m)).point
  have hLb := ne_top_of_le_ne_top hfin (le_self_add.trans hW3)
  have hle := hW3.trans (hmono.trans (hup.trans (add_le_add hmonoL le_rfl)))
  rw [ENNReal.inv_two_add_inv_two] at hle
  have h21 := (ENNReal.add_le_add_iff_left hLb).1 hle
  norm_num at h21

/-- **The limit term of `eventually_interior_wasserstein_lt` is finite**: at a limit time
`b < t₁`, `d_{W_1}(μ_{∞,b}, ν_{x₁;b}) < ∞`. At a good time `s ∈ (b, (b + t₁)/2)` it is within
`2` of a finite row distance (`row_wasserstein_ne_top`), and it is nondecreasing in time. -/
theorem NoncollapsedRFLimit.interior_limit_wasserstein_ne_top {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {J : Set ℝ}
    (X : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (hc : L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J)
    {b : ℝ} (hb : b ∈ L.limit.times) (hbt : b < ((X none).time : ℝ)) :
    wassersteinOnePrimal (L.limit.conjugate.probability ⟨b, hb⟩)
      (L.flow.kernelProbability ⟨b, hb⟩ (X none).time hbt.le (X none).point) ≠ ∞ := by
  have ht₁ : ((X none).time : ℝ) ∈ L.limit.times := (X none).time.2
  have hwin : Icc b ((b + (X none).time) / 2) ⊆ L.limit.times := fun r hr =>
    L.ordConnected.out hb ht₁ ⟨hr.1, by linarith [hr.2]⟩
  obtain ⟨s, hs, m, -, hsn, hst, -, hdown⟩ := L.exists_interior_good_time X hc
    (by linarith) hwin (by linarith) (B := fun _ => True) (Frequently.of_forall fun _ => trivial)
    (e := 1) one_pos
  have hmonoL := conjugate_kernel_wassersteinOnePrimal_mono L.flow L.limit.conjugate
    ⟨b, hb⟩ ⟨s, hwin (Ioo_subset_Icc_self hs)⟩ (X none).time (show b ≤ s from hs.1.le)
    (hs.2.trans (by linarith)).le (X none).point
  refine ne_top_of_le_ne_top ?_ (hmonoL.trans hdown)
  exact ENNReal.add_ne_top.2 ⟨L.row_wasserstein_ne_top m _ _ hst.le _, by norm_num⟩

/-- **The uniform Nash floor at row points close to the conjugate heat flow, for any bound
`D` and anchor time `t₀`** (Bamler III, l.663–665 and `Prop_NN_variation_bound`; Bamler I,
Corollary 5.11 and Proposition 5.2). `exists_row_nashFloor` is the case `D = 3`, `t₀ = 0`. Fix
`τ > 0` and `a' < t₀ - τ`, put `r = a' + (t₀ - a')/2`. There is one `Y`, depending on `τ`, `a'`,
`t₀` and `D`, such that on every row `k` with `a'` a row time, every point `(y, t)` with `t > r`,
`a' + (t₀ - τ - a')/2 ≤ t - τ` and `d_{W_1}(μ_{k, r}, ν_{y,t; r}) < D` has `𝒩_{y,t}(τ) ≥ -Y`. -/
theorem NoncollapsedRFLimit.exists_row_nashFloor_of_lt_at {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {τ t₀ a' : ℝ} (hτ : 0 < τ)
    (ha't : a' < t₀ - τ) (D : ℝ≥0) :
    ∃ Y : ℝ, ∀ (k : ℕ) (t : limitTimes (L.toSmoothSeq.T k)) (y : L.toSmoothSeq.M k),
      a' ∈ limitTimes (L.toSmoothSeq.T k) → a' + (t₀ - τ - a') / 2 ≤ (t : ℝ) - τ →
      a' + (t₀ - a') / 2 < (t : ℝ) →
      (∀ (s : limitTimes (L.toSmoothSeq.T k)) (hs : s ≤ t), (s : ℝ) = a' + (t₀ - a') / 2 →
        wassersteinOnePrimal ((L.toSmoothSeq.μ k).probability s)
          ((L.toSmoothSeq.rowFlow k).kernelProbability s t hs y) < (D : ℝ≥0∞)) →
      -Y ≤ pointedNashEntropy (L.g k) (L.K k) ((t : ℝ) - τ) t y := by
  have hτ₀ := L.τ₀_pos
  set d : ℝ := t₀ - a' with hd_def
  have hd : τ < d := by rw [hd_def]; linarith
  set rW : ℝ := a' + d / 2 with hrW
  -- the constants
  set nn : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) with hnn
  set c : ℝ := (t₀ - τ - a') / 2 with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  let δ : ℝ≥0 := ⟨min (τ₀ / 2) (d / 8), le_min (by linarith) (by linarith)⟩
  have hδ : (0 : ℝ) < δ := lt_min (by linarith) (by linarith)
  have hδτ₀ : (δ : ℝ) ≤ τ₀ / 2 := min_le_left _ _
  have hδd : (δ : ℝ) ≤ d / 8 := min_le_right _ _
  set σ : ℝ := min (δ : ℝ) τ with hσ_def
  have hσ : 0 < σ := lt_min hδ hτ
  have hσδ : σ ≤ δ := min_le_left _ _
  have hστ : σ ≤ τ := min_le_right _ _
  set Rmin : ℝ := -nn / (2 * c) with hRmin
  let A : ℝ≥0 := 1 + D
  have hA_eq : ((A : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 1 + D := by simp [A]
  let Tmax : ℝ≥0 := (-rW).toNNReal
  refine ⟨waitingTransportNashBudget (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) (Y₀ + 1)
      (A / NNReal.sqrt δ) (Tmax / δ) +
    nn / 2 * Real.log (τ / σ * (1 - 2 * Rmin / nn * (τ - σ))), ?_⟩
  intro k t y hak hroom hkr hkA
  have htk : (t : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) := t.2
  -- the pole, after `t`
  have hneg : max (-τ₀ / 2) (t : ℝ) < 0 := max_lt (by linarith) t.2.1
  obtain ⟨tp₀, yp₀, htp⟩ := box210RowPole L.toSmoothSeq k hτ₀ (L.τ₀_lt k) hneg one_pos
  have htk_le : (t : ℝ) ≤ tp₀ := (le_max_right _ _).trans htp.1
  have hrT : rW ≤ tp₀ := hkr.le.trans htk_le
  have htp_low : -τ₀ / 2 ≤ (tp₀ : ℝ) := (le_max_left _ _).trans htp.1
  let Tm : ℝ≥0 := ((tp₀ : ℝ) - rW).toNNReal
  have hTm : (tp₀ : ℝ) - (Tm : ℝ) = rW := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hrT)]
    ring
  have hwinr : Icc a' (t : ℝ) ⊆ limitTimes (L.toSmoothSeq.T k) := fun r hr =>
    (limitTimes_ordConnected _).out hak htk hr
  have haP : (tp₀ : ℝ) - (Tm : ℝ) ∈ limitTimes (L.toSmoothSeq.T k) := by
    rw [hTm]
    exact hwinr ⟨by rw [hrW, hd_def]; linarith, hkr.le⟩
  have hle : (⟨_, haP⟩ : limitTimes (L.toSmoothSeq.T k)) ≤ t :=
    show (tp₀ : ℝ) - (Tm : ℝ) ≤ t by rw [hTm]; exact hkr.le
  have hsT : (⟨_, haP⟩ : limitTimes (L.toSmoothSeq.T k)) ≤ tp₀ :=
    show (tp₀ : ℝ) - (Tm : ℝ) ≤ tp₀ from sub_le_self _ Tm.coe_nonneg
  have hW1 := hkA ⟨_, haP⟩ hle hTm
  have hW2 := wassersteinOnePrimal_kernel_kernel_lt_of_dirac (L.toSmoothSeq.rowFlow k)
    (L.toSmoothSeq.μ k) ⟨_, haP⟩ t (tp₀) hle hsT y (yp₀)
    ENNReal.ofReal_ne_top htp.2.2.1 hW1
  -- Bamler I, Corollary 5.11 at the scale `σ`
  set aS : ℝ := min a' (-τ₀) with haS_def
  have hτ₀k : -τ₀ ∈ limitTimes (L.toSmoothSeq.T k) :=
    ⟨by linarith, by rw [neg_neg]; exact L.τ₀_lt k⟩
  have haS : aS ∈ limitTimes (L.toSmoothSeq.T k) := by
    rcases min_choice a' (-τ₀) with h | h <;> rw [haS_def, h]
    · exact hak
    · exact hτ₀k
  have hslab : Icc aS (tp₀ : ℝ) ⊆ (L.rowTimeInterval k).carrier := fun r hr =>
    (limitTimes_ordConnected _).out haS (tp₀).2 hr
  have hwait : aS ≤ (tp₀ : ℝ) - Tm - 2 * (δ : ℝ) := by
    rw [hTm, hrW]
    linarith [min_le_left a' (-τ₀)]
  have hρ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have hN : -(Y₀ + 1) ≤ pointedNashEntropy (L.rowSolution k).base.metric (L.K k)
      ((tp₀ : ℝ) - ((tp₀ : ℝ) + τ₀)) (tp₀) (yp₀) := by
    rw [show (tp₀ : ℝ) - ((tp₀ : ℝ) + τ₀) = -τ₀ by ring]
    have h1 := htp.2.2.2
    have h2 := L.noncollapsed k
    change -(Y₀ + 1) ≤ pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k) (-τ₀)
      (tp₀) (yp₀)
    linarith
  have hN5 := pointedNashEntropy_ge_of_original_parabolicNeighborhood (L.rowSolution k)
    (limitTimes_ordConnected _) interior_subset (L.toSmoothSeq.isRicciFlowOn k)
    (L.toSmoothSeq.isKernel k) (tp₀) t A Tm δ (by exact_mod_cast hδ)
    (τ₀ := (tp₀ : ℝ) + τ₀) hslab hwait (by linarith [htp_low])
    (by linarith [min_le_right a' (-τ₀)])
    hρ (by rw [hsq]; exact hσδ) (yp₀) y
    ⟨show (tp₀ : ℝ) - (Tm : ℝ) ≤ t from hle, by simpa using htk_le,
      hW2.trans_eq hA_eq.symm⟩ hN
  rw [hsq] at hN5
  have hmono : Tm / δ ≤ Tmax / δ := by
    gcongr
    exact Real.toNNReal_le_toNNReal (by linarith [(tp₀).2.1])
  have hbud := waitingTransportNashBudget_mono (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (Y₀ + 1) (A / NNReal.sqrt δ) hmono
  -- the two-scale bound from `σ` to `τ`
  have hwin2 : Icc ((t : ℝ) - τ) t ⊆ limitTimes (L.toSmoothSeq.T k) :=
    fun r hr => hwinr ⟨by linarith [hr.1], hr.2⟩
  have hP := pointedNashBasicProperties_on_interval (L.toSmoothSeq.isRicciFlowOn k)
    (L.toSmoothSeq.isKernel k) (sub_lt_self _ hτ) hwin2 y
  have hR : ∀ s ∈ Icc ((t : ℝ) - τ) ((t : ℝ) - σ), ∀ y,
      Rmin ≤ metricScalarAt (L.toSmoothSeq.g k s) y := fun s hs y =>
    scalar_ge_of_past_room (L.toSmoothSeq.isRicciFlowOn k) hc (by linarith [hs.1])
      (fun r hr => hwinr ⟨hr.1, by linarith [hr.2, hs.2]⟩) y
  obtain ⟨-, h2, -⟩ := hP.two_scale σ τ Rmin hσ hστ (by linarith) hR
  change -(Y₀ + 1) ≤ _ at hN
  change _ ≤ pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k) _ _ _ at hN5
  change _ ≤ pointedNashEntropy (L.toSmoothSeq.g k) (L.toSmoothSeq.K k) _ _ _
  linarith


/-- **`exists_row_nashFloor` with any bound `D`** (the case `t₀ = 0` of
`exists_row_nashFloor_of_lt_at`). -/
theorem NoncollapsedRFLimit.exists_row_nashFloor_of_lt {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {τ a' : ℝ} (hτ : 0 < τ)
    (ha't : a' < -τ) (D : ℝ≥0) :
    ∃ Y : ℝ, ∀ (k : ℕ) (t : limitTimes (L.toSmoothSeq.T k)) (y : L.toSmoothSeq.M k),
      a' ∈ limitTimes (L.toSmoothSeq.T k) → a' + (-τ - a') / 2 ≤ (t : ℝ) - τ →
      a' + -a' / 2 < (t : ℝ) →
      (∀ (s : limitTimes (L.toSmoothSeq.T k)) (hs : s ≤ t), (s : ℝ) = a' + -a' / 2 →
        wassersteinOnePrimal ((L.toSmoothSeq.μ k).probability s)
          ((L.toSmoothSeq.rowFlow k).kernelProbability s t hs y) < (D : ℝ≥0∞)) →
      -Y ≤ pointedNashEntropy (L.g k) (L.K k) ((t : ℝ) - τ) t y := by
  obtain ⟨Y, hY⟩ := L.exists_row_nashFloor_of_lt_at hτ (t₀ := 0) (by rw [zero_sub]; exact ha't) D
  refine ⟨Y, fun k t y hak hroom hkr hkA => hY k t y hak ?_ ?_ fun s hs hsr => hkA s hs ?_⟩
  · rw [zero_sub]; exact hroom
  · rw [zero_sub]; exact hkr
  · rw [hsr, zero_sub]

/-- **The uniform Nash floor at row points converging to an interior point** (Bamler III,
l.663–665 with `Lem_conv_P_star` at `x₁`): if `(x'_k, t'_k) → (x₁, t₁)` within `L.C` and
`t₁ - τ` is a limit time, then `𝒩_{x'_k, t'_k}(τ) ≥ -Y` eventually. From
`eventually_interior_wasserstein_lt`, `interior_limit_wasserstein_ne_top` and
`exists_row_nashFloor_of_lt_at` at `t₀ = t₁`. -/
theorem NoncollapsedRFLimit.eventually_interior_nashFloor {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) {J : Set ℝ}
    (X : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.SpaceTime)
    (hc : L.C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J)
    {τ : ℝ} (hτ : 0 < τ) (hb : ((X none).time : ℝ) - τ ∈ L.limit.times) :
    ∃ Y : ℝ, ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (L.g k) (L.K k) (((X (some k)).time : ℝ) - τ) (X (some k)).time
        (X (some k)).point.val := by
  have ht₁ : ((X none).time : ℝ) ∈ L.limit.times := (X none).time.2
  set t₁ : ℝ := ((X none).time : ℝ) with ht₁_def
  obtain ⟨a', ha', ha't⟩ := limitTimes_leftOpen Tinf _ (L.limit.subset hb)
  set rW : ℝ := a' + (t₁ - a') / 2 with hrW
  set bW : ℝ := a' + 3 * (t₁ - a') / 4 with hbW
  have hrb : rW < bW := by rw [hrW, hbW]; linarith
  have hbt : bW < t₁ := by rw [hbW]; linarith
  have hwinL : Icc rW bW ⊆ L.limit.times := fun r hr =>
    L.ordConnected.out (L.fullyDefined ha') ht₁ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hbL : bW ∈ L.limit.times := hwinL (right_mem_Icc.2 hrb.le)
  have hLb := L.interior_limit_wasserstein_ne_top X hc hbL hbt
  set Lb := wassersteinOnePrimal (L.limit.conjugate.probability ⟨bW, hbL⟩)
    (L.flow.kernelProbability ⟨bW, hbL⟩ (X none).time hbt.le (X none).point) with hLb_def
  obtain ⟨Y, hY⟩ := L.exists_row_nashFloor_of_lt_at hτ (t₀ := t₁) ha't (Lb.toNNReal + 2)
  have hA := L.eventually_interior_wasserstein_lt X hc hrb hwinL hbt
  have haa : Icc a' a' ⊆ (none : Option ℕ).elim (limitTimes Tinf)
      (fun i => limitTimes (L.toSmoothSeq.T i)) := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact ha'
  have hev_a : ∀ᶠ k in atTop, a' ∈ limitTimes (L.toSmoothSeq.T k) :=
    (L.converges a' a' haa).2.1.mono fun _ hk => hk.1 (left_mem_Icc.2 le_rfl)
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 t₁) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hc).1
  have hev_room : ∀ᶠ k in atTop, a' + (t₁ - τ - a') / 2 ≤ ((X (some k)).time : ℝ) - τ := by
    have hlt : a' + (t₁ - τ - a') / 2 < t₁ - τ := by linarith
    filter_upwards [(hTt.sub_const τ).eventually (lt_mem_nhds hlt)] with k hk
    exact hk.le
  have hrt : rW < t₁ := by rw [hrW]; linarith
  have hD : ((Lb.toNNReal + 2 : ℝ≥0) : ℝ≥0∞) = Lb + 2 := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hLb]
    rfl
  refine ⟨Y, ?_⟩
  filter_upwards [hA, hev_a, hev_room, hTt.eventually (lt_mem_nhds hrt)]
    with k hkA hak hroom hkr
  refine hY k (X (some k)).time (X (some k)).point.val hak hroom hkr fun s hs hsr => ?_
  rw [hD]
  exact (wassersteinOnePrimal_support_conjugate_kernel (L.toSmoothSeq.μ k) _ _ hs
    (X (some k)).point).symm.trans_lt (hkA s hsr.le hs)

end RicciFlow.Bamler.Structure
