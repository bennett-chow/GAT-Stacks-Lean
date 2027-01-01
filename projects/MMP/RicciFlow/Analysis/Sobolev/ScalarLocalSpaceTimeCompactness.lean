/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionTimeTranslation
import RicciFlow.Analysis.Sobolev.ScalarH1CompactCutoff
import DifferentialGeometry.Analysis.Integration.Lp.Steklov
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Group.Prod

/-!
# Local space-time compactness of scalar weak evolutions

Finite spatial-rank projections and averages on finite time partitions produce strong
local physical L² subsequences on the original time slab.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma average_sq_bound {α L : Type*} [MeasurableSpace α]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {μ : Measure α} {s : Set α} (h0 : μ s ≠ 0) (ht : μ s ≠ ⊤)
    {f : α → L} (hf : MemLp f 2 (μ.restrict s)) :
    ‖⨍ t in s, f t ∂μ‖ ^ 2 ≤ ⨍ t in s, ‖f t‖ ^ 2 ∂μ := by
  let : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using ht.lt_top⟩
  have hc : ConvexOn ℝ (univ : Set L) (fun x => ‖x‖ ^ 2) :=
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2)
  exact hc.map_set_average_le (continuous_norm.pow 2).continuousOn isClosed_univ
    h0 ht (ae_of_all _ fun _ => mem_univ _) (hf.integrable (by norm_num))
    (hf.integrable_norm_pow (by norm_num))

private lemma average_sub_sq_bound {α L : Type*} [MeasurableSpace α]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {μ : Measure α} {s : Set α} (h0 : μ s ≠ 0) (ht : μ s ≠ ⊤)
    {f : α → L} (hf : MemLp f 2 (μ.restrict s)) (y : L) :
    ‖y - ⨍ t in s, f t ∂μ‖ ^ 2 ≤ ⨍ t in s, ‖y - f t‖ ^ 2 ∂μ := by
  let : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using ht.lt_top⟩
  have hy : MemLp (fun _ : α => y) 2 (μ.restrict s) := memLp_const y
  have he : (⨍ t in s, y - f t ∂μ) = y - ⨍ t in s, f t ∂μ := by
    simpa only [Pi.sub_apply, setAverage_const h0 ht] using
      average_sub (hy.integrable (by norm_num)) (hf.integrable (by norm_num))
  simpa only [Pi.sub_apply, he] using average_sq_bound h0 ht (hy.sub hf)

private lemma time_lp_norm_sq {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] {ν : Measure ℝ} (f : Lp L 2 ν) :
    ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_self_eq_norm_sq _)

private lemma continuous_indicator {α L : Type*} [MeasurableSpace α]
    [NormedAddCommGroup L] {μ : Measure α} {s : Set α}
    (hs : MeasurableSet s) (ht : μ s ≠ ⊤) :
    Continuous (fun c : L => indicatorConstLp (μ := μ) 2 hs ht c) := by
  let C : ℝ≥0 := ⟨μ.real s ^ (1 / (2 : ℝ)), by positivity⟩
  apply LipschitzWith.continuous (K := C)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, indicatorConstLp_sub, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, dist_eq_norm]
  exact (mul_comm _ _).le

private lemma totallyBounded_of_compact_approximations {Y : Type*} [PseudoMetricSpace Y]
    {s : Set Y} (h : ∀ ε > (0 : ℝ), ∃ t : Set Y, IsCompact t ∧
      ∀ x ∈ s, ∃ y ∈ t, dist x y < ε) : TotallyBounded s := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨t, ht, ha⟩ := h (ε / 2) (by positivity)
  obtain ⟨c, _, hc, hcover⟩ := ht.finite_cover_balls (show 0 < ε / 2 by positivity)
  refine ⟨c, hc, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := ha x hx
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
  apply mem_iUnion₂.mpr ⟨z, hz, ?_⟩
  exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle x y z)
    (by have hh := Metric.mem_ball.mp hyz; linarith))

private def cellAverageMap {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] [CompleteSpace L] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (s : Set ℝ) (hs : MeasurableSet s) : Lp L 2 ν →L[ℝ] L :=
  (ν.real s)⁻¹ • (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing ν 2 2
    (indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ))

private lemma cellAverageMap_apply {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] [CompleteSpace L] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (s : Set ℝ) (hs : MeasurableSet s) (f : Lp L 2 ν) :
    cellAverageMap ν s hs f = ⨍ t in s, f t ∂ν := by
  rw [cellAverageMap, smul_apply,
    ContinuousLinearMap.lpPairing_eq_integral, setAverage_eq]
  congr 1
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
    (hμs := measure_ne_top ν s) (c := (1 : ℝ))] with t ht
  rw [ContinuousLinearMap.lsmul_apply, ht]
  by_cases hts : t ∈ s <;> simp [hts]

private lemma cell_step_compact {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] [CompleteSpace L] (ν : Measure ℝ) [IsFiniteMeasure ν]
    {m : ℕ} (s : Fin m → Set ℝ) (hs : ∀ i, MeasurableSet (s i))
    (P : L →L[ℝ] L) [FiniteDimensional ℝ P.range] (R : ℝ) :
    ∃ t : Set (Lp L 2 ν), IsCompact t ∧ ∀ f : Lp L 2 ν, ‖f‖ ≤ R →
      (∑ i, indicatorConstLp 2 (hs i) (measure_ne_top ν (s i))
        (P (⨍ r in s i, f r ∂ν))) ∈ t := by
  classical
  let B := fun i => ‖P‖ * ‖cellAverageMap (L := L) ν (s i) (hs i)‖ * R
  let D : Set (Fin m → P.range) := Set.pi univ (fun i => Metric.closedBall 0 (B i))
  let S : (Fin m → P.range) → Lp L 2 ν := fun c =>
    ∑ i, indicatorConstLp 2 (hs i) (measure_ne_top ν (s i)) (c i : L)
  have hS : Continuous S := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_indicator (hs i) (measure_ne_top ν (s i))).comp
      (continuous_subtype_val.comp (continuous_apply i))
  have hD : IsCompact D := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  refine ⟨S '' D, hD.image hS, ?_⟩
  intro f hf
  let c : Fin m → P.range := fun i => ⟨P (cellAverageMap ν (s i) (hs i) f), ⟨_, rfl⟩⟩
  have hc : c ∈ D := by
    intro i _
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖P (cellAverageMap ν (s i) (hs i) f)‖ ≤ B i
    exact (P.le_opNorm _).trans (by
      apply le_trans (mul_le_mul_of_nonneg_left
        ((cellAverageMap ν (s i) (hs i)).le_opNorm f) (norm_nonneg P))
      dsimp only [B]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hf (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine ⟨c, hc, ?_⟩
  simp only [S, c, cellAverageMap_apply]

private def orderedBand (lo hi δ : ℝ) : Set (ℝ × ℝ) :=
  {p | lo ≤ p.1 ∧ p.2 ≤ hi ∧ p.1 ≤ p.2 ∧ p.2 - p.1 ≤ δ}

private lemma measurableSet_orderedBand (lo hi δ : ℝ) :
    MeasurableSet (orderedBand lo hi δ) := by
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_snd measurable_const).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)))

private lemma lintegral_ordered_band (lo hi δ : ℝ)
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ p in orderedBand lo hi δ, q p ∂((volume : Measure ℝ).prod volume)) =
      ∫⁻ h in Icc 0 δ, ∫⁻ r in Icc lo (hi - h), q (r, r + h) := by
  classical
  let B := orderedBand lo hi δ
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, p.2 + p.1)
  have hm : MeasurePreserving T ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod volume) := measurePreserving_prod_add_swap volume volume
  have hT : Measurable T := measurable_snd.prodMk (measurable_snd.add measurable_fst)
  have hB := measurableSet_orderedBand lo hi δ
  rw [← lintegral_indicator hB, ← hm.lintegral_comp (hq.indicator hB)]
  change (∫⁻ p, (B.indicator q ∘ T) p ∂((volume : Measure ℝ).prod volume)) = _
  rw [lintegral_prod (B.indicator q ∘ T) ((hq.indicator hB).comp hT).aemeasurable]
  simp only [Function.comp_apply]
  have he (h r : ℝ) : B.indicator q (T (h, r)) =
      (Icc 0 δ).indicator (fun h => (Icc lo (hi - h)).indicator
        (fun r => q (r, r + h)) r) h := by
    have hb : T (h, r) ∈ B ↔ h ∈ Icc 0 δ ∧ r ∈ Icc lo (hi - h) := by
      dsimp [B, orderedBand, T]
      constructor
      · rintro ⟨hl, hh, h0, hd⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨hl, by linarith⟩⟩
      · rintro ⟨⟨h0, hd⟩, hl, hh⟩
        exact ⟨hl, by linarith, by linarith, by linarith⟩
    by_cases h0 : h ∈ Icc 0 δ <;> by_cases hr : r ∈ Icc lo (hi - h) <;>
      simp [hb, h0, hr, T]
  simp_rw [he]
  have ho (h : ℝ) :
      (∫⁻ r, (Icc 0 δ).indicator (fun h => (Icc lo (hi - h)).indicator
        (fun r => q (r, r + h)) r) h) =
      (Icc 0 δ).indicator (fun h => ∫⁻ r in Icc lo (hi - h), q (r, r + h)) h := by
    by_cases hh : h ∈ Icc 0 δ
    · simp only [indicator_of_mem hh]
      exact lintegral_indicator measurableSet_Icc _
    · simp [hh]
  simp_rw [ho]
  exact lintegral_indicator measurableSet_Icc _

private lemma cell_pair_bound {m : ℕ} (lo hi δ : ℝ)
    (s : Fin m → Set ℝ) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (hsub : ∀ i, s i ⊆ Icc lo hi)
    (hdiam : ∀ i, ∀ x ∈ s i, ∀ y ∈ s i, |y - x| ≤ δ)
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q) (hqs : ∀ p, q p.swap = q p) :
    (∑ i, ∫⁻ p in s i ×ˢ s i, q p ∂((volume : Measure ℝ).prod volume)) ≤
      2 * ∫⁻ h in Icc 0 δ, ∫⁻ r in Icc lo (hi - h), q (r, r + h) := by
  classical
  let B := orderedBand lo hi δ
  have hp : Pairwise (Disjoint on fun i => s i ×ˢ s i) :=
    fun i j hij => Set.disjoint_prod.mpr (Or.inl (hd hij))
  have hU : (⋃ i, s i ×ˢ s i) ⊆ B ∪ Prod.swap ⁻¹' B := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    have h1 := hsub i hi.1
    have h2 := hsub i hi.2
    have hδ := hdiam i p.1 hi.1 p.2 hi.2
    rcases le_total p.1 p.2 with hle | hle
    · left
      exact ⟨h1.1, h2.2, hle, (le_abs_self _).trans hδ⟩
    · right
      change p.swap ∈ B
      refine ⟨h2.1, h1.2, hle, ?_⟩
      change p.1 - p.2 ≤ δ
      have hh := (neg_le_abs (p.2 - p.1)).trans hδ
      linarith
  have he : (∫⁻ p in Prod.swap ⁻¹' B, q p ∂((volume : Measure ℝ).prod volume)) =
      ∫⁻ p in B, q p ∂((volume : Measure ℝ).prod volume) := by
    have hh := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).setLIntegral_comp_preimage
      (measurableSet_orderedBand lo hi δ) hq
    simpa only [hqs] using hh
  calc
    _ = ∫⁻ p in ⋃ i, s i ×ˢ s i, q p ∂((volume : Measure ℝ).prod volume) := by
      rw [lintegral_iUnion (fun i => (hs i).prod (hs i)) hp, tsum_fintype]
    _ ≤ ∫⁻ p in B ∪ Prod.swap ⁻¹' B, q p ∂((volume : Measure ℝ).prod volume) :=
      lintegral_mono_set hU
    _ ≤ (∫⁻ p in B, q p ∂((volume : Measure ℝ).prod volume)) +
        ∫⁻ p in Prod.swap ⁻¹' B, q p ∂((volume : Measure ℝ).prod volume) :=
      lintegral_union_le _ _ _
    _ = _ := by rw [he, ← two_mul, lintegral_ordered_band lo hi δ q hq]

private lemma cell_pair_rate {m : ℕ} (lo hi δ D : ℝ)
    (s : Fin m → Set ℝ) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (hsub : ∀ i, s i ⊆ Icc lo hi)
    (hdiam : ∀ i, ∀ x ∈ s i, ∀ y ∈ s i, |y - x| ≤ δ)
    (q : ℝ × ℝ → ℝ≥0∞) (hq : Measurable q) (hqs : ∀ p, q p.swap = q p)
    (hrate : ∀ h ∈ Icc 0 δ, (∫⁻ r in Icc lo (hi - h), q (r, r + h)) ≤
      ENNReal.ofReal D * ENNReal.ofReal δ) :
    (∑ i, ∫⁻ p in s i ×ˢ s i, q p ∂((volume : Measure ℝ).prod volume)) ≤
      2 * ENNReal.ofReal D * ENNReal.ofReal δ ^ 2 := by
  apply (cell_pair_bound lo hi δ s hs hd hsub hdiam q hq hqs).trans
  calc
    _ ≤ 2 * ∫⁻ _h in Icc (0 : ℝ) δ, ENNReal.ofReal D * ENNReal.ofReal δ := by
      exact mul_le_mul_right (setLIntegral_mono measurable_const hrate) 2
    _ = _ := by simp only [lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero]; ring

private lemma cell_step_error {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] [CompleteSpace L] (ν : Measure ℝ) [IsFiniteMeasure ν]
    {m : ℕ} (s : Fin m → Set ℝ) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (hcover : ∀ᵐ t ∂ν, ∃ i, t ∈ s i)
    {δ : ℝ} (hδ : 0 < δ) (hmass : ∀ i, ν.real (s i) = δ) (f : Lp L 2 ν) :
    ENNReal.ofReal (‖f - ∑ i, indicatorConstLp 2 (hs i) (measure_ne_top ν (s i))
      (⨍ r in s i, f r ∂ν)‖ ^ 2) ≤
      ENNReal.ofReal δ⁻¹ * ∑ i, ∫⁻ t in s i, ∫⁻ r in s i,
        ENNReal.ofReal (‖f t - f r‖ ^ 2) ∂ν ∂ν := by
  classical
  let a := fun i => ⨍ r in s i, f r ∂ν
  let v : Lp L 2 ν := ∑ i, indicatorConstLp 2 (hs i) (measure_ne_top ν (s i)) (a i)
  let q := fun p : ℝ × ℝ => ENNReal.ofReal (‖f p.1 - f p.2‖ ^ 2)
  have hq : Measurable q :=
    (((Lp.stronglyMeasurable f).comp_measurable measurable_fst).sub
      ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)).norm.measurable.pow_const 2
      |>.ennreal_ofReal
  let g := fun i t => ENNReal.ofReal δ⁻¹ * ∫⁻ r in s i, q (t, r) ∂ν
  have hg (i : Fin m) : Measurable (g i) :=
    measurable_const.mul (hq.lintegral_prod_right')
  have hzero (i : Fin m) : ν (s i) ≠ 0 := by
    intro hz
    have hh := hmass i
    simp only [measureReal_def, hz, ENNReal.toReal_zero] at hh
    linarith
  have hj (i : Fin m) (t : ℝ) : ENNReal.ofReal (‖f t - a i‖ ^ 2) ≤ g i t := by
    have hf := (Lp.memLp f).restrict (s i)
    have hy : MemLp (fun _ : ℝ => f t) 2 (ν.restrict (s i)) := memLp_const _
    have hh := ENNReal.ofReal_le_ofReal (average_sub_sq_bound (hzero i)
      (measure_ne_top ν (s i)) hf (f t))
    have he : ENNReal.ofReal (⨍ r in s i, ‖f t - f r‖ ^ 2 ∂ν) = g i t := by
      have hfi : Integrable (fun r => ‖f t - f r‖ ^ 2) (ν.restrict (s i)) :=
        (hy.sub hf).integrable_norm_pow (by norm_num)
      rw [setAverage_eq, hmass i, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le),
        ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun r => sq_nonneg ‖f t - f r‖)]
    exact hh.trans_eq he
  have hv : ∀ᵐ t ∂ν, ∀ i, t ∈ s i → v t = a i := by
    have hc : ∀ᵐ t ∂ν, ∀ i, (indicatorConstLp 2 (hs i)
        (measure_ne_top ν (s i)) (a i)) t = (s i).indicator (fun _ => a i) t :=
      ae_all_iff.mpr (fun i => indicatorConstLp_coeFn)
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i => indicatorConstLp 2 (hs i) (measure_ne_top ν (s i)) (a i)), hc] with t ht hc
    intro i hi
    change (∑ j, indicatorConstLp 2 (hs j) (measure_ne_top ν (s j)) (a j) : Lp L 2 ν) t = _
    rw [ht]
    rw [Finset.sum_eq_single i]
    · rw [hc i, indicator_of_mem hi]
    · intro j _ hji
      have hjt : t ∉ s j := fun hjt => Set.disjoint_left.mp (hd hji) hjt hi
      rw [hc j, indicator_of_notMem hjt]
    · simp
  have hpoint : ∀ᵐ t ∂ν, ENNReal.ofReal (‖(f - v) t‖ ^ 2) ≤
      ∑ i, (s i).indicator (g i) t := by
    filter_upwards [Lp.coeFn_sub f v, hv, hcover] with t ht hv hc
    obtain ⟨i, hi⟩ := hc
    rw [ht, Pi.sub_apply, hv i hi]
    exact (hj i t).trans ((by rw [indicator_of_mem hi] : g i t = (s i).indicator (g i) t).le.trans
      (Finset.single_le_sum (f := fun j : Fin m => (s j).indicator (g j) t)
        (fun _ _ => zero_le) (Finset.mem_univ i)))
  change ENNReal.ofReal (‖f - v‖ ^ 2) ≤ _
  rw [time_lp_norm_sq, ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp (f - v)).integrable_norm_pow (by norm_num)) (ae_of_all _ fun _ => sq_nonneg _)]
  apply (lintegral_mono_ae hpoint).trans_eq
  rw [lintegral_finsetSum Finset.univ (fun i _ => (hg i).indicator (hs i))]
  simp_rw [lintegral_indicator (hs _), g, lintegral_const_mul _ (hq.lintegral_prod_right')]
  rw [Finset.mul_sum]

private lemma equal_time_cells {lo hi : ℝ} (hlt : lo < hi) (n : ℕ) :
    let δ := (hi - lo) / (n + 1 : ℝ)
    ∃ s : Fin (n + 1) → Set ℝ,
      (∀ i, MeasurableSet (s i)) ∧ Pairwise (Disjoint on s) ∧
      (∀ i, s i ⊆ Icc lo hi) ∧
      (∀ i, ∀ x ∈ s i, ∀ y ∈ s i, |y - x| ≤ δ) ∧
      (∀ᵐ t ∂volume.restrict (Icc lo hi), ∃ i, t ∈ s i) ∧
      (∀ i, (volume.restrict (Icc lo hi)).real (s i) = δ) := by
  classical
  dsimp only
  let δ := (hi - lo) / (n + 1 : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
  let a := fun k : ℕ => lo + k * δ
  have ha0 : a 0 = lo := by simp [a]
  have haN : a (n + 1) = hi := by
    dsimp [a, δ]
    push_cast
    field_simp
    ring
  have ha : Monotone a := by
    intro i j hij
    change lo + (i : ℝ) * δ ≤ lo + (j : ℝ) * δ
    simpa only [add_comm] using add_le_add_left
      (mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ (j : ℝ) by exact_mod_cast hij) hδ.le) lo
  have hstep (i : ℕ) : a (i + 1) - a i = δ := by dsimp [a]; push_cast; ring
  let s := fun i : Fin (n + 1) => Ioc (a i) (a (i + 1))
  have hs (i : Fin (n + 1)) : MeasurableSet (s i) := measurableSet_Ioc
  have hsub (i : Fin (n + 1)) : s i ⊆ Icc lo hi := by
    intro x hx
    exact ⟨by rw [← ha0]; exact (ha (Nat.zero_le _)).trans hx.1.le,
      hx.2.trans (by rw [← haN]; exact ha (by omega))⟩
  refine ⟨s, hs, ?_, hsub, ?_, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h | h
    · have hh : a (i + 1) ≤ a j := ha (by omega)
      exact (not_lt_of_ge (hx.2.trans hh)) hy.1
    · have hh : a (j + 1) ≤ a i := ha (by omega)
      exact (not_lt_of_ge (hy.2.trans hh)) hx.1
  · intro i x hx y hy
    apply abs_le.mpr
    have hh := hstep i
    exact ⟨by linarith [hx.1, hx.2, hy.1, hy.2],
      by linarith [hx.1, hx.2, hy.1, hy.2]⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne lo)] with t ht hne
    have hmem : t ∈ Ioc (a 0) (a (n + 1)) := by
      rw [ha0, haN]
      exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), ht.2⟩
    obtain ⟨i, hi, hit⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc (n + 1) a hmem)
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, hit⟩
  · intro i
    rw [measureReal_def, Measure.restrict_apply (hs i), inter_eq_left.mpr (hsub i),
      Real.volume_Ioc, hstep, ENNReal.toReal_ofReal hδ.le]

private lemma cell_error_rate {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℝ L] [CompleteSpace L] {lo hi : ℝ}
    {m : ℕ} (s : Fin m → Set ℝ) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (hsub : ∀ i, s i ⊆ Icc lo hi)
    {δ D : ℝ} (hδ : 0 < δ) (hδT : δ ≤ hi - lo) (hD : 0 ≤ D)
    (hdiam : ∀ i, ∀ x ∈ s i, ∀ y ∈ s i, |y - x| ≤ δ)
    (hcover : ∀ᵐ t ∂volume.restrict (Icc lo hi), ∃ i, t ∈ s i)
    (hmass : ∀ i, (volume.restrict (Icc lo hi)).real (s i) = δ)
    (f : Lp L 2 (volume.restrict (Icc lo hi)))
    (hrate : ∀ h ∈ Icc 0 (hi - lo),
      (∫⁻ r in Icc lo (hi - h), ENNReal.ofReal (‖f (r + h) - f r‖ ^ 2)) ≤
        ENNReal.ofReal D * ENNReal.ofReal h) :
    ‖f - ∑ i, indicatorConstLp 2 (hs i)
      (measure_ne_top (volume.restrict (Icc lo hi)) (s i))
      (⨍ r in s i, f r ∂volume.restrict (Icc lo hi))‖ ^ 2 ≤ 2 * D * δ := by
  let ν := volume.restrict (Icc lo hi)
  let q := fun p : ℝ × ℝ => ENNReal.ofReal (‖f p.1 - f p.2‖ ^ 2)
  have hq : Measurable q :=
    (((Lp.stronglyMeasurable f).comp_measurable measurable_fst).sub
      ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)).norm.measurable.pow_const 2
      |>.ennreal_ofReal
  have hqs (p : ℝ × ℝ) : q p.swap = q p := by dsimp [q]; rw [norm_sub_rev]
  have hr (h : ℝ) (hh : h ∈ Icc 0 δ) :
      (∫⁻ r in Icc lo (hi - h), q (r, r + h)) ≤
        ENNReal.ofReal D * ENNReal.ofReal δ := by
    have hb := hrate h ⟨hh.1, hh.2.trans hδT⟩
    simp only [q, norm_sub_rev (f _) (f (_ + _))]
    exact hb.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hh.2) _)
  have hc := cell_pair_rate lo hi δ D s hs hd hsub hdiam q hq hqs hr
  have heq (i : Fin m) :
      (∫⁻ t in s i, ∫⁻ r in s i, q (t, r) ∂ν ∂ν) =
        ∫⁻ p in s i ×ˢ s i, q p ∂((volume : Measure ℝ).prod volume) := by
    dsimp only [ν]
    simp_rw [Measure.restrict_restrict_of_subset (hsub i)]
    exact (setLIntegral_prod q hq.aemeasurable).symm
  have he := cell_step_error ν s hs hd hcover hδ hmass f
  change ENNReal.ofReal _ ≤ ENNReal.ofReal δ⁻¹ * ∑ i,
    ∫⁻ t in s i, ∫⁻ r in s i, q (t, r) ∂ν ∂ν at he
  simp_rw [heq] at he
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * D * δ)).mp
  apply he.trans
  calc
    _ ≤ ENNReal.ofReal δ⁻¹ * (2 * ENNReal.ofReal D * ENNReal.ofReal δ ^ 2) :=
      mul_le_mul_right hc _
    _ = ENNReal.ofReal (2 * D * δ) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow hδ.le,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * D),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
      congr 1
      field_simp

private lemma shifted_ae_time {Y : Type*} [Zero Y] {f g : ℝ → Y}
    {lo hi h : ℝ} (hh : 0 ≤ h)
    (he : f =ᵐ[volume.restrict (Icc lo hi)] g) :
    (fun r => f (r + h)) =ᵐ[volume.restrict (Icc lo (hi - h))] (fun r => g (r + h)) := by
  have hz := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp he
  have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hz
  filter_upwards [ae_restrict_of_ae hshift, ae_restrict_mem measurableSet_Icc] with r hr hri
  have ht : r + h ∈ Icc lo hi := ⟨by linarith [hri.1], by linarith [hri.2]⟩
  simpa only [Function.comp_def, indicator_of_mem ht] using hr

private lemma projection_translation {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] {lo hi h : ℝ} (hh : 0 ≤ h)
    (P : L →L[ℝ] L) (hP : ‖P‖ ≤ 1) (f : Lp L 2 (volume.restrict (Icc lo hi))) :
    (∫⁻ r in Icc lo (hi - h), ENNReal.ofReal
      (‖P.compLp f (r + h) - P.compLp f r‖ ^ 2)) ≤
      ∫⁻ r in Icc lo (hi - h), ENNReal.ofReal (‖f (r + h) - f r‖ ^ 2) := by
  have hμ : volume.restrict (Icc lo (hi - h)) ≤ volume.restrict (Icc lo hi) :=
    Measure.restrict_mono (show Icc lo (hi - h) ⊆ Icc lo hi from
      fun r hr => ⟨hr.1, by linarith [hr.2]⟩) le_rfl
  apply lintegral_mono_ae
  filter_upwards [shifted_ae_time hh (P.coeFn_compLp' f),
    (P.coeFn_compLp' f).filter_mono (ae_mono hμ)] with r hr hs
  rw [hr, hs, ← map_sub]
  apply ENNReal.ofReal_le_ofReal
  have hnorm := (P.le_opNorm (f (r + h) - f r)).trans
    (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  simp only [one_mul] at hnorm
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private lemma average_compLp {L : Type*} [NormedAddCommGroup L]
    [NormedSpace ℝ L] [CompleteSpace L] (ν : Measure ℝ) [IsFiniteMeasure ν]
    (P : L →L[ℝ] L) (f : Lp L 2 ν) (s : Set ℝ) :
    (⨍ r in s, P.compLp f r ∂ν) = P (⨍ r in s, f r ∂ν) := by
  simp only [setAverage_eq, map_smul]
  congr 1
  rw [← P.integral_comp_comm (((Lp.memLp f).restrict s).integrable (by norm_num))]
  exact integral_congr_ae ((P.coeFn_compLp' f).filter_mono (ae_mono Measure.restrict_le_self))

private lemma compLp_difference {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] (ν : Measure ℝ)
    (K : X →L[ℝ] L) (P : L →L[ℝ] L) (f : Lp X 2 ν) :
    K.compLp f - P.compLp (K.compLp f) = (K - P.comp K).compLp f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (K.compLp f) (P.compLp (K.compLp f)), K.coeFn_compLp f,
    P.coeFn_compLp (K.compLp f), (K - P.comp K).coeFn_compLp f] with t ht hk hp he
  simp only [ht, Pi.sub_apply, hk, hp, he, sub_apply,
    ContinuousLinearMap.comp_apply]

private lemma compact_time_family {X L : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {lo hi : ℝ} (hlt : lo < hi) (K : X →L[ℝ] L)
    (hproj : ∀ ε > (0 : ℝ), ∃ P : L →L[ℝ] L,
      FiniteDimensional ℝ P.range ∧ ‖P‖ ≤ 1 ∧ ‖K - P.comp K‖ ≤ ε)
    (V : ℕ → Lp X 2 (volume.restrict (Icc lo hi)))
    {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hV : ∀ n, ‖V n‖ ≤ R)
    (hrate : ∀ n, ∀ h ∈ Icc 0 (hi - lo),
      (∫⁻ r in Icc lo (hi - h), ENNReal.ofReal
        (‖K.compLp (V n) (r + h) - K.compLp (V n) r‖ ^ 2)) ≤
          ENNReal.ofReal D * ENNReal.ofReal h) :
    ∃ (σ : ℕ → ℕ) (b : Lp L 2 (volume.restrict (Icc lo hi))), StrictMono σ ∧
      Tendsto (fun n => K.compLp (V (σ n))) atTop (𝓝 b) := by
  classical
  let ν := volume.restrict (Icc lo hi)
  let z := fun n => K.compLp (V n)
  have hz (n : ℕ) : ‖z n‖ ≤ ‖K‖ * R :=
    (K.norm_compLp_le (V n)).trans (mul_le_mul_of_nonneg_left (hV n) (norm_nonneg K))
  have ht : TotallyBounded (Set.range z) := by
    apply totallyBounded_of_compact_approximations
    intro ε hε
    let εs := ε / (4 * (R + 1))
    have hεs : 0 < εs := div_pos hε (by positivity)
    obtain ⟨P, hfd, hPn, hPe⟩ := hproj εs hεs
    let : FiniteDimensional ℝ P.range := hfd
    have hlim : Tendsto (fun n : ℕ => 2 * D * ((hi - lo) / (n + 1 : ℝ)))
        atTop (𝓝 0) := by
      convert (tendsto_const_nhds.mul
        (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat) :
        Tendsto (fun n : ℕ => (2 * D) * ((hi - lo) * (1 / (n + 1 : ℝ))))
          atTop (𝓝 ((2 * D) * ((hi - lo) * 0)))) using 1 <;> simp [div_eq_mul_inv]
    obtain ⟨m, hm⟩ := ((tendsto_order.mp hlim).2 ((ε / 2)^2) (by positivity)).exists
    let δ := (hi - lo) / (m + 1 : ℝ)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
    have hδT : δ ≤ hi - lo := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    obtain ⟨s, hs, hd, hsub, hdiam, hcover, hmass⟩ := equal_time_cells hlt m
    obtain ⟨C, hC, hc⟩ := cell_step_compact ν s hs P (‖K‖ * R)
    refine ⟨C, hC, ?_⟩
    rintro _ ⟨n, rfl⟩
    let y : Lp L 2 ν := ∑ i, indicatorConstLp 2 (hs i) (measure_ne_top ν (s i))
      (P (⨍ r in s i, z n r ∂ν))
    refine ⟨y, hc (z n) (hz n), ?_⟩
    have hsbound : ‖z n - P.compLp (z n)‖ ≤ ε / 4 := by
      rw [compLp_difference ν K P (V n)]
      apply ((K - P.comp K).norm_compLp_le (V n)).trans
      have hb : ‖K - P.comp K‖ * ‖V n‖ ≤ εs * R :=
        mul_le_mul hPe (hV n) (norm_nonneg _) hεs.le
      apply hb.trans
      dsimp [εs]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < 4 * (R + 1))).mpr
      nlinarith
    have hpr : ∀ h ∈ Icc 0 (hi - lo),
        (∫⁻ r in Icc lo (hi - h), ENNReal.ofReal
          (‖P.compLp (z n) (r + h) - P.compLp (z n) r‖ ^ 2)) ≤
          ENNReal.ofReal D * ENNReal.ofReal h := fun h hh =>
      (projection_translation hh.1 P hPn (z n)).trans (hrate n h hh)
    have he := cell_error_rate s hs hd hsub hδ hδT hD hdiam hcover hmass
      (P.compLp (z n)) hpr
    have heq : (∑ i, indicatorConstLp 2 (hs i) (measure_ne_top ν (s i))
        (⨍ r in s i, P.compLp (z n) r ∂ν)) = y := by
      dsimp only [y]
      apply Finset.sum_congr rfl
      intro i _
      rw [average_compLp]
    change ‖P.compLp (z n) - ∑ i, indicatorConstLp 2 (hs i) (measure_ne_top ν (s i))
      (⨍ r in s i, P.compLp (z n) r ∂ν)‖ ^ 2 ≤ 2 * D * δ at he
    rw [heq] at he
    have htime : ‖P.compLp (z n) - y‖ < ε / 2 := by
      change ‖P.compLp (z n) - y‖ ^ 2 ≤ 2 * D * δ at he
      nlinarith [norm_nonneg (P.compLp (z n) - y)]
    have hdtri := dist_triangle (z n) (P.compLp (z n)) y
    simp only [dist_eq_norm] at hdtri ⊢
    linarith
  obtain ⟨b, _, σ, hσ, hb⟩ := (ht.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  exact ⟨σ, b, hσ, hb⟩

private lemma lp_zero_off_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (f : ℕ → Lp ℝ 2 μ) (b : Lp ℝ 2 μ)
    (hb : Tendsto f atTop (𝓝 b)) (hf : ∀ n, ∀ᵐ x ∂μ, x ∉ s → f n x = 0) :
    ∀ᵐ x ∂μ, x ∉ s → b x = 0 := by
  obtain ⟨τ, _, hτ⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  filter_upwards [hτ, ae_all_iff.mpr hf] with x hx hh
  intro hxs
  have he : (fun n => f (τ n) x) = fun _ => (0 : ℝ) := by
    funext n
    exact hh _ hxs
  rw [he] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

private lemma time_support_limit {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ν : Measure ℝ} {s : Set α}
    (z : ℕ → Lp (Lp ℝ 2 μ) 2 ν) (b : Lp (Lp ℝ 2 μ) 2 ν)
    (hb : Tendsto z atTop (𝓝 b))
    (hz : ∀ n, ∀ᵐ r ∂ν, ∀ᵐ x ∂μ, x ∉ s → z n r x = 0) :
    ∀ᵐ r ∂ν, ∀ᵐ x ∂μ, x ∉ s → b r x = 0 := by
  obtain ⟨τ, _, hτ⟩ := (tendstoInMeasure_of_tendsto_Lp hb).exists_seq_tendsto_ae
  filter_upwards [hτ, ae_all_iff.mpr hz] with r hr hz
  exact lp_zero_off_limit (fun n => z (τ n) r) (b r) hr (fun n => hz (τ n))

private lemma physical_error_limits {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) (μ : ℝ → Measure α) (ν : Measure ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hμ : ∀ r, μ r ≤ ENNReal.ofReal c • μ₀)
    (J : ℝ → Lp ℝ 2 μ₀ →L[ℝ] Lp ℝ 2 μ₀ →L[ℝ] ℝ)
    (hJ : ∀ f h, AEStronglyMeasurable (fun r => J r f h) ν)
    (hJn : ∀ r, ‖J r‖ ≤ c)
    (hJp : ∀ r f h, J r f h = ∫ x, f x * h x ∂μ r)
    (z : ℕ → Lp (Lp ℝ 2 μ₀) 2 ν) (b : Lp (Lp ℝ 2 μ₀) 2 ν)
    (hb : Tendsto z atTop (𝓝 b)) (raw : ℕ → ℝ → α → ℝ)
    (hm : ∀ n r, MemLp (raw n r) 2 μ₀)
    (hr : ∀ n, ∀ᵐ r ∂ν, (z n r : α → ℝ) =ᵐ[μ₀] raw n r) :
    let err := fun n r x => raw n r x - b r x
    let E₀ := fun n r => ∫ x, (err n r x)^2 ∂μ₀
    let E := fun n r => ∫ x, (err n r x)^2 ∂μ r
    (∀ n, (∀ r, MemLp (err n r) 2 μ₀ ∧ MemLp (err n r) 2 (μ r) ∧
      Integrable (fun x => (err n r x)^2) μ₀ ∧
      Integrable (fun x => (err n r x)^2) (μ r) ∧ 0 ≤ E₀ n r ∧ 0 ≤ E n r) ∧
      Integrable (E₀ n) ν ∧ Integrable (E n) ν ∧ ‖z n - b‖^2 = ∫ r, E₀ n r ∂ν) ∧
      Tendsto (fun n => ∫ r, E₀ n r ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ r, E n r ∂ν) atTop (𝓝 0) := by
  dsimp only
  let err := fun n r x => raw n r x - b r x
  let E₀ := fun n r => ∫ x, (err n r x)^2 ∂μ₀
  let E := fun n r => ∫ x, (err n r x)^2 ∂μ r
  have hm₀ (n r) : MemLp (err n r) 2 μ₀ := (hm n r).sub (Lp.memLp (b r))
  have hmm (n r) : MemLp (err n r) 2 (μ r) :=
    (hm₀ n r).of_measure_le_smul ENNReal.ofReal_ne_top (hμ r)
  have he (n : ℕ) : ∀ᵐ r ∂ν, ((z n - b) r : α → ℝ) =ᵐ[μ₀] err n r := by
    filter_upwards [hr n, Lp.coeFn_sub (z n) b] with r hr hs
    rw [hs, Pi.sub_apply]
    filter_upwards [Lp.coeFn_sub (z n r) (b r), hr] with x hx hy
    simp only [hx, Pi.sub_apply, hy, err]
  have he₀ (n : ℕ) : (fun r => ‖(z n - b) r‖ ^ 2) =ᵐ[ν] E₀ n := by
    filter_upwards [he n] with r hr
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hr.mono fun x hx => by simp only [Real.inner_apply, hx, pow_two])
  have hem (n : ℕ) : (fun r => J r ((z n - b) r) ((z n - b) r)) =ᵐ[ν] E n := by
    filter_upwards [he n] with r hr
    rw [hJp]
    have ha := Measure.absolutelyContinuous_of_le_smul (hμ r)
    apply integral_congr_ae
    filter_upwards [ha hr] with x hx
    simp only [hx, pow_two]
  have hi₀ (n : ℕ) : Integrable (E₀ n) ν :=
    ((Lp.memLp (z n - b)).integrable_norm_pow (by norm_num)).congr (he₀ n)
  have him (n : ℕ) : Integrable (E n) ν :=
    (integrable_bilinear_of_apply_aestronglyMeasurable J hJ (ae_of_all _ hJn)
      (Lp.memLp (z n - b)) (Lp.memLp (z n - b))).congr (hem n)
  have hn (n : ℕ) : ‖z n - b‖^2 = ∫ r, E₀ n r ∂ν := by
    rw [time_lp_norm_sq]
    exact integral_congr_ae (he₀ n)
  have hbound (n r) : E n r ≤ c * E₀ n r := by
    have hh := integral_mono_measure (hμ r) (ae_of_all _ fun x => sq_nonneg (err n r x))
      ((hm₀ n r).integrable_sq.smul_measure ENNReal.ofReal_ne_top)
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul] using hh
  have hlim : Tendsto (fun n => ∫ r, E₀ n r ∂ν) atTop (𝓝 0) := by
    simp_rw [← hn]
    simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (hb.sub_const b).norm.pow 2
  refine ⟨fun n => ⟨fun r => ⟨hm₀ n r, hmm n r, (hm₀ n r).integrable_sq,
    (hmm n r).integrable_sq, integral_nonneg (fun _ => sq_nonneg _),
    integral_nonneg (fun _ => sq_nonneg _)⟩, hi₀ n, him n, hn n⟩, hlim, ?_⟩
  apply squeeze_zero (fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    (g := fun n => c * ∫ r, E₀ n r ∂ν)
  · intro n
    rw [← integral_const_mul]
    exact integral_mono (him n) ((hi₀ n).const_mul c) (hbound n)
  · simpa only [mul_zero] using tendsto_const_nhds.mul hlim

private lemma shifted_property {lo hi h : ℝ} (hh : 0 ≤ h) {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict (Icc lo hi), p r) :
    ∀ᵐ r ∂volume.restrict (Icc lo (hi - h)), p (r + h) := by
  have he := (ae_restrict_iff' measurableSet_Icc).mp hp
  have hs := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae he
  filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem measurableSet_Icc] with r hr hri
  exact hr ⟨by linarith [hri.1], by linarith [hri.2]⟩

section Geometry
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev spaceTimeCompactnessConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (_hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (_hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (_hρc : HasCompactSupport ρ) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ ha : ∀ x, |ρ x| ≤ A,
    ∃ hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ ρ x) (gradFun g₀ ρ x)) ≤ B,
    let Lρ := scalarH1Mul g₀ ρ hρ A B hA hB ha hgrad
    let Kρ : X →L[ℝ] L := (scalarH1ToL2 g₀).comp Lρ
    IsCompactOperator Kρ ∧
    ∀ (F : ℕ → Lp L 2 ν) (V : ℕ → Lp X 2 ν) (u : ℕ → K → L),
      (∀ n, ∀ b : L, Continuous (fun t => ⟪u n t, b⟫_ℝ)) →
      (∀ n, (fun r => u n (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V n r))) →
      (∀ n, ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u n (pt r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F n r x * ψ x ∂μ r) - e (pt r) (V n r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V n r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
          tsupport η ⊆ Ioo lo hi →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) = 0) →
      ∀ R : ℝ, 0 ≤ R → (∀ n, ‖F n‖^2 + ‖V n‖^2 ≤ R^2) →
      ∃ (σ : ℕ → ℕ) (b : Lp L 2 ν), StrictMono σ ∧
        ‖b‖ ≤ ‖Kρ‖ * R ∧
        (∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, x ∉ tsupport ρ → b r x = 0) ∧
        Tendsto (fun n => Kρ.compLp (V (σ n))) atTop (𝓝 b) ∧
        (let err := fun n r x => ρ x * u (σ n) (pt r) x - b r x
         let Err₀ := fun n r => ∫ x, (err n r x)^2 ∂μ₀
         let Err := fun n r => ∫ x, (err n r x)^2 ∂μ r
         (∀ n,
           (∀ r : ℝ,
             MemLp (err n r) 2 μ₀ ∧ MemLp (err n r) 2 (μ r) ∧
             Integrable (fun x => (err n r x)^2) μ₀ ∧
             Integrable (fun x => (err n r x)^2) (μ r) ∧
             0 ≤ Err₀ n r ∧ 0 ≤ Err n r) ∧
           Integrable (Err₀ n) ν ∧ Integrable (Err n) ν ∧
           ‖Kρ.compLp (V (σ n)) - b‖^2 = ∫ r, Err₀ n r ∂ν) ∧
         Tendsto (fun n => ∫ r, Err₀ n r ∂ν) atTop (𝓝 0) ∧
         Tendsto (fun n => ∫ r, Err n r ∂ν) atTop (𝓝 0))

/-- Uniformly bounded native scalar weak evolutions admit one strongly convergent local
physical space-time L² subsequence for each compact smooth spatial cutoff. -/
theorem scalarWeakEvolutionLocalCompactness
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ) :
    spaceTimeCompactnessConclusion g₀ hg hlt hKD hb hpde ρ hρ hρc := by
  unfold spaceTimeCompactnessConclusion
  dsimp only
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  obtain ⟨A, B, hA, hB, ha, hgrad, hcompact, hphysical, hprojection, _⟩ :=
    exists_scalarH1_compact_cutoff g₀ ρ hρ hρc
  let Kρ : X →L[ℝ] L := (scalarH1ToL2 g₀).comp
    (scalarH1Mul g₀ ρ hρ A B hA hB ha hgrad)
  refine ⟨A, B, hA, hB, ha, hgrad, hcompact, ?_⟩
  intro F V u huc hae hw R hR hbound
  let z := fun n => Kρ.compLp (V n)
  have hV (n : ℕ) : ‖V n‖ ≤ R := by nlinarith [hbound n, sq_nonneg ‖F n‖]
  have hraw (n : ℕ) : ∀ᵐ r ∂ν, (z n r : M → ℝ) =ᵐ[μ₀]
      fun x => ρ x * u n (pt r) x := by
    filter_upwards [Kρ.coeFn_compLp (V n), hae n] with r hr he
    change z n r = Kρ (V n r) at hr
    rw [hr, he]
    obtain ⟨hm, hEq, _, _⟩ := hphysical (V n r)
    change Kρ (V n r) = hm.toLp _ at hEq
    rw [hEq]
    exact hm.coeFn_toLp
  obtain ⟨N, hN, htranslation⟩ := scalarWeakEvolutionTimeTranslation g₀ hg hlt hKD hb hpde ρ hρ hρc
  have hrate (n : ℕ) (h : ℝ) (hh : h ∈ Icc 0 (hi - lo)) :
      (∫⁻ r in Icc lo (hi - h), ENNReal.ofReal (‖z n (r + h) - z n r‖ ^ 2)) ≤
        ENNReal.ofReal (N * R^2) * ENNReal.ofReal h := by
    obtain ⟨hsp, hΔ, _, hEi, _, _, _, hEb, _⟩ :=
      (htranslation (F n) (V n) (u n) (huc n) (hae n) (hw n)).1 h hh
    have hμ : volume.restrict (Icc lo (hi - h)) ≤ ν :=
      Measure.restrict_mono (show Icc lo (hi - h) ⊆ K from
        fun r hr => ⟨hr.1, by linarith [hr.2, hh.1]⟩) le_rfl
    have he : (fun r => ‖z n (r + h) - z n r‖ ^ 2) =ᵐ[volume.restrict (Icc lo (hi - h))]
        fun r => ∫ x, (ρ x)^2 * (u n (pt (r + h)) x - u n (pt r) x)^2 ∂μ₀ := by
      filter_upwards [shifted_property hh.1 (hraw n), (hraw n).filter_mono (ae_mono hμ)]
        with r hr hs
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (z n (r + h)) (z n r), hr, hs] with x hx h1 h0
      simp only [Real.inner_apply, hx, Pi.sub_apply, h1, h0]
      ring
    have hlin : (∫⁻ r in Icc lo (hi - h),
        ENNReal.ofReal (‖z n (r + h) - z n r‖ ^ 2)) =
        ENNReal.ofReal (∫ r in Icc lo (hi - h), ∫ x,
          (ρ x)^2 * (u n (pt (r + h)) x - u n (pt r) x)^2 ∂μ₀) :=
      (lintegral_congr_ae (he.fun_comp ENNReal.ofReal)).trans
        (ofReal_integral_eq_lintegral_ofReal hEi (ae_of_all _ fun r =>
          integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    rw [hlin]
    apply (ENNReal.ofReal_le_ofReal (hEb.trans
      (mul_le_mul_of_nonneg_left (hbound n) (mul_nonneg (by linarith : 0 ≤ N) hh.1)))).trans_eq
    rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith : 0 ≤ N) (sq_nonneg R))]
    congr 1
    ring
  have hproj : ∀ ε > (0 : ℝ), ∃ P : L →L[ℝ] L,
      FiniteDimensional ℝ P.range ∧ ‖P‖ ≤ 1 ∧ ‖Kρ - P.comp Kρ‖ ≤ ε := by
    intro ε hε
    obtain ⟨P, hfd, hPn, _, _, hPe, _⟩ := hprojection ε hε
    exact ⟨P, hfd, hPn, hPe⟩
  obtain ⟨σ, b, hσ, hstrong⟩ := compact_time_family hlt Kρ hproj V hR
    (mul_nonneg (by linarith : 0 ≤ N) (sq_nonneg R)) hV hrate
  have hbn : ‖b‖ ≤ ‖Kρ‖ * R := le_of_tendsto hstrong.norm (Eventually.of_forall fun n =>
    (Kρ.norm_compLp_le (V (σ n))).trans
      (mul_le_mul_of_nonneg_left (hV (σ n)) (norm_nonneg Kρ)))
  have hsupp : ∀ᵐ r ∂ν, ∀ᵐ x ∂μ₀, x ∉ tsupport ρ → b r x = 0 := by
    apply time_support_limit (fun n => z (σ n)) b hstrong
    intro n
    filter_upwards [hraw (σ n)] with r hr
    filter_upwards [hr] with x hx
    intro hxs
    rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_mul]
  refine ⟨σ, b, hσ, hbn, hsupp, hstrong, ?_⟩
  let c := Real.sqrt (C ^ Module.finrank ℝ E)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hvol (r : ℝ) : μ r ≤ ENNReal.ofReal c • μ₀ :=
    volumeMeasure_le g₀ (g (pt r)) (lt_of_lt_of_le zero_lt_one (hb _ (pt r).property).1)
      (fun x v => ((hb _ (pt r).property).2 x (mem_univ x) v).2)
  let J := fun r => (scalarMetricMassEquiv g₀ g hb (pt r)).toContinuousLinearMap
  have hJ (f h : L) : AEStronglyMeasurable (fun r => J r f h) ν := by
    have hcont : Continuous (fun r : ℝ => scalarMetricMassEquiv g₀ g hb (pt r) f h) :=
      ((scalarMetricMassEquiv_continuous g₀ g hb hg hKD).1.comp
        ((continuous_projIcc (h := hlt.le)).prodMk continuous_const)).clm_apply continuous_const
    exact hcont.aestronglyMeasurable
  have hJn (r : ℝ) : ‖J r‖ ≤ c := (scalarMetricMassEquiv_bounds g₀ g hb (pt r)).1
  have hJp (r : ℝ) (f h : L) : J r f h = ∫ x, f x * h x ∂μ r :=
    (scalarMetricMassEquiv_pair g₀ g hb (pt r) f h).2.1
  have hm (n r) : MemLp (fun x => ρ x * u (σ n) (pt r) x) 2 μ₀ :=
    (memLp_top_of_bound hρ.continuous.aestronglyMeasurable A
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (ha x))).fun_mul (Lp.memLp _)
  exact physical_error_limits μ₀ μ ν hc hvol J hJ hJn hJp
    (fun n => z (σ n)) b hstrong _ hm (fun n => hraw (σ n))

end Geometry

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
