/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowBridgeLimitWindowProof
import RicciFlow.Bamler.Structure.RowBridgeShiftRouteLimit

/-! # The window limit along the row points of Lemma 19.1

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Lemma 19.1 (`Lem_slight_timeshift`,
l.7380–7391), the reduction paragraph after it (l.7393), the extension `𝒳_0 = {x_max}` of
Subsection 2.3 (l.647–648) and the limit over `I_∞ = (-T_∞, 0]` (l.4484); Bamler II,
arXiv:2003.07708v2, Theorem 6.6.

`rowBridgeShiftWindowLimit` proves `RowBridgeShiftWindowLimitStatement` unconditionally, hence
the shared finite-window bridge `boxFiniteWindowShared` and `hFinBridge`
`noncollapsedRFLimitRowBridgeFinite`. It does not use (b′) `RowBridgeLimitWindowStatement` or
the frozen (b) `RowBridgeLimitStatement`. Proved here, with no further children:

* `rowBridgeLimitVarianceWindow`: `Var(μ_{∞,t}) ≤ H_n |t|` for every `T_∞` (the proof of
  `rowBridgeLimitVariance`, which uses `T_∞ = ∞` only for time membership);
* `rowBridgeWindowExtension`: the extension `𝒳_0 = {x_max}` of `L.limit` restricted to
  `(-S, 0)`, with the identification on `(-S, 0)` and `𝔽`-distance `0` on its windows;
* `eventually_fDistanceOn_bridgeRows_le_window`: window copy of the `T_∞ = ∞` lemma
  `eventually_fDistanceOn_bridgeRows_le`: on `[a, b] ⊆ (-S, 0]` the slab pairs are eventually
  `𝔽`-close to `R` (shifted kernel closeness on `[a₀, -η]`, `-S < a₀`, which is admissible
  since `liminf ε_k⁻¹ ≥ S`; convergence within `L.C`; the identification; the strip `(-η, 0]`
  costs `√η`);
* `compactnessBounds_of_singleton_zero_Ioc`: the bounds of Definition 7.1 on `(-S, 0]`;
* the convergence within one complete separable correspondence (`φ = id`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The children -/

/-- **Child: `Var(μ_{∞,t}) ≤ H_n |t|` for every `T_∞`** (window sibling of
`RowBridgeLimitVarianceStatement`, which fixes `T_∞ = ∞`; Bamler III, l.647–648).
*Why true:* the proof of `rowBridgeLimitVariance` uses `T_∞ = ∞` only to place `[s, s/2]` and
`T ∈ (s, s/2)` in `(-T_∞, 0)`, which holds for every `T_∞` since `-s < T_∞`.
*Estimate:* 100 lines (copy of `rowBridgeLimitVariance`). -/
def RowBridgeLimitVarianceWindowStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)),
    L.ConvergesToFinal t' x' →
    ∀ t : L.limit.times,
      L.limit.conjugate.variance t ≤ ENNReal.ofReal ((bamlerHn n : ℝ) * (0 - t))

/-- **Child: the extension `𝒳_0 = {x_max}` over `(-S, 0]`** (window sibling of
`exists_rowBridgeLimitExtension`; Bamler III, l.647–648; Bamler II, Remark 5.9). Given
`Var(μ_{∞,t}) ≤ H_n |t|`, for `0 < S ≤ T_∞` there is `R` over `(-S, 0]` with
`R.times = (-S, 0]`, future continuous, `H_n`-concentrated, a singleton slice at `0`,
identified with `L` on `(-S, 0)`, and `𝔽`-distance `0` from `L.limit` on windows of `(-S, 0)`.
*Why true:* `R` is the one-point extension (`exists_singletonExtension`) at `0` of
`L.limit.restrict (Ioo (-S) 0 ⊆ (-T_∞, 0))`, whose times are `(-S, 0)` (`L.times_eq`). The
restriction to the future-closed window `(-S, 0)` is future continuous and `H_n`-concentrated,
the extension keeps both (`singletonExtensionFutureContinuous`; `(hc H).2` with the variance
bound); the almost-always isometry `φ` of the extension, defined at every time of `(-S, 0)`,
gives the identification and, composed with `restrictRestrictIsometry`, the zero distance
(`IsAEIsometricOn.fDistance_eq_zero`).
*Estimate:* 120–200 lines. -/
def RowBridgeWindowExtensionStatement (n : ℕ) [NeZero n] : Prop :=
  ∀ (Y₀ τ₀ : ℝ) (Tinf : ℝ≥0∞) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (S : ℝ), 0 < S →
    ENNReal.ofReal S ≤ Tinf →
    (∀ t : L.limit.times,
      L.limit.conjugate.variance t ≤ ENNReal.ofReal ((bamlerHn n : ℝ) * (0 - t))) →
    ∃ R : MetricFlowPair.{0} (Ioc (-S) 0), R.times = Ioc (-S) 0 ∧ R.flow.IsFutureContinuous ∧
      R.flow.IsHConcentrated (bamlerHn n) ∧ R.HasSingletonSlice 0 ∧
      Nonempty (RowBridgeIdentificationOn L R S) ∧
      ∀ (W : Set ℝ) (h₁ : W ⊆ limitTimes Tinf) (h₂ : W ⊆ Ioc (-S) 0), W ⊆ Ioo (-S) 0 →
        fDistance (L.limit.restrict h₁) (R.restrict h₂) ∅ = 0

/-! ## The variance child, every `T_∞` -/

section Variance

open MeasureTheory.ProbabilityMeasure Bamler.MetricFlow RowBridgeLimitVariance

/-- One comparison (copy of the private lemma of `RowBridgeLimitVariance.lean`). -/
private theorem truncVariance_le_of_wasserstein_window {X Y Z : Type} [MetricSpace X]
    [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] (_ : BorelSpace X) (_ : BorelSpace Y)
    {ρ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {e : X → Z} {f : Y → Z} {ε : ℝ≥0∞}
    (hW : wassersteinOnePrimal (ρ.map e) (ν.map f) ≤ ε) (he : Isometry e) (hf : Isometry f)
    (M : ℕ) {V : ℝ≥0∞} (hV : MeasureTheory.metricVariance (ρ : Measure X) ρ ≤ V) :
    truncVariance M (ν : Measure Y) ≤
      V + ((2 * M : ℕ) : ℝ≥0) * ε + ((2 * M : ℕ) : ℝ≥0) * ε := by
  have h := truncVariance_le_add M (ρ.map e) (ν.map f)
  rw [truncVariance_map_isometry M ρ he, truncVariance_map_isometry M ν hf] at h
  refine h.trans ?_
  gcongr
  exact (truncVariance_le_metricVariance M _).trans hV

/-- The self-variance of a backward kernel of an `H`-concentrated flow (copy). -/
private theorem kernel_self_variance_le_window {I : Set ℝ} (F : MetricFlow.{0} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x : F.Slice t) :
    MeasureTheory.metricVariance (F.kernel s t hst x) (F.kernel s t hst x) ≤
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) := by
  have h := hF s t hst x x
  rw [edist_self] at h
  simpa using h

/-- **`Var(μ_{∞,t}) ≤ H_n |t|` for every `T_∞`** (Bamler III, l.647–648): the proof of
`rowBridgeLimitVariance`, with `[s, s/2] ⊆ (-T_∞, 0)` from `-s < T_∞`. -/
theorem rowBridgeLimitVarianceWindow (n : ℕ) [NeZero n] :
    RowBridgeLimitVarianceWindowStatement n := by
  intro Y₀ τ₀ Tinf L t' x' hconv s
  have hsT : ENNReal.ofReal (-(s : ℝ)) < Tinf := (L.limit.subset s.2).2
  have hmem : ∀ r : ℝ, (s : ℝ) ≤ r → r < 0 → r ∈ L.limit.times := fun r hsr hr => by
    rw [L.times_eq]
    exact ⟨hr, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hsT⟩
  have hs0 : (s : ℝ) < 0 := (L.limit.subset s.2).1
  have hsb : (s : ℝ) < s / 2 := by linarith
  have hIcc : Icc (s : ℝ) (s / 2) ⊆ L.finalTimes t' none := fun r hr =>
    hmem r hr.1 (by linarith [hr.2])
  obtain ⟨κ, hκ, N, hN, -, hgood⟩ := (hconv.2 s (s / 2) hIcc).exists_subsequence_timewise
  obtain ⟨T, hT, hTN⟩ := exists_mem_Ioo_notMem_of_null hsb hN
  have hT0 : T < 0 := by linarith [hT.2]
  have hTS : T ∈ L.finalTimes t' none := hmem T hT.1.le hT0
  have hTA : T ∈ limitTimes Tinf ∩ Icc (s : ℝ) (s / 2) :=
    ⟨L.limit.subset hTS, hT.1.le, hT.2.le⟩
  have hc := (hgood T ⟨⟨hTS, hTA⟩, hTN⟩).eventually_wassersteinOnePrimal_le (t := T) (Or.inr rfl)
  set H : ℝ≥0 := bamlerHn n with hH_def
  have key : ∀ (M : ℕ) (ε : ℝ≥0∞), 0 < ε → ∀ᶠ k in atTop,
      truncVariance M (L.limit.conjugate.probability ⟨T, hTS⟩).toMeasure
        ≤ ENNReal.ofReal ((H : ℝ) * ((t' (κ k) : ℝ) - T)) + ((2 * M : ℕ) : ℝ≥0) * ε +
          ((2 * M : ℕ) : ℝ≥0) * ε := by
    intro M ε hε
    filter_upwards [hc.1, hc.2 ε hε] with k hk hW
    have hW' := hW hk.1 hTS hk.2
    refine truncVariance_le_of_wasserstein_window (MetricFlow.borelSpace _ _)
      (MetricFlow.borelSpace _ _) hW' (Correspondence.isometry_embedding _ _ _)
      (Correspondence.isometry_embedding _ _ _) M ?_
    have hle : (T : ℝ) ≤ (t' (κ k) : ℝ) := hk.1.2.le
    exact kernel_self_variance_le_window _ (L.pairs_isHConcentrated (some (κ k)))
      ⟨T, L.finalTimes_subset t' (some (κ k)) hk.1⟩ (t' (κ k)) hle (x' (κ k))
  have hTV : L.limit.conjugate.variance ⟨T, hTS⟩ ≤ ENNReal.ofReal ((H : ℝ) * (0 - T)) := by
    unfold ConjugateHeatFlow.variance
    refine metricVariance_le_of_truncVariance_le _ fun M => ?_
    set c : ℝ≥0∞ := (((2 * M : ℕ) : ℝ≥0) : ℝ≥0∞)
    have hlim : ∀ ε : ℝ≥0∞, 0 < ε → truncVariance M
        (L.limit.conjugate.probability ⟨T, hTS⟩).toMeasure ≤
          ENNReal.ofReal ((H : ℝ) * (0 - T)) + c * ε + c * ε := by
      intro ε hε
      refine ge_of_tendsto ?_ (key M ε hε)
      exact ((ENNReal.tendsto_ofReal
        (((hconv.1.comp hκ.tendsto_atTop).sub_const T).const_mul (H : ℝ))).add
          tendsto_const_nhds).add tendsto_const_nhds
    have h0 := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.coe_ne_top : c ≠ ∞))
    rw [mul_zero] at h0
    have h1 := ((tendsto_const_nhds (x := ENNReal.ofReal ((H : ℝ) * (0 - T)))).add h0).add h0
    rw [add_zero, add_zero] at h1
    exact ge_of_tendsto h1 (Eventually.of_forall fun j =>
      hlim _ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top j)))
  have hsT' : s ≤ (⟨T, hTS⟩ : L.limit.times) := show (s : ℝ) ≤ T from hT.1.le
  have hprop := MetricFlow.variance_le L.limit.flow L.hConcentrated L.limit.conjugate
    L.limit.conjugate s ⟨T, hTS⟩ hsT'
  calc L.limit.conjugate.variance s
      ≤ L.limit.conjugate.variance ⟨T, hTS⟩ + ENNReal.ofReal ((H : ℝ) * (T - s)) := by
        unfold ConjugateHeatFlow.variance
        exact hprop
    _ ≤ ENNReal.ofReal ((H : ℝ) * (0 - T)) + ENNReal.ofReal ((H : ℝ) * (T - s)) := by
      gcongr
    _ = ENNReal.ofReal ((H : ℝ) * (0 - s)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg H.coe_nonneg (by linarith))
        (mul_nonneg H.coe_nonneg (by linarith [hT.1]))]
      congr 1
      ring

end Variance

/-! ## The extension child -/

/-- **The extension `𝒳_0 = {x_max}` over `(-S, 0]`** (l.647–648; Bamler II, Remark 5.9): the
one-point extension at `0` of `L.limit` restricted to `(-S, 0)`. -/
theorem rowBridgeWindowExtension (n : ℕ) [NeZero n] : RowBridgeWindowExtensionStatement n := by
  intro Y₀ τ₀ Tinf L S hS hST hvar
  have hWL : Ioo (-S) (0 : ℝ) ⊆ limitTimes Tinf := fun t ht =>
    ⟨ht.2, lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hS).2 (by linarith [ht.1])) hST⟩
  let Q := L.limit.restrict hWL
  have hQt : Q.times = Ioo (-S) 0 := by
    change Ioo (-S) 0 ∩ L.limit.times = _
    rw [L.times_eq]
    exact inter_eq_left.2 hWL
  have hlt : ∀ t ∈ Q.times, t < 0 := fun t ht => ht.1.2
  have hI : Ioc (-S) (0 : ℝ) ⊆ insert 0 (Ioo (-S) 0) := fun t ht => by
    rcases ht.2.lt_or_eq with h | h
    · exact Or.inr ⟨ht.1, h⟩
    · exact Or.inl h
  have hIoo : Ioo (-S) (0 : ℝ) ⊆ Ioc (-S) 0 := Ioo_subset_Ioc_self
  obtain ⟨R, hR, hs, ⟨φ, hφ⟩, -, hc⟩ :=
    exists_singletonExtension Q 0 hlt hIoo hI ⟨by linarith, le_rfl⟩
  have hRt : R.times = Ioc (-S) 0 := by
    rw [hR, hQt, Ioo_insert_right (by linarith : -S < (0 : ℝ))]
  have hQfc : Q.flow.IsFutureContinuous := fun t =>
    IsFutureContinuousAt.restrict L.limit.flow inter_subset_right t (L.futureContinuous _)
  have hQH : Q.flow.IsHConcentrated (bamlerHn n) :=
    MetricFlow.IsHConcentrated.restrict L.limit.flow L.hConcentrated inter_subset_right
  have hQvar : ∀ t : Q.times,
      Q.conjugate.variance t ≤ ENNReal.ofReal ((bamlerHn n : ℝ) * (0 - t)) := fun t =>
    hvar ⟨t, t.2.2⟩
  have hφ' : Ioo (-S) (0 : ℝ) ⊆ φ.times := by rw [hφ, hQt]
  have hsl : Ioo (-S) (0 : ℝ) ⊆ R.times := by rw [hRt]; exact hIoo
  have hsr : Ioo (-S) (0 : ℝ) ⊆ L.limit.times := by rw [L.times_eq]; exact hWL
  refine ⟨R, hRt, singletonExtensionFutureContinuous Q R hIoo 0 hlt hR hs ⟨φ, hφ⟩ hQfc,
    (hc _).2 ⟨hQH, hQvar⟩, hs, ⟨?_⟩, fun W h₁ h₂ hW => ?_⟩
  · exact
      { subset_left := hsl
        subset_right := hsr
        iso :=
          { slice := fun t => φ.symm.iso.slice ⟨t, hφ' t.2⟩
            map_kernel := fun s t hst x =>
              φ.symm.iso.map_kernel ⟨s, hφ' s.2⟩ ⟨t, hφ' t.2⟩ hst x }
        map_probability := fun t => φ.symm.map_probability ⟨t, hφ' t.2⟩ }
  · let e := ((restrictRestrictIsometry L.limit hWL hW).symm.trans
      (φ.restrictWindow hW hW)).trans (restrictRestrictIsometry R hIoo hW)
    exact IsAEIsometricOn.fDistance_eq_zero ⟨e, empty_subset _⟩

/-! ## The bounds of Definition 7.1 on `(-S, 0]` -/

/-- **Definition 7.1 for a pair over `(-S, 0]` with a singleton slice at `0`** (window sibling
of `compactnessBounds_of_singleton_zero`). -/
theorem compactnessBounds_of_singleton_zero_Ioc {S : ℝ} (hS : 0 < S)
    (R : MetricFlowPair.{0} (Ioc (-S) 0)) (hR : R.times = Ioc (-S) 0) {H : ℝ≥0}
    (hH : R.flow.IsHConcentrated H) (hs : R.HasSingletonSlice 0) (J : Set ℝ)
    (hJ : J ⊆ Ioc (-S) 0) : R.CompactnessBounds J H 0 (fun _ => 1) 1 where
  fully := hJ.trans hR.ge
  concentrated := hH
  terminal := fun _ =>
    hasVarianceMassBounds_of_hasSingletonSlice R hs _ (csSup_Ioc (by linarith)) _
  left_limit := fun _ => by
    rw [csSup_Ioc (by linarith)]
    refine R.conjugate.leftVarianceLimsup_le_of_variance_bound (H := H) fun t ht => ?_
    simpa using R.variance_le_of_hasSingletonSlice hH hs t ht.le

/-! ## The slab pairs approach `R` on windows -/

namespace NoncollapsedRFLimit

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

/-- The translated slab of a bridge row is `[-εₖ⁻¹, 0]` (every `T_∞`). -/
theorem bridgeRows_shiftStart_window (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (Y : ℝ)
    (σ : ℕ → ℕ) (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i)) (ε : ℕ → ℝ)
    (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
    (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
      limitTimes (L.toSmoothSeq.T (σ k)))
    (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
      (t' (σ k)) (x' (σ k)).val) (k : ℕ) :
    (L.bridgeRows Y σ t' x' ε hε hwin hent k).shiftStart = -(ε k)⁻¹ := by
  change splittingStart 0 (ε k) 1 = _
  simp [splittingStart]

/-- **The slab pairs are eventually `𝔽`-close to `R` on `[a, b] ⊆ (-S, 0]`** (window copy of
`eventually_fDistanceOn_bridgeRows_le`). With `-S < a₀ < 0`, `[a, b] ⊆ [a₀, 0]`, and `η = d²`:
on `[a₀, -η]` the triangle inequality through the row pair and `L.limit` gives `d + d + 0`, and
the strip `(-η, 0]` costs `√η = d`. -/
theorem eventually_fDistanceOn_bridgeRows_le_window (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    {S : ℝ} (hS : 0 < S) (hST : ENNReal.ofReal S ≤ Tinf)
    (t' : ∀ i, limitTimes (L.toSmoothSeq.T i))
    (x' : ∀ i, (L.toSmoothSeq.pair i).flow.Slice (t' i))
    (hclose : L.ShiftedKernelCloseWindow t' x')
    (Y : ℝ) (σ : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1)
    (hwin : ∀ k, Icc ((t' (σ k) : ℝ) - (ε k)⁻¹) (t' (σ k)) ⊆
      limitTimes (L.toSmoothSeq.T (σ k)))
    (hent : ∀ k, -Y ≤ pointedNashEntropy (L.g (σ k)) (L.K (σ k)) ((t' (σ k) : ℝ) - 1)
      (t' (σ k)) (x' (σ k)).val)
    (hσ : StrictMono σ) (hlimε : ∀ c : ℝ, c < S → ∀ᶠ k in atTop, c ≤ (ε k)⁻¹)
    (R : MetricFlowPair.{0} (Ioc (-S) 0))
    (hzero : ∀ (W : Set ℝ) (h₁ : W ⊆ limitTimes Tinf) (h₂ : W ⊆ Ioc (-S) 0), W ⊆ Ioo (-S) 0 →
      fDistance (L.limit.restrict h₁) (R.restrict h₂) ∅ = 0)
    {a b : ℝ} (hab : Icc a b ⊆ Ioc (-S) 0) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ k in atTop, ∃ _ : Icc a b ⊆ Icc (L.bridgeRows Y σ t' x' ε hε hwin hent k).shiftStart 0,
      fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R (Icc a b) ∅ ≤
        ENNReal.ofReal (4 * d) := by
  obtain ⟨a₀, ha₀S, ha₀0, hsubA⟩ : ∃ a₀ : ℝ, -S < a₀ ∧ a₀ < 0 ∧ Icc a b ⊆ Icc a₀ 0 := by
    rcases le_or_gt a b with h | h
    · have ha := (hab ⟨le_rfl, h⟩).1
      exact ⟨min a (-S / 2), lt_min ha (by linarith),
        (min_le_right _ _).trans_lt (by linarith),
        fun t ht => ⟨(min_le_left _ _).trans ht.1, (hab ht).2⟩⟩
    · exact ⟨-S / 2, by linarith, by linarith,
        fun t ht => absurd (ht.1.trans ht.2) (not_le.2 h)⟩
  have hη : 0 < d ^ 2 := pow_pos hd 2
  have hlt : ∀ t : ℝ, a₀ ≤ t → ENNReal.ofReal (-t) < Tinf := fun t ht =>
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hS).2 (by linarith)) hST
  have hWlim : Icc a₀ (-d ^ 2) ⊆ limitTimes Tinf := fun t ht =>
    ⟨lt_of_le_of_lt ht.2 (neg_lt_zero.2 hη), hlt t ht.1⟩
  obtain ⟨hnull, hev, hconv⟩ := L.converges a₀ (-d ^ 2) hWlim
  have hσt : Tendsto σ atTop atTop := hσ.tendsto_atTop
  have E1 := hσt.eventually hev
  have E2 := hσt.eventually (hconv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hd)))
  have E3 := hσt.eventually (hclose a₀ (-d ^ 2) (hlt a₀ le_rfl) (neg_lt_zero.2 hη) d hd)
  have E4 := hlimε (-a₀) (by linarith)
  filter_upwards [E1, E2, E3, E4] with k hk1 hk2 hk3 hk4
  have hεk : -(ε k)⁻¹ ≤ a₀ := by linarith
  have hstart := L.bridgeRows_shiftStart_window Y σ t' x' ε hε hwin hent k
  have hA : Icc a₀ 0 ⊆ Icc (L.bridgeRows Y σ t' x' ε hε hwin hent k).shiftStart 0 :=
    fun t ht => ⟨by rw [hstart]; linarith [ht.1], ht.2⟩
  have hWA : Icc a₀ (-d ^ 2) ⊆ Icc a₀ 0 := Icc_subset_Icc le_rfl (by linarith)
  have hW1 := hWA.trans hA
  have hW2' : Icc a₀ (-d ^ 2) ⊆ Ioo (-S) 0 := fun t ht =>
    ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 (neg_lt_zero.2 hη)⟩
  have hW2 : Icc a₀ (-d ^ 2) ⊆ Ioc (-S) 0 := hW2'.trans Ioo_subset_Ioc_self
  have hW3 : Icc a₀ (-d ^ 2) ⊆ limitTimes (L.toSmoothSeq.T (σ k)) := hk1.1
  have hsubA0 : Icc a₀ 0 ⊆ Ioc (-S) 0 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  refine ⟨hsubA.trans hA, ?_⟩
  -- the strip `(-η, 0]`
  have hvol : volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2)) ≤ ENNReal.ofReal (d ^ 2) := by
    calc volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2)) ≤ volume (Ioc (-d ^ 2) (0 : ℝ)) := by
          refine measure_mono fun t ht => ⟨?_, ht.1.2⟩
          by_contra hn
          exact ht.2 ⟨ht.1.1, not_lt.1 hn⟩
      _ = ENNReal.ofReal (d ^ 2) := by
          rw [Real.volume_Ioc]
          congr 1
          ring
  have hfin : volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hsqrt : ENNReal.ofReal (Real.sqrt (volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2))).toReal) ≤
      ENNReal.ofReal d := by
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.sqrt (volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2))).toReal ≤ Real.sqrt (d ^ 2) :=
          Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal hη.le hvol)
      _ = d := Real.sqrt_sq hd.le
  -- the window `[a₀, -η]`
  have h1 : fDistance ((L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair.restrict hW1)
      ((L.toSmoothSeq.pair (σ k)).restrict hW3) ∅ ≤ ENNReal.ofReal d := by
    rw [fDistance_restrict_eq_fDistanceOn]
    exact hk3 Y (ε k) (hε k) (hwin k) (hent k) hεk
  have h2 : fDistance ((L.toSmoothSeq.pair (σ k)).restrict hW3) (L.limit.restrict hWlim) ∅ ≤
      ENNReal.ofReal d :=
    (fDistance_mono_retained _ _ (empty_subset (L.J ∩ Icc a₀ (-d ^ 2)))).trans
      ((fDistance_restrict_le_fDistanceWithin (pairFamily L.toSmoothSeq Tinf L.limit) L.C (σ k)
        hW3 hWlim hnull).trans hk2.le)
  have h3 := hzero _ hWlim hW2 hW2'
  have hmain : fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R
      (Icc a₀ (-d ^ 2)) ∅ ≤ ENNReal.ofReal d + (ENNReal.ofReal d + 0) := by
    rw [← fDistance_restrict_eq_fDistanceOn hW1 hW2]
    refine (fDistance_triangle _ ((L.toSmoothSeq.pair (σ k)).restrict hW3) _ _).trans
      (add_le_add h1 ?_)
    refine (fDistance_triangle _ (L.limit.restrict hWlim) _ _).trans (add_le_add h2 h3.le)
  calc fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R (Icc a b) ∅
      = fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R (Icc a b)
          (∅ ∩ Icc a b) := by rw [empty_inter]
    _ ≤ fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R (Icc a₀ 0) ∅ :=
        fDistanceOn_restrict_le hsubA measurableSet_Icc.nullMeasurableSet ∅
    _ ≤ fDistanceOn (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair R
          (Icc a₀ (-d ^ 2)) ∅ +
          ENNReal.ofReal (Real.sqrt (volume (Icc a₀ 0 \ Icc a₀ (-d ^ 2))).toReal) :=
        fDistanceOn_le_add_sqrt hWA measurableSet_Icc.nullMeasurableSet hfin
    _ ≤ ENNReal.ofReal d + (ENNReal.ofReal d + 0) + ENNReal.ofReal d := add_le_add hmain hsqrt
    _ ≤ ENNReal.ofReal (4 * d) := by
        rw [add_zero, ← ENNReal.ofReal_add hd.le hd.le,
          ← ENNReal.ofReal_add (by positivity) hd.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end NoncollapsedRFLimit

/-! ## The assembly -/

/-- **The window limit over the extension child** (Bamler III, l.7393; Bamler II, Thm 6.6):
`R` from `RowBridgeWindowExtensionStatement` with the variance bound, the convergence from
`eventually_fDistanceOn_bridgeRows_le_window` and `exists_convergesWithinOnCompacts`, `φ = id`,
the bounds of Definition 7.1 from `compactnessBounds_of_singleton_zero_Ioc`. -/
theorem rowBridgeShiftWindowLimit_of_children {n : ℕ} [NeZero n]
    (hvar : RowBridgeLimitVarianceWindowStatement n)
    (hext : RowBridgeWindowExtensionStatement n) : RowBridgeShiftWindowLimitStatement n := by
  intro Y₀ τ₀ Tinf L S hS hST t' x' hconv hclose Y σ ε hε hwin hent hσ hlimε
  obtain ⟨R, hR, hfcR, hH, hs, ⟨ι⟩, hzero⟩ :=
    hext Y₀ τ₀ Tinf L S hS hST (hvar Y₀ τ₀ Tinf L t' x' hconv)
  obtain ⟨C, hc, hsep, -, hC⟩ := exists_convergesWithinOnCompacts
    (varyingFamily (I := fun k => Icc (L.bridgeRows Y σ t' x' ε hε hwin hent (id k)).shiftStart 0)
      (fun k => (L.bridgeRows Y σ t' x' ε hε hwin hent (id k)).slabPair) R)
    (show (Ioc (-S) (0 : ℝ)).OrdConnected from ordConnected_Ioc) ∅ fun a b hab δ hδ => by
      obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
      have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
      filter_upwards [L.eventually_fDistanceOn_bridgeRows_le_window hS hST t' x' hclose Y σ ε hε
        hwin hent hσ hlimε R hzero hab (show 0 < r / 4 by positivity)] with k hk
      obtain ⟨h, hk⟩ := hk
      rw [show 4 * (r / 4) = r by ring] at hk
      have he := fDistance_restrict_eq_fDistanceOn
        (P := (L.bridgeRows Y σ t' x' ε hε hwin hent k).slabPair) (Q := R) h hab
        (∅ ∩ Icc a b)
      refine ⟨h, he.trans_lt ?_⟩
      rw [empty_inter]
      exact lt_of_le_of_lt hk hrδ
  refine ⟨id, R, C, ⟨strictMono_id, hR, hfcR, fun J hJ => ?_, hs, hc, hsep, hC⟩, ⟨ι⟩⟩
  rw [finrank_euclideanSpace_fin]
  exact compactnessBounds_of_singleton_zero_Ioc hS R hR hH hs J hJ

/-- **The shared finite-window bridge over the two children.** -/
theorem boxFiniteWindowShared_of_shiftWindowChildren {n : ℕ} [NeZero n]
    (hvar : RowBridgeLimitVarianceWindowStatement n)
    (hext : RowBridgeWindowExtensionStatement n) : BoxFiniteWindowSharedStatement n :=
  boxFiniteWindowShared_of_shiftWindowLimit (rowBridgeShiftWindowLimit_of_children hvar hext)

/-- **`hFinBridge` over the two children.** -/
theorem noncollapsedRFLimitRowBridgeFinite_of_shiftWindowChildren {n : ℕ} [NeZero n]
    (hvar : RowBridgeLimitVarianceWindowStatement n)
    (hext : RowBridgeWindowExtensionStatement n) :
    NoncollapsedRFLimitRowBridgeFiniteStatement n :=
  noncollapsedRFLimitRowBridgeFinite_of_shiftWindowLimit
    (rowBridgeShiftWindowLimit_of_children hvar hext)

/-! ## Unconditional -/

/-- **`RowBridgeShiftWindowLimitStatement`, proved** (no children). -/
theorem rowBridgeShiftWindowLimit (n : ℕ) [NeZero n] : RowBridgeShiftWindowLimitStatement n :=
  rowBridgeShiftWindowLimit_of_children (rowBridgeLimitVarianceWindow n)
    (rowBridgeWindowExtension n)

/-- **The shared finite-window bridge `BoxFiniteWindowSharedStatement`, proved.** -/
theorem boxFiniteWindowShared (n : ℕ) [NeZero n] : BoxFiniteWindowSharedStatement n :=
  boxFiniteWindowShared_of_shiftWindowLimit (rowBridgeShiftWindowLimit n)

/-- **`hFinBridge` (`NoncollapsedRFLimitRowBridgeFiniteStatement`), proved.** -/
theorem noncollapsedRFLimitRowBridgeFinite (n : ℕ) [NeZero n] :
    NoncollapsedRFLimitRowBridgeFiniteStatement n :=
  noncollapsedRFLimitRowBridgeFinite_of_shiftWindowLimit (rowBridgeShiftWindowLimit n)

end RicciFlow.Bamler.Structure
