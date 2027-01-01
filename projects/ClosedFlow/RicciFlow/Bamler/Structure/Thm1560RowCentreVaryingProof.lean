/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowSliceChartConvergenceMapsProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlong2VaryingProof

/-! # Child B1b: the converse of Theorem 9.31(c) at varying times

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31(c) (journal Theorem 9.21(c)),
direction "only if", at varying times; Bamler, HK paper arXiv:2008.07093v3,
`Cor_P_sub_Pvar`(b).

`thm1560RowCentreVarying` proves the frozen `Thm1560RowCentreVaryingStatement`
(`Thm1560RowSliceChartConvergenceMapsProof.lean`) with no children, and
`thm1560LimitCutoff'_closed` closes `Thm1560LimitCutoffStatement' E n 2` through
`thm1560LimitCutoff'_of_centreVarying`.

*Floor points near a convergent sequence* (`limitRowFloorPointsCloseVaryingNear`). The varying-age
argument of `limitRowFloorPointsCloseVarying`, with the floor point `x` no longer assumed to
converge: two sequences `x'`, `x''` converging within `C` to `p` at the times `-s k` have
`W₁`-close kernels at a common good time, hence (monotonicity) at `-s k - θ`; the kernels of `x`
and `x''` at `-s k - θ` are `W₁`-close since `d_{T - s k}(x, x'') → 0`
(`wassersteinOnePrimal_kernel_le_edist`); the triangle inequality and `Cor_P_sub_Pvar`(b) on the
floor cylinder of `x` (`limitRow_slab_edist_lt_of_floor`) give `d_{T - s k}(x', x) → 0`.

*Proof of B1b.* Let `t₀ = t(p)`, `τₖ = 𝔱aₖ → t₀`. A regular chart `c` with `p = c(y₀, t₀)`, `t₀`
interior to the chart times (`exists_chart_ball`), gives the worldline `G(σ) = c(y₀, σ)`,
continuous near `t₀` with `G(t₀) = p`; on `[t₀ - δ, t₀ + δ]` it lies in `ℛ*`, so its image `Q` is
a compact subset of `ℛ*` and `radius_lower` gives a curvature-radius floor `r` at the points
`ψₖ G(σ)` at the times `Tₖ + σ`. Put `xₖ = ψₖ G(τₖ)`. Then

* `d_{Tₖ + τₖ}(ψₖ p, xₖ) → 0` by `limitRowMapLocalDistance` (`G(τₖ) → p`, at the time `t(G(τₖ))`);
* `ψₖ p → p` within `C` at times `τₖ` (`point_tendsto`), and `aₖ → p` within `C`;

so the near-floor lemma gives `d_{Tₖ + τₖ}(aₖ, xₖ) → 0`, and the triangle inequality concludes.
No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis is a binder; neither `ℛ = ℛ*`,
worldline persistence nor an endpoint radius floor is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Floor points near a convergent sequence are close to every sequence with the same limit,
varying ages.** Row points `x'` and `x''` of the rows `φ ∘ κ` at the relative times `-s k`
(eventually), `s k → a > 0`, both converging within `C` to `p`, and row points `x` with the
curvature floor `r_Rm(x k, T - s k) ≥ ρ` eventually and `d_{T - s k}(x'' k, x k) → 0`: then
`d_{T - s k}(x' k, x k) → 0`. See the module docstring. -/
theorem limitRowFloorPointsCloseVaryingNear [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} (ha : 0 < a) {ρ : ℝ}
    (hρ : 0 < ρ) {κ : ℕ → ℕ} (hκ : StrictMono κ) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 a))
    {s' s'' : ℕ → ℝ} {x' x'' x : ∀ k, (Z (φ (κ k))).M} {p : R.flow.SpaceTime}
    (hsev : ∀ᶠ k in atTop, s' k = -s k) (hsev'' : ∀ᶠ k in atTop, s'' k = -s k)
    (hx : ∀ᶠ k in atTop, ENNReal.ofReal ρ ≤
      curvatureRadius (Z (φ (κ k))).S (x k) ((Z (φ (κ k))).T - s k))
    (hx'p : LimitRowAlongPointsConverge C κ s' x' p)
    (hx''p : LimitRowAlongPointsConverge C κ s'' x'' p)
    (hnear : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      riemannianEDistOf ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T - s k))
        (x k) (x'' k) < ENNReal.ofReal r) :
    ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      riemannianEDistOf ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T - s k))
        (x' k) (x k) < ENNReal.ofReal r := by
  intro r hr
  obtain ⟨A', hA'1, hB⟩ := limitRow_slab_edist_lt_of_floor.{u} (E := E)
  have hA'pos : 0 < A' := one_pos.trans hA'1
  set m : ℝ := min (min (ρ / 2) r) 1 with hm
  have hmpos : 0 < m := lt_min (lt_min (half_pos hρ) hr) one_pos
  set r₀ : ℝ := m / A' with hr₀
  have hr₀pos : 0 < r₀ := div_pos hmpos hA'pos
  have hAr₀ : A' * r₀ = m := by
    rw [hr₀]
    field_simp
  have hmρ : m ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hmr : m ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hm1 : m ≤ 1 := min_le_right _ _
  have hr₀1 : r₀ ≤ 1 := by
    have : r₀ ≤ A' * r₀ := le_mul_of_one_le_left hr₀pos.le hA'1.le
    linarith
  set θ : ℝ := r₀ ^ 2 with hθ
  have hθpos : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    nlinarith
  have hstart : ∀ᶠ i in atTop, (Z (φ (κ i))).shiftStart ≤ -a - 2 :=
    limitRow_eventually_shiftStart_le htol (hZ.1.comp hκ) (-a - 2)
  have hsnear : ∀ᶠ i in atTop, s i ∈ Ioo (a - θ / 4) (a + θ / 4) :=
    hs.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨xs, hxs, hcx⟩ := hx''p
  obtain ⟨xs', hxs', hcx'⟩ := hx'p
  obtain ⟨hT, hker⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hcx
  obtain ⟨-, hker'⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hcx'
  have hT' : Tendsto (fun i => ((xs i).time : ℝ)) atTop (𝓝 (p.time : ℝ)) := hT
  have hxt : (fun i => ((xs i).time : ℝ)) =ᶠ[atTop] fun i => -s i := by
    filter_upwards [hsev''] with i hi
    exact (hxs i).1.trans hi
  have hpt : (p.time : ℝ) = -a := tendsto_nhds_unique (hT'.congr' hxt) hs.neg
  set a₁ : ℝ := -a - 3 * θ / 4 with ha₁
  set b₁ : ℝ := -a - θ / 2 with hb₁
  have hab₁ : a₁ < b₁ := by rw [ha₁, hb₁]; linarith
  have hwin : ∀ τ ∈ Icc a₁ b₁, τ ∈ R.times ∧ τ < (p.time : ℝ) := fun τ hτ => by
    rw [hpt, hZ.2.1, mem_Iic]
    constructor <;> linarith [hτ.2]
  have hwin0 : ∀ τ ∈ Icc a₁ b₁, τ ∈ Iic (0 : ℝ) := fun τ hτ => by
    rw [mem_Iic]
    linarith [hτ.2]
  have hconv := hker a₁ b₁ fun τ hτ => ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩
  have hconv' := hker' a₁ b₁ fun τ hτ => ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal ((b₁ - a₁) / 2) :=
    ENNReal.ofReal_pos.2 (by linarith)
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (r₀ / 6) := ENNReal.ofReal_pos.2 (by positivity)
  have hev := hconv.eventually_exceptional hδ hε
  have hev' := hconv'.eventually_exceptional hδ hε
  filter_upwards [hev, hev', hstart, hsnear, hsev, hsev'', hx, hnear (r₀ / 3) (by positivity)]
    with i ⟨E₁, hE₁, hg₁⟩ ⟨E₂, hE₂, hg₂⟩ hsi hsni hs'i hs''i hxi hni
  obtain ⟨τ, hτ, hτ₁, hτ₂⟩ := MetricFlow.exists_mem_Icc_not_mem_of_volume_lt hab₁ hE₁ hE₂
  obtain ⟨hn₁, h0₁, hc₁, hw₁⟩ := hg₁ τ ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩ (hwin0 τ hτ) hτ hτ₁
  obtain ⟨hn₂, h0₂, hc₂, hw₂⟩ := hg₂ τ ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩ (hwin0 τ hτ) hτ hτ₂
  have key := MetricFlow.wassersteinOnePrimal_le_of_map_le
    (e := C.embedding (some (κ i)) ⟨τ, hc₁.1⟩) (e' := C.embedding none ⟨τ, hc₁.2⟩) _ _ _
    (C.isometry_embedding _ _) (C.isometry_embedding _ _) hw₂ hw₁
  have hT₁ : ((xs i).time : ℝ) = -s i := (hxs i).1.trans hs''i
  have hT₂ : ((xs' i).time : ℝ) = -s i := (hxs' i).1.trans hs'i
  have hs₀mem : -s i - θ ∈ Icc (Z (φ (κ i))).shiftStart 0 :=
    ⟨by linarith [hsni.2], by linarith [hsni.1, hτ.1, hτ.2]⟩
  let s₀ : Icc (Z (φ (κ i))).shiftStart 0 := ⟨-s i - θ, hs₀mem⟩
  let τI : Icc (Z (φ (κ i))).shiftStart 0 := ⟨τ, hn₁.1⟩
  have hs₀τ : s₀ ≤ τI := show -s i - θ ≤ τ by linarith [hτ.1, hsni.1]
  have hτT₁ : τI ≤ (xs i).time := show τ ≤ ((xs i).time : ℝ) by
    rw [hT₁]
    linarith [hτ.2, hsni.2]
  have hτT₂ : τI ≤ (xs' i).time := show τ ≤ ((xs' i).time : ℝ) by
    rw [hT₂]
    linarith [hτ.2, hsni.2]
  have hmono := MetricFlow.wassersteinOnePrimal_kernelProbability_mono
    (Z (φ (κ i))).slabPair.flow (xs' i).point (xs i).point s₀ τI hs₀τ hτT₂ hτT₁
  have hval := MetricFlow.ConjugateHeatFlow.wassersteinOnePrimal_kernel_val_le
    (Z (φ (κ i))).slabConjugate (hs₀τ.trans hτT₂) (hs₀τ.trans hτT₁)
    (xs' i).point (xs i).point
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (r₀ / 6) = ENNReal.ofReal (r₀ / 3) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  -- the kernels of `x''` and `x'` at `-s i - θ`
  have hW'' : wassersteinOnePrimal
      ((Z (φ (κ i))).slabFlow.kernelProbability s₀ (xs i).time
        (hs₀τ.trans hτT₁) (xs i).point.val)
      ((Z (φ (κ i))).slabFlow.kernelProbability s₀ (xs' i).time
        (hs₀τ.trans hτT₂) (xs' i).point.val) ≤ ENNReal.ofReal (r₀ / 3) := by
    rw [wassersteinOnePrimal_comm, ← h2]
    exact (hval.trans hmono).trans key
  -- the kernels of `x` and `x''` at `-s i - θ`
  have hWx : wassersteinOnePrimal
      ((Z (φ (κ i))).slabFlow.kernelProbability s₀ (xs i).time
        (hs₀τ.trans hτT₁) (x i))
      ((Z (φ (κ i))).slabFlow.kernelProbability s₀ (xs i).time
        (hs₀τ.trans hτT₁) (xs i).point.val) < ENNReal.ofReal (r₀ / 3) := by
    refine (MetricFlow.wassersteinOnePrimal_kernel_le_edist _ _ _ _ _ _).trans_lt ?_
    change riemannianEDistOf ((Z (φ (κ i))).shiftMetric ((xs i).time : ℝ)) (x i)
      (xs i).point.val < _
    rw [limitRow_shiftMetric_eq, hT₁, (hxs i).2, ← sub_eq_add_neg]
    exact hni
  have hW : wassersteinOnePrimal
      ((Z (φ (κ i))).slabFlow.kernelProbability s₀ (xs i).time
        (hs₀τ.trans hτT₁) (x i))
      ((Z (φ (κ i))).slabFlow.kernelProbability s₀ (xs' i).time
        (hs₀τ.trans hτT₂) (xs' i).point.val) < ENNReal.ofReal r₀ := by
    refine (wassersteinOnePrimal_triangle _ ((Z (φ (κ i))).slabFlow.kernelProbability s₀
      (xs i).time (hs₀τ.trans hτT₁) (xs i).point.val) _).trans_lt ?_
    have hW''' := hW''.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (show r₀ / 3 < r₀ / 2 by linarith))
    calc _ < ENNReal.ofReal (r₀ / 3) + ENNReal.ofReal (r₀ / 2) := ENNReal.add_lt_add hWx hW'''
      _ = ENNReal.ofReal (5 * r₀ / 6) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ < ENNReal.ofReal r₀ := (ENNReal.ofReal_lt_ofReal_iff hr₀pos).2 (by linarith)
  have hfl : ENNReal.ofReal ρ ≤ curvatureRadius (Z (φ (κ i))).S (x i)
      ((Z (φ (κ i))).T + ((xs i).time : ℝ)) := by
    rw [hT₁, ← sub_eq_add_neg]
    exact hxi
  have hAr : A' * r₀ ≤ ρ / 2 := by
    rw [hAr₀]
    exact hmρ
  have hd := hB (Z (φ (κ i))) ρ r₀ hρ hr₀pos hAr (xs i).time (xs' i).time s₀
    (hT₂.trans hT₁.symm) (show -s i - θ = ((xs i).time : ℝ) - r₀ ^ 2 by rw [hT₁])
    (hs₀τ.trans hτT₁) (hs₀τ.trans hτT₂) (x i) (xs' i).point.val hfl hW
  rw [← (hxs' i).2, sub_eq_add_neg, ← hT₁]
  refine hd.trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [hAr₀]
  exact hmr

/-- Convergence within a reindex depends on the index map only through its values. -/
private theorem rcv_reindex_congr [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {f f' : Option ℕ → Option ℕ} (hf : f = f')
    {x : ∀ o, (limitRowFamily Z φ R (f o)).flow.SpaceTime}
    {x' : ∀ o, (limitRowFamily Z φ R (f' o)).flow.SpaceTime} (hx : HEq x x')
    (hc : (C.reindex f).PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅) :
    (C.reindex f').PointConvergesWithin (fun o => (x' o).time) (fun o => (x' o).point) ∅ := by
  subst hf
  cases hx
  exact hc

/-- Row points converging within `C` along the whole sequence converge along `κ = id` at their
own times. -/
theorem LimitRowPointConverges.along [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {z : R.flow.SpaceTime} {a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime}
    (h : LimitRowPointConverges C z a) :
    LimitRowAlongPointsConverge C id (fun k => ((a k).time : ℝ)) (fun k => (a k).point.val) z := by
  refine ⟨a, fun _ => ⟨rfl, rfl⟩, ?_⟩
  have hf : (id : Option ℕ → Option ℕ) = Option.map id := Option.map_id.symm
  have hx : HEq (limitRowFamilyPoint z a)
      (MetricFlow.SmoothConvergence.extend
        (P := fun o => limitRowFamily Z φ R (o.map id)) z a) := by
    refine Function.hfunext rfl fun o o' ho => ?_
    cases ho
    cases o <;> rfl
  exact rcv_reindex_congr (C := C) hf hx h

open Metric DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence

/-- **Times along a subsequence, extended to the whole sequence.** For `κ` strictly increasing
and times `τ m → t₀ ∈ (w, 0)` lying in the slabs of the rows `φ (κ m)`, there are slab times
`s k ∈ [shiftStart, 0)` of all the rows `φ k` with `s k → t₀` and eventually `s (κ m) = τ m`. -/
theorem exists_slabTimes_extend [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) {w t₀ : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < w) (ht₀ : t₀ ∈ Ioo w 0) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 t₀))
    (hτs : ∀ m, (Z (φ (κ m))).shiftStart ≤ τ m) :
    ∃ s : ℕ → ℝ, (∀ k, s k ∈ Ico (Z (φ k)).shiftStart 0) ∧ Tendsto s atTop (𝓝 t₀) ∧
      ∀ᶠ m in atTop, s (κ m) = τ m := by
  classical
  set τ' : ℕ → ℝ := fun m => if τ m < 0 then τ m else lrwspTime Z φ t₀ (κ m) with hτ'
  have hτ'mem : ∀ m, τ' m ∈ Ico (Z (φ (κ m))).shiftStart 0 := by
    intro m
    simp only [hτ']
    split_ifs with h
    · exact ⟨hτs m, h⟩
    · exact Ioo_subset_Ico_self (lrwspTime_mem Z φ _ _)
  have hτneg : ∀ᶠ m in atTop, τ m < 0 := hτ.eventually (gt_mem_nhds ht₀.2)
  have hτ'eq : ∀ᶠ m in atTop, τ' m = τ m := by
    filter_upwards [hτneg] with m hm
    simp only [hτ', hm, ↓reduceIte]
  have hτ'lim : Tendsto τ' atTop (𝓝 t₀) := hτ.congr' (hτ'eq.mono fun m hm => hm.symm)
  let s : ℕ → ℝ := fun k => if h : ∃ m, κ m = k then τ' (Classical.choose h)
    else lrwspTime Z φ t₀ k
  have hsκ : ∀ m, s (κ m) = τ' m := by
    intro m
    have h : ∃ m', κ m' = κ m := ⟨m, rfl⟩
    simp only [s, h, ↓reduceDIte]
    rw [hκ.injective (Classical.choose_spec h)]
  refine ⟨s, fun k => ?_, ?_, hτ'eq.mono fun m hm => (hsκ m).trans hm⟩
  · by_cases h : ∃ m, κ m = k
    · obtain ⟨m, rfl⟩ := h
      rw [hsκ]
      exact hτ'mem m
    · simp only [s, h, ↓reduceDIte]
      exact Ioo_subset_Ico_self (lrwspTime_mem Z φ _ k)
  · rw [tendsto_def]
    intro V hV
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hτ'lim hV)
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 ((tendsto_lrwspTime Z φ hlt ht₀.1 ht₀.2) hV)
    rw [mem_atTop_sets]
    refine ⟨max K₁ (κ M₀ + 1), fun k hk => ?_⟩
    by_cases h : ∃ m, κ m = k
    · obtain ⟨m, rfl⟩ := h
      rw [mem_preimage, hsκ]
      refine hM₀ m ?_
      by_contra hm
      have := hκ.monotone (not_le.1 hm).le
      have := (le_max_right _ _).trans hk
      omega
    · simp only [mem_preimage, s, h, ↓reduceDIte]
      exact hK₁ k ((le_max_left _ _).trans hk)

/-- **The converse of Theorem 9.31(c) at varying times, along a subsequence.** For glued maps `D`
along the whole sequence tied to `C`, `p ∈ ℛ*`, and row points `y m` of the rows `φ (κ m)`
converging within `C` to `p` at the times `τ m`: eventually `d_{T + τ m}(ψ_{κ m} p, y m) < r`
for every `r > 0`. See the module docstring. -/
theorem limitRowCentreVaryingAlong [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {w : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < w)
    (hS : Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w)}
    (D : LimitRowSpacetimeMapsAlong'' Z φ R C M w hI hIn hcompat id) {p : R.flow.SpaceTime}
    (hp : p ∈ limitRowStar Z φ R C M w hI hIn hcompat) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {τ : ℕ → ℝ} {y : ∀ m, (Z (φ (κ m))).M} (hy : LimitRowAlongPointsConverge C κ τ y p) :
    ∀ r : ℝ, 0 < r → ∀ᶠ m in atTop,
      riemannianEDistOf ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + τ m))
        (D.map (κ m) p) (y m) < ENNReal.ofReal r := by
  intro r hr
  classical
  have hR : R.times = Iic 0 := hZ.2.1
  set Star := limitRowStar Z φ R C M w hI hIn hcompat with hStar
  have hSo : IsOpen Star := isOpen_limitRowStar hR hS hI hIn hcompat
  have hpw : (p.time : ℝ) ∈ Ioo w 0 := hp.1
  set t₀ : ℝ := (p.time : ℝ) with ht₀
  obtain ⟨c, c', hs, -, hint, -, q₀, -, -, -, -, hq₀⟩ :=
    D.exists_chart_ball hR hp rfl hpw.2
  set y₀ := c'.symm q₀ with hy₀
  -- the chart worldline through `p`
  let G : ℝ → R.flow.SpaceTime := fun σ =>
    if h : σ ∈ c.times then c.toSpaceTime (y₀, ⟨σ, h⟩) else p
  have hGt : ∀ σ (h : σ ∈ c.times), G σ = c.toSpaceTime (y₀, ⟨σ, h⟩) := fun σ h => by
    simp only [G, h, ↓reduceDIte]
  have hGtime : ∀ σ ∈ c.times, ((G σ).time : ℝ) = σ := fun σ h => by
    rw [hGt σ h]
    rfl
  have hGp : G t₀ = p := by
    rw [hGt t₀ hs]
    exact hq₀
  have hGc : ∀ σ ∈ interior c.times, ContinuousAt G σ := by
    intro σ hσ
    have h1 : ContinuousWithinAt G c.times σ := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict _ (interior_subset hσ)]
      have he : c.times.domRestrict G = fun s => c.toSpaceTime (y₀, s) :=
        funext fun s => hGt s s.2
      rw [he]
      exact (c.isOpenEmbedding_toSpaceTime.continuous.comp
        (Continuous.prodMk continuous_const continuous_id)).continuousAt
    exact h1.continuousAt (mem_interior_iff_mem_nhds.1 hσ)
  -- a compact piece of the worldline inside `ℛ*`, and the curvature floor on it
  have hnb : interior c.times ∩ G ⁻¹' Star ∈ 𝓝 t₀ :=
    inter_mem (isOpen_interior.mem_nhds hint)
      ((hGc t₀ hint).preimage_mem_nhds (hSo.mem_nhds (by rw [hGp]; exact hp)))
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 hnb
  have hIcc : Icc (t₀ - δ / 2) (t₀ + δ / 2) ⊆ interior c.times ∩ G ⁻¹' Star := by
    intro σ hσ
    refine hδb ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hσ.1, hσ.2]
  set Q := G '' Icc (t₀ - δ / 2) (t₀ + δ / 2) with hQ
  have hQc : IsCompact Q :=
    isCompact_Icc.image_of_continuousOn fun σ hσ => (hGc σ (hIcc hσ).1).continuousWithinAt
  have hQs : Q ⊆ Star := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact (hIcc hσ).2
  obtain ⟨ρ, hρ, hρQ⟩ := D.radius_lower Q hQc hQs
  -- the times of the row points
  obtain ⟨ys, hys, hyc⟩ := id hy
  have hτ : Tendsto τ atTop (𝓝 t₀) := by
    have hT : Tendsto (fun i => ((ys i).time : ℝ)) atTop (𝓝 t₀) :=
      ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hyc).1
    exact hT.congr fun m => (hys m).1
  have hτs : ∀ m, (Z (φ (κ m))).shiftStart ≤ τ m := fun m => by
    rw [← (hys m).1]
    exact (ys m).time.2.1
  have hτI : ∀ᶠ m in atTop, τ m ∈ Icc (t₀ - δ / 2) (t₀ + δ / 2) :=
    hτ.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hGτ : Tendsto (fun m => G (τ m)) atTop (𝓝 p) := by
    have h := (hGc t₀ hint).tendsto.comp hτ
    rwa [hGp] at h
  -- `ψ_{κ m} p → p` within `C` at the times `τ m`
  obtain ⟨sτ, hsτmem, hsτ, hsτeq⟩ := exists_slabTimes_extend Z φ hlt hpw hκ hτ hτs
  have hDp := (D.point_tendsto p hp sτ hsτ hsτmem).comp' hκ
  have hκt := hκ.tendsto_atTop
  -- the floor points `ψ_{κ m} G(τ m)` are near `ψ_{κ m} p`
  have hnear : ∀ r : ℝ, 0 < r → ∀ᶠ m in atTop,
      riemannianEDistOf ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T - -τ m))
        (D.map (κ m) (G (τ m))) (D.map (κ m) p) < ENNReal.ofReal r := by
    intro r hr
    obtain ⟨U, hU, hUev⟩ := limitRowMapLocalDistance htol hZ hlt hS
      D.toLimitRowSpacetimeMapsAlong' hp (half_pos hr)
    filter_upwards [hκt.eventually hUev, hGτ hU, hτI] with m hk hkU hkI
    have h := hk (G (τ m)) hkU (τ m) (Or.inr (hGtime _ (interior_subset (hIcc hkI).1)).symm)
    rw [riemannianEDistOf_comm, sub_neg_eq_add]
    exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 (half_lt_self hr))
  have hfloor : ∀ᶠ m in atTop, ENNReal.ofReal ρ ≤
      curvatureRadius (Z (φ (κ m))).S (D.map (κ m) (G (τ m))) ((Z (φ (κ m))).T - -τ m) := by
    filter_upwards [hκt.eventually hρQ, hτI] with m hk hkI
    have h := hk (G (τ m)) ⟨τ m, hkI, rfl⟩
    rwa [hGtime _ (interior_subset (hIcc hkI).1), ← sub_neg_eq_add] at h
  have hclose := limitRowFloorPointsCloseVaryingNear (E := E) htol hZ (a := -t₀)
    (by linarith [hpw.2]) hρ hκ (s := fun m => -τ m) hτ.neg
    (s' := τ) (s'' := fun m => sτ (κ m)) (x' := y) (x'' := fun m => D.map (κ m) p)
    (x := fun m => D.map (κ m) (G (τ m))) (Eventually.of_forall fun m => (neg_neg _).symm)
    (hsτeq.mono fun m hm => hm.trans (neg_neg _).symm) hfloor hy hDp hnear
  filter_upwards [hclose (r / 2) (half_pos hr), hnear (r / 2) (half_pos hr)] with m h1 h2
  rw [sub_neg_eq_add] at h1 h2
  calc _ ≤ riemannianEDistOf ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + τ m))
          (D.map (κ m) p) (D.map (κ m) (G (τ m))) +
        riemannianEDistOf ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + τ m))
          (D.map (κ m) (G (τ m))) (y m) := riemannianEDistOf_triangle _ _ _ _
    _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := by
        rw [riemannianEDistOf_comm _ (D.map (κ m) p), riemannianEDistOf_comm _ (D.map _ _)
          (y m)]
        exact ENNReal.add_lt_add h2 h1
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le]
        congr 1
        ring

/-- **Child B1b, with no children** (`Thm1560RowCentreVaryingStatement`): the case `κ = id` of
`limitRowCentreVaryingAlong`. -/
theorem thm1560RowCentreVarying : Thm1560RowCentreVaryingStatement.{u} E := by
  intro _ Y Z htol φ R C hZ w M hlt hS hI hIn hcompat D p hp a ha r hr
  filter_upwards [limitRowCentreVaryingAlong htol hZ hlt hS D hp strictMono_id ha.along r hr]
    with k hk
  rw [limitRow_shiftMetric_eq]
  exact hk

/-- **`Thm1560LimitCutoffStatement' E n 2`, closed** (through
`thm1560LimitCutoff'_of_centreVarying` and `thm1560RowCentreVarying`). -/
theorem thm1560LimitCutoff'_closed {n : ℕ} : Thm1560LimitCutoffStatement'.{u} E n 2 :=
  thm1560LimitCutoff'_of_centreVarying thm1560RowCentreVarying

end RicciFlow.Bamler.Structure
