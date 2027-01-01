/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRadiusW1PointCaptureProof
import RicciFlow.Bamler.Structure.LimitRowWindowBasePStarCapture

/-! # Child `L1-W` of (K′-C): the base point from the radius floor alone

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7248–7285; Bamler, HK paper
arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b), l.1916–1925.

`limitRowRadiusW1WindowBase'` proves `LimitRowRadiusW1WindowBaseStatement'`
(`LimitRowRadiusW1PointCaptureProof.lean:61`), the `W₁` form of `L1`
(`LimitRowRegularScaleWindowBaseStatement'`), by the proof of `L1`
(`limitRowRegularScaleWindowBase'_of_pstarCapture`, `LimitRowRegularScaleWindowBaseProof.lean:104`)
with `ρ := r`:

* `limitRowWindowBasePStarCapture_floorFree` — the `P*` capture
  `limitRowWindowBasePStarCapture` (`LimitRowWindowBasePStarCapture.lean:39`) without the floor
  binder `RegularScaleFloor'` (its proof never reads it); the proof is that proof verbatim;
* the distance step uses `limitRowWindowPStarDistance` (radius only) in place of
  `limitRowWindowPStarDistance_of_regularScaleFloor'`, fed with the binder `r_Rm ≥ r`;
* the radius step `selbrRowRadius_le_of_close` reads the same binder.

The `W₁` bound `D₁` and `LimitRowsAlmostStaticSelfsimilar Z` are not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The `P*` capture without the floor.** `LimitRowWindowBasePStarCaptureStatement`
(`LimitRowRegularScaleWindowBaseProof.lean:61`) with its binders `ρ` and `RegularScaleFloor'`
removed; the proof is that of `limitRowWindowBasePStarCapture`, which never uses them. -/
theorem limitRowWindowBasePStarCapture_floorFree :
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
      ∀ (_ : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, MeasureTheory.metricVariance (μ.probability t).toMeasure (μ.probability t).toMeasure ≤
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (-a - t))) →
        MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
          (C.reindex (Option.map σ))
          (fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
            Iio (o.elim (-a) fun n => ((xs n).time : ℝ)))
          (fun _ => inter_subset_left)
          (fun o => match o with
            | none => μ
            | some n => MetricFlow.kernelFlowFrom _ (xs n).time (xs n).point
                inter_subset_left fun _ hs => hs.2.le) ∅ →
      ∀ (a₀ : ℝ), a₀ < -a → ∀ (M : ℕ),
        (∀ k, (Z ((φ ∘ σ) (k + M))).shiftStart < a₀) →
      ∀ (_ : Setting (lrwcP Z φ R σ M a₀) (lrwcC Z φ R C σ M a₀) (∅ ∩ Ioo a₀ 0)
          (bamlerHn (Module.finrank ℝ E))),
      ∀ r : ℝ≥0, 0 < r → ∀ δ : ℝ, 0 < δ →
      ∃ t₀ : ℝ, -a - δ < t₀ ∧ t₀ < -a ∧
      ∃ (z : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime)
        (zs : ∀ k, (lrwcP Z φ R σ M a₀ (some k)).flow.SpaceTime),
        (z.time : ℝ) = t₀ ∧ (∀ k, ((zs k).time : ℝ) = t₀) ∧
        (lrwcC Z φ R C σ M a₀).PointConvergesWithin (fun o => (extend z zs o).time)
          (fun o => (extend z zs o).point) (∅ ∩ Ioo a₀ 0) ∧
        ∀ᶠ k in atTop, ∃ hb : ((xs (k + M)).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ∈
            Icc (Z (φ (σ (k + M)))).shiftStart 0,
          lrwbSlabPoint (zs k) ∈ (Z (φ (σ (k + M)))).slabPair.flow.parabolicNeighborhood
            (xs (k + M)) (2 * r) (2 * r ^ 2) (2 * r ^ 2) hb := by
  intro _ Y Z hlim φ R C hZ a ha σ hσ s hs xs hxt ha' μ hvar hμ a₀ ha₀ M hlt hS r hr
    δ hδ
  -- constants
  set H : ℝ := ((bamlerHn (Module.finrank ℝ E) : ℝ≥0) : ℝ) with hH_def
  have hH0 : 0 ≤ H := NNReal.coe_nonneg _
  set rr : ℝ := (r : ℝ) with hrr
  have hr0 : 0 < rr := NNReal.coe_pos.mpr hr
  set δ' : ℝ := min (min δ (rr ^ 2 / 2)) (rr ^ 2 / (16 * (H + 1))) with hδ'_def
  have hδ'0 : 0 < δ' := lt_min (lt_min hδ (by positivity)) (by positivity)
  have hδ'δ : δ' ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'r : δ' ≤ rr ^ 2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'H : δ' ≤ rr ^ 2 / (16 * (H + 1)) := min_le_right _ _
  have hHδ : H * δ' < (rr / 4) ^ 2 := by
    have h1 : H * (rr ^ 2 / (16 * (H + 1))) = (rr / 4) ^ 2 * (H / (H + 1)) := by
      field_simp
      ring
    calc H * δ' ≤ H * (rr ^ 2 / (16 * (H + 1))) := mul_le_mul_of_nonneg_left hδ'H hH0
      _ = (rr / 4) ^ 2 * (H / (H + 1)) := h1
      _ < (rr / 4) ^ 2 := mul_lt_of_lt_one_right (by positivity)
          ((div_lt_one (by positivity)).mpr (by linarith))
  -- the time `t₀`
  set lo : ℝ := max a₀ (-a - δ') with hlo_def
  have hlo : lo < -a := max_lt ha₀ (by linarith)
  set t₀ : ℝ := (lo + -a) / 2 with ht₀_def
  have hlot : lo < t₀ := by linarith
  have ht₀a : t₀ < -a := by linarith
  have ha₀t : a₀ < t₀ := (le_max_left _ _).trans_lt hlot
  have hδt : -a - δ' < t₀ := (le_max_right _ _).trans_lt hlot
  have ht₀0 : t₀ < 0 := by linarith
  have hRt : ∀ t : ℝ, t ≤ 0 → t ∈ R.times := fun t ht => by
    rw [hZ.2.1]
    exact ht
  -- the base point `z`
  let T0 : ↥(R.times ∩ Iio (-a)) := ⟨t₀, hRt t₀ ht₀0.le, ht₀a⟩
  obtain ⟨y, hy⟩ := pstarCap_exists_point_lintegral_edist_le (μ.probability T0)
  have hm : ∫⁻ x, edist y x ∂(μ.probability T0 : Measure _) < ENNReal.ofReal (rr / 4) := by
    refine hy.trans_lt ?_
    have hv := hvar T0
    have hpos : 0 ≤ H * (-a - t₀) := mul_nonneg hH0 (by linarith)
    have hlt' : (H * (-a - t₀)) ^ (1 / (2 : ℝ)) < rr / 4 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by positivity)]
      calc H * (-a - t₀) ≤ H * δ' := mul_le_mul_of_nonneg_left (by linarith) hH0
        _ < (rr / 4) ^ 2 := hHδ
    calc _ ≤ (ENNReal.ofReal (H * (-a - t₀))) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hv (by norm_num)
      _ = ENNReal.ofReal ((H * (-a - t₀)) ^ (1 / (2 : ℝ))) :=
          ENNReal.ofReal_rpow_of_nonneg hpos (by norm_num)
      _ < ENNReal.ofReal (rr / 4) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt'
  let z : (lrwcP Z φ R σ M a₀ none).flow.SpaceTime :=
    ⟨⟨t₀, ⟨(show t₀ ∈ Iic (0 : ℝ) from ht₀0.le), ha₀t, ht₀0⟩, hRt t₀ ht₀0.le⟩, y⟩
  -- the exact-time approximants
  have hrow : ∀ k : ℕ, ((z.time : ℝ)) ∈ (lrwcP Z φ R σ M a₀ (some k)).times := fun k => by
    have h1 : t₀ ∈ Icc (Z ((φ ∘ σ) (k + M))).shiftStart 0 := ⟨((hlt k).trans ha₀t).le, ht₀0.le⟩
    exact ⟨⟨h1, ha₀t, ht₀0⟩, (Z ((φ ∘ σ) (k + M))).slabPair_isFullyDefinedOn h1⟩
  obtain ⟨zs, hzst, hconv⟩ := Setting.pstarCap_exists_pointConvergesWithin_extend_time hS z hrow
  refine ⟨t₀, by linarith, ht₀a, z, zs, rfl, hzst, hconv, ?_⟩
  -- read the window convergence in `C` itself
  let g : Option ℕ → Option ℕ := Option.map (fun k => σ (k + M))
  let f : Option ℕ → Option ℕ := Option.map (· + M)
  let X₁ : ∀ o, ((limitRowFamily Z (φ ∘ σ) R (f o)).restrict
      (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).flow.SpaceTime :=
    extend (P := lrwcP Z φ R σ M a₀) z zs
  have h1 : (restrictIndexedCorrespondence (fun o => limitRowFamily Z (φ ∘ σ) R (f o))
      ((thm1528SubseqCorrespondence Z φ R C σ).reindex f) (Ioo a₀ 0)).PointConvergesWithin
      (fun o => (X₁ o).time) (fun o => (X₁ o).point) (∅ ∩ Ioo a₀ 0) := hconv
  let X : ∀ o, ((limitRowFamily Z φ R (g o)).restrict
      (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).flow.SpaceTime := fun o => match o with
    | none => X₁ none
    | some j => X₁ (some j)
  have hX : HEq X₁ X := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o <;> rfl
  have h2 := lrwc_window_transport (W := Ioo a₀ 0) (J := ∅ ∩ Ioo a₀ 0) C (Option.map σ) f g
    (funext fun o => by cases o <;> rfl) (thm1528_subseq_domains_eq Z φ σ)
    (thm1528_subseq_family_heq Z φ σ R) (thm1528SubseqCorrespondence_heq Z φ R C σ) hX h1
  obtain ⟨-, hD⟩ := (Correspondence.pointConvergesWithin_iff _ _ _ _).1 h2
  -- the compact interval of good times
  have hrr2 : 0 < rr ^ 2 := by positivity
  set lo2 : ℝ := max a₀ (-a - rr ^ 2) with hlo2_def
  have hlo2 : lo2 < t₀ := max_lt ha₀t (by linarith)
  set b₁ : ℝ := (2 * lo2 + t₀) / 3 with hb₁_def
  set b₂ : ℝ := (lo2 + 2 * t₀) / 3 with hb₂_def
  have hb12 : b₁ < b₂ := by linarith
  have hb1 : lo2 < b₁ := by linarith
  have hb2 : b₂ < t₀ := by linarith
  have hab1 : a₀ < b₁ := (le_max_left _ _).trans_lt hb1
  have hrb1 : -a - rr ^ 2 < b₁ := (le_max_right _ _).trans_lt hb1
  obtain ⟨-, -, E', -, hE'ev, hE'vol, hE'W⟩ := hD b₁ b₂ (fun t ht =>
    ⟨⟨⟨mem_Iic.2 (by linarith [ht.2]), (by linarith [ht.1] : a₀ < t),
      (by linarith [ht.2] : t < 0)⟩, hRt t (by linarith [ht.2])⟩,
      (by linarith [ht.2] : t < t₀)⟩)
  obtain ⟨-, -, E, -, hEev, hEvol, hEW⟩ := hμ b₁ b₂ (fun t ht =>
    ⟨hRt t (by linarith [ht.2]), (by linarith [ht.2] : t < -a)⟩)
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (rr / 4) := ENNReal.ofReal_pos.2 (by positivity)
  have hhalf : (0 : ℝ≥0∞) < ENNReal.ofReal ((b₂ - b₁) / 2) := ENNReal.ofReal_pos.2 (by linarith)
  have hM := tendsto_add_atTop_nat M
  have ev1 : ∀ᶠ k in atTop, volume (E (k + M)) < ENNReal.ofReal ((b₂ - b₁) / 2) :=
    hM.eventually (hEvol.eventually (gt_mem_nhds hhalf))
  have ev2 : ∀ᶠ k in atTop, volume (E' k) < ENNReal.ofReal ((b₂ - b₁) / 2) :=
    hE'vol.eventually (gt_mem_nhds hhalf)
  have ev3 := hM.eventually hEev
  have ev4 := hM.eventually (hEW _ hε)
  have ev6 : ∀ᶠ k in atTop, |s (k + M) - a| < rr ^ 2 / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp (hs.comp hM)) (rr ^ 2 / 2) (by positivity)] with k hk
    rwa [Real.dist_eq] at hk
  have ev7 : ∀ᶠ k in atTop, (Z (φ (σ (k + M)))).shiftStart < -a - 3 * rr ^ 2 :=
    ((LimitRow.shiftStart_tendsto_atBot Z hlim).comp
      ((hZ.1.tendsto_atTop.comp hσ.tendsto_atTop).comp hM)).eventually (eventually_lt_atBot _)
  filter_upwards [ev1, ev2, ev3, ev4, hE'ev, hE'W _ hε, ev6, ev7] with k hv1 hv2 hc3 hW4 hc5 hW5
    hsk hstk
  obtain ⟨t, htI, htE, htE'⟩ := pstarCap_exists_good_time hb12 (E (k + M)) (E' k) hv1 hv2
  have hta₀ : a₀ < t := hab1.trans_le htI.1
  have htt₀ : t < t₀ := htI.2.trans_lt hb2
  have ht0 : t ≤ 0 := by linarith
  have hsk1 : -a - rr ^ 2 / 2 < -s (k + M) := by
    rw [abs_lt] at hsk
    linarith [hsk.2]
  have hsk2 : -s (k + M) < -a + rr ^ 2 / 2 := by
    rw [abs_lt] at hsk
    linarith [hsk.1]
  -- the `μ`-side at the good time
  obtain ⟨-, hEq3, hCom3⟩ := hc3
  have hmem3 := @hCom3 t ⟨⟨⟨hRt t ht0, (by linarith : t < -a)⟩, ⟨mem_Iic.2 ht0, htI⟩⟩, htE⟩
  have hn3 := ((Set.ext_iff.1 hEq3 t).2
    ⟨⟨⟨hRt t ht0, (by linarith : t < -a)⟩, ⟨mem_Iic.2 ht0, htI⟩⟩, htE⟩).1.1
  have h4 := hW4 t hn3 ⟨hRt t ht0, (by linarith : t < -a)⟩ hmem3 htE
  -- the `z`-side at the good time
  obtain ⟨-, hEq5, hCom5⟩ := hc5
  have hIoo : t ∈ Ioo a₀ 0 := ⟨hta₀, by linarith⟩
  have hmem5 := @hCom5 t ⟨⟨⟨⟨⟨mem_Iic.2 ht0, hIoo⟩, hRt t ht0⟩, (htt₀ : t < t₀)⟩,
    ⟨⟨mem_Iic.2 ht0, hIoo⟩, htI⟩⟩, htE'⟩
  have hn5 := ((Set.ext_iff.1 hEq5 t).2 ⟨⟨⟨⟨⟨mem_Iic.2 ht0, hIoo⟩, hRt t ht0⟩, (htt₀ : t < t₀)⟩,
    ⟨⟨mem_Iic.2 ht0, hIoo⟩, htI⟩⟩, htE'⟩).1.1
  have h5 := hW5 t hn5 ⟨⟨⟨mem_Iic.2 ht0, hIoo⟩, hRt t ht0⟩, (htt₀ : t < t₀)⟩ hmem5 htE'
  -- the `P*` membership
  have hzk : ((zs k).time : ℝ) = t₀ := hzst k
  have hbase : ((xs (k + M)).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ∈
      Icc (Z (φ (σ (k + M)))).shiftStart 0 := by
    rw [hxt (k + M)]
    push_cast
    constructor <;> linarith
  refine ⟨hbase, ?_⟩
  have hx2 : ((xs (k + M)).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ≤ t := by
    rw [hxt (k + M)]
    push_cast
    linarith [htI.1]
  have hyle : (⟨((xs (k + M)).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ), hbase⟩ :
      (Z (φ (σ (k + M)))).slabPair.times) ≤ (lrwbSlabPoint (zs k)).time := by
    change ((xs (k + M)).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ≤ ((zs k).time : ℝ)
    linarith
  refine ⟨hyle, ?_, ?_⟩
  · change ((zs k).time : ℝ) ≤ ((xs (k + M)).time : ℝ) + ((2 * r ^ 2 : ℝ≥0) : ℝ)
    rw [hzk, hxt (k + M)]
    push_cast
    linarith
  let F := (Z (φ (σ (k + M)))).slabPair.flow
  let tS : (Z (φ (σ (k + M)))).slabPair.times := ⟨t, hn3.1⟩
  have hbt : (⟨((xs (k + M)).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ), hbase⟩ :
      (Z (φ (σ (k + M)))).slabPair.times) ≤ tS := by
    change ((xs (k + M)).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ≤ t
    exact hx2
  have htx : tS ≤ (xs (k + M)).time := by
    change t ≤ ((xs (k + M)).time : ℝ)
    exact le_of_lt hn3.2
  have htz : tS ≤ (lrwbSlabPoint (zs k)).time := by
    change t ≤ ((zs k).time : ℝ)
    rw [hzk]
    exact htt₀.le
  have hmono := wassersteinOnePrimal_kernel_mono_of_terminal_times F _ tS _ _ hbt htx htz
    (xs (k + M)).point (lrwbSlabPoint (zs k)).point
  refine hmono.trans_lt ?_
  let T0' : ↥(R.times ∩ Iio (-a)) := ⟨t, hRt t ht0, (by linarith : t < -a)⟩
  have hTle : T0' ≤ T0 := by
    change t ≤ t₀
    exact htt₀.le
  have hmid := pstarCap_conjugate_kernel_le
    (R.flow.restrict (inter_subset_left : R.times ∩ Iio (-a) ⊆ R.times)) μ T0' T0 hTle y
  have hi : Isometry (fun p : F.Slice tS => ((C.reindex (Option.map σ)).restrictTime
      (inter_subset_left : Iic (0 : ℝ) ∩ Icc b₁ b₂ ⊆ Iic 0)).embedding
        (some (k + M)) ⟨t, hmem3.1⟩ p) :=
    fun p q => ((C.reindex (Option.map σ)).restrictTime
      (inter_subset_left : Iic (0 : ℝ) ∩ Icc b₁ b₂ ⊆ Iic 0)).isometry_embedding
        (some (k + M)) ⟨t, hmem3.1⟩ p q
  have hj : Isometry (fun p : (R.flow.restrict
      (inter_subset_left : R.times ∩ Iio (-a) ⊆ R.times)).Slice T0' =>
        ((C.reindex (Option.map σ)).restrictTime
      (inter_subset_left : Iic (0 : ℝ) ∩ Icc b₁ b₂ ⊆ Iic 0)).embedding none ⟨t, hmem3.2⟩ p) :=
    fun p q => ((C.reindex (Option.map σ)).restrictTime
      (inter_subset_left : Iic (0 : ℝ) ∩ Icc b₁ b₂ ⊆ Iic 0)).isometry_embedding
        none ⟨t, hmem3.2⟩ p q
  have hch := pstarCap_wassersteinOnePrimal_chain hi hj
    (F.kernelProbability tS (xs (k + M)).time htx (xs (k + M)).point)
    (F.kernelProbability tS (lrwbSlabPoint (zs k)).time htz (lrwbSlabPoint (zs k)).point)
    (μ.probability T0')
    ((R.flow.restrict (inter_subset_left : R.times ∩ Iio (-a) ⊆ R.times)).kernelProbability
      T0' T0 hTle y)
  refine hch.trans_lt ?_
  have hfin : ENNReal.ofReal (rr / 4) + ∫⁻ x, edist y x ∂(μ.probability T0 : Measure _) +
      ENNReal.ofReal (rr / 4) < ((2 * r : ℝ≥0) : ℝ≥0∞) := by
    calc _ < ENNReal.ofReal (rr / 4) + ENNReal.ofReal (rr / 4) + ENNReal.ofReal (rr / 4) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top
            (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hm)
      _ = ENNReal.ofReal (rr / 4 + rr / 4 + rr / 4) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ((2 * r : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  exact (add_le_add (add_le_add h4 hmid) h5).trans_lt hfin

/-- **`L1-W`** (`LimitRowRadiusW1WindowBaseStatement'`): the proof of `L1`
(`limitRowRegularScaleWindowBase'_of_pstarCapture`) with `ρ := r`, the floor-free `P*` capture and
the radius-only distance step `limitRowWindowPStarDistance`. -/
theorem limitRowRadiusW1WindowBase' : LimitRowRadiusW1WindowBaseStatement'.{u} E := by
  intro _ Y Z hlim _ φ R C hZ a ha ρ _ hρ σ hσ s hs xs hxt hxr _ ha' μ hvar hμ a₀ ha₀ M hlt hS
  obtain ⟨c, Λ, hc, hΛ, hPD⟩ := limitRowWindowPStarDistance.{u} (E := E)
  have hxp : ∀ n, ENNReal.ofReal ρ ≤ curvatureRadius (Z (φ (σ n))).S
      (show (Z (φ (σ n))).M from (xs n).point.val) ((Z (φ (σ n))).T + (xs n).time) := by
    intro n
    rw [hxt n, ← sub_eq_add_neg]
    exact hxr n
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hD : 0 < -a - a₀ := by linarith
  -- the scale `ρ'`
  set ρ' : ℝ := min (min 1 (ρ / (4 * n))) (min ((-a - a₀) / 2) (a / 2)) with hρ'_def
  have hρ'1 : ρ' ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ'n : ρ' ≤ ρ / (4 * n) := (min_le_left _ _).trans (min_le_right _ _)
  have hρ'D : ρ' ≤ (-a - a₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'a : ρ' ≤ a / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρ'0 : 0 < ρ' :=
    lt_min (lt_min one_pos (by positivity)) (lt_min (by linarith) (by linarith))
  have hsq : ρ' ^ 2 ≤ ρ' := by nlinarith
  have hnρ' : n * ρ' ≤ ρ / 4 := by
    calc n * ρ' ≤ n * (ρ / (4 * n)) := mul_le_mul_of_nonneg_left hρ'n (by linarith)
      _ = ρ / 4 := by field_simp
  have hρ'ρ : ρ' ≤ ρ / 4 := by nlinarith
  -- the `P*` radius `r`
  set rr : ℝ := min (c * ρ) (ρ' / (16 * Λ)) with hrr_def
  have hrr0 : 0 < rr := lt_min (by positivity) (by positivity)
  set r : ℝ≥0 := Real.toNNReal rr with hr_def
  have hrcoe : (r : ℝ) = rr := Real.coe_toNNReal _ hrr0.le
  have hr0 : 0 < r := Real.toNNReal_pos.mpr hrr0
  have hrc : (r : ℝ) ≤ c * ρ := by
    rw [hrcoe]
    exact min_le_left _ _
  have hΛr : Λ * r ≤ ρ' / 16 := by
    rw [hrcoe]
    calc Λ * rr ≤ Λ * (ρ' / (16 * Λ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hΛ.le
      _ = ρ' / 16 := by field_simp
  -- the time gap `δ`
  set κ : ℝ := (ρ / 4) ^ 2 / (4 * (n ^ 2 + 1)) with hκ_def
  have hκ0 : 0 < κ := by positivity
  have hκeq : 2 * (n ^ 2 + 1) * (2 * κ) = (ρ / 2 / 2) ^ 2 := by
    rw [hκ_def]
    field_simp
    ring
  set δ : ℝ := min ((ρ' / 2) ^ 2 / 2) κ with hδ_def
  have hδ0 : 0 < δ := lt_min (by positivity) hκ0
  have hδ1 : δ ≤ (ρ' / 2) ^ 2 / 2 := min_le_left _ _
  have hδ2 : δ ≤ κ := min_le_right _ _
  -- the floor-free `P*` capture
  obtain ⟨t₀, ht₁, ht₂, z, zs, hzt, hzst, hconv, hP⟩ :=
    limitRowWindowBasePStarCapture_floorFree Y Z hlim φ R C hZ a ha σ hσ s hs xs hxt ha' μ hvar
      hμ a₀ ha₀ M hlt hS r hr0 δ hδ0
  have hsM : Tendsto (fun k => s (k + M)) atTop (𝓝 a) := hs.comp (tendsto_add_atTop_nat M)
  have hsev : ∀ᶠ k in atTop, |s (k + M) - a| < κ := by
    filter_upwards [(Metric.tendsto_nhds.mp hsM) κ hκ0] with k hk
    rwa [Real.dist_eq] at hk
  have hq4 : (ρ' / 2) ^ 2 = ρ' ^ 2 / 4 := by ring
  refine ⟨ρ', ρ / 4, t₀, hρ'0, by linarith, hnρ', by linarith, by linarith, ht₂,
    by nlinarith, z, zs, hzt, hconv, ?_, ?_⟩
  · filter_upwards [hP, hsev] with k ⟨hb, hq⟩ hk
    have hd := hPD Y (Z (φ (σ (k + M)))) (xs (k + M)) (lrwbSlabPoint (zs k)) ρ r hρ hrc
      (hxp (k + M)) hb hq
    have hd' : riemannianEDistOf ((Z ((φ ∘ σ) (k + M))).S.base.metric
        ((Z ((φ ∘ σ) (k + M))).T + ((zs k).time : ℝ))) (zs k).point.val
        (xs (k + M)).point.val < ENNReal.ofReal (ρ / 2 / 2) :=
      hd.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    have habs : |((xs (k + M)).time : ℝ) - (zs k).time| ≤ 2 * κ := by
      rw [hxt (k + M), hzst k]
      rw [abs_lt] at hk
      rw [abs_le]
      constructor <;> linarith
    have htime : 2 * (n ^ 2 + 1) * |((xs (k + M)).time : ℝ) - (zs k).time| ≤
        (ρ / 2 / 2) ^ 2 := by
      rw [← hκeq]
      gcongr
    have hcl := (selbrRowRadius_le_of_close Z ((φ ∘ σ) (k + M)) (zs k).point.val
      (xs (k + M)).point.val (zs k).time.2.1.1 (xs (k + M)).time.2 (half_pos hρ) hd'
      htime).2
    have hfl : ENNReal.ofReal ρ ≤ selbrRowRadius Z ((φ ∘ σ) (k + M)) (xs (k + M)).point.val
        ((xs (k + M)).time : ℝ) := hxp (k + M)
    by_contra hcon
    rw [not_lt] at hcon
    have h3 : ENNReal.ofReal ρ ≤ ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 2) :=
      hfl.trans (hcl.trans (by gcongr))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
    linarith
  · filter_upwards [hP] with k ⟨hb, hq⟩
    have hd := hPD Y (Z (φ (σ (k + M)))) (xs (k + M)) (lrwbSlabPoint (zs k)) ρ r hρ hrc
      (hxp (k + M)) hb hq
    have hd' : riemannianEDistOf ((Z (φ (σ (k + M)))).S.base.metric
        ((Z (φ (σ (k + M)))).T + ((zs k).time : ℝ)))
        (show (Z (φ (σ (k + M)))).M from (zs k).point.val)
        (show (Z (φ (σ (k + M)))).M from (xs (k + M)).point.val) < ENNReal.ofReal (Λ * r) := hd
    have hT : (Z (φ (σ (k + M)))).T + ((zs k).time : ℝ) = (Z (φ (σ (k + M)))).T + t₀ := by
      rw [hzst k]
    rw [hT] at hd'
    exact hd'.trans_le (ENNReal.ofReal_le_ofReal (by linarith))

end RicciFlow.Bamler.Structure
