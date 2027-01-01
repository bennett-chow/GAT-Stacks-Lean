/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenStatements
import RicciFlow.Bamler.Structure.RowSliceSmallRadialTailAveragedProof

/-! # Dimension-`n` siblings of the radial row-slice statements (drafts)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_construction_almost_radial`
(lines 4010–4130) and `Thm_limit_from_almost_cone` (lines 5742–5856).

The statements of `RowSliceRadialTestLevelTwoProof`, `RowSliceRadiusTailChildrenProof`,
`RowSliceRadiusTailLevelTwoProof` and `RowSliceSmallRadialTailAveragedProof` fix `n = 4` and
`k = 2`. Here each is restated in dimension `n` with `k` splitting coordinates. The constants:

* the dimension `4` of the radial factor becomes `2(n - k)` (`radialDimGen`), the constant of
  `Δ_f q ≈ 2(n - k) - q/τ` (proof of `Prop_construction_almost_radial`); the `4` of
  `|∇q|² ≈ 4q` (`eq_almost_radial_3`) is dimension free and stays;
* the window `τ' = ℓ² / 32` of `eq_intint_bigger_la2` becomes `ℓ² / (8n)`;
* the small-`q` tail, which carries the working assumption at `Δ = 2`, gets `k + 2 = n`
  (`k = n - Δ`); the other statements are stated for every `k`, as in the source.

Each `…Gen'` statement is a **draft (Lane A); Lane C reviews and freezes**. The bridges
`…Gen'_four` show that the instance `n = 4`, `k = 2` is the frozen four-dimensional statement.
Glue proved here in dimension `n`: the averaged tested identity over its four children
(`rowSliceRadialTestAveragedGen'_of_children`) and the small-`q` tail over the averaged
identity and time regularity (`rowSliceSmallRadialTailGen'_of_averaged`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Bridges of the slice quantities at `n = 4` -/

theorem radialTestGeneratorGen_four : radialTestGeneratorGen 4 = radialTestGenerator := rfl

theorem rowSliceDriftDefectGen_four (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) :
    rowSliceDriftDefectGen 4 X y = rowSliceDriftDefect X y := rfl

theorem rowSliceGradientDefectGen_two (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) :
    rowSliceGradientDefectGen X y = rowSliceGradientDefect X y := rfl

theorem rowSliceRadialTestGen_four (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) :
    rowSliceRadialTestGen 4 X y = rowSliceRadialTest X y := rfl

theorem radialTestShift_pos {a x : ℝ} (ha : 0 < a) : 0 < radialTestShift a x := by
  unfold radialTestShift
  have h1 : |x| < Real.sqrt (x ^ 2 + a ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [pow_pos ha 2])
  linarith [neg_abs_le x]

theorem radialTestGeneratorGen_eq (m a τ x : ℝ) :
    radialTestGeneratorGen m a τ x =
      radialTestGenerator a τ x + (m - 4) / (a + radialTestShift a x) := by
  unfold radialTestGeneratorGen radialTestGenerator radialTestShiftGen radialTestShift
  ring

/-- The generator is bounded below by `-1 - |m - 4| / a`, for `a > 0`, `τ ≥ 1`. -/
theorem radialTestGeneratorGen_ge {m a τ x : ℝ} (ha : 0 < a) (hτ : 1 ≤ τ) :
    -1 - |m - 4| / a ≤ radialTestGeneratorGen m a τ x := by
  rw [radialTestGeneratorGen_eq]
  have hb := radialTestGenerator_bounds (x := x) ha hτ
  have h0 : (0 : ℝ) ≤ if x ≤ a then 4 / (9 * a) else 0 := by
    split_ifs <;> positivity
  have hσ := radialTestShift_pos (x := x) ha
  have hD : a ≤ a + radialTestShift a x := by linarith
  have h1 : |(m - 4) / (a + radialTestShift a x)| ≤ |m - 4| / a := by
    rw [abs_div, abs_of_pos (by linarith : 0 < a + radialTestShift a x)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ha hD
  linarith [neg_abs_le ((m - 4) / (a + radialTestShift a x))]

/-- The tested integral is at least `-1 - |m - 4| / a` on a probability measure. -/
theorem radialTestGen_integral_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {q : α → ℝ} {m a τ : ℝ} (ha : 0 < a) (hτ : 1 ≤ τ)
    (hint : Integrable (fun x => radialTestGeneratorGen m a τ (q x)) μ) :
    -1 - |m - 4| / a ≤ ∫ x, radialTestGeneratorGen m a τ (q x) ∂μ := by
  have h := integral_mono (integrable_const (-1 - |m - 4| / a)) hint fun x =>
    radialTestGeneratorGen_ge (x := q x) ha hτ
  simpa [integral_const, probReal_univ] using h

/-! ## The dimension-`n` statements -/

/-! ## Bridges at `n = 4`, `k = 2` -/

theorem rowSliceRadialTestSliceBoundStatementGen'_four :
    RowSliceRadialTestSliceBoundStatementGen'.{u} E 4 2 ↔
      RowSliceRadialTestSliceBoundStatement.{u} E := by
  constructor
  · intro h hdim A X δ y hrows t hage a ha i
    have := h hdim A X δ y hrows t hage a ha i
    rw [radialDimGen_four] at this
    exact this
  · intro h hdim A X δ y hrows t hage a ha i
    rw [radialDimGen_four]
    exact h hdim A X δ y hrows t hage a ha i

theorem rowSliceRadialTestAveragedLevelTwoStatementGen'_four :
    RowSliceRadialTestAveragedLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceRadialTestLevelTwoStatement'.{u} E := by
  constructor
  · intro h hdim A X δ y hrows htime hself a ha ε hε w hw0 hw1 v hv
    have := h hdim A X δ y hrows htime hself a ha ε hε w hw0 hw1 v hv
    rw [radialDimGen_four] at this
    exact this
  · intro h hdim A X δ y hrows htime hself a ha ε hε w hw0 hw1 v hv
    rw [radialDimGen_four]
    exact h hdim A X δ y hrows htime hself a ha ε hε w hw0 hw1 v hv

theorem rowSliceRadialTestMeasurableLevelTwoStatementGen'_four :
    RowSliceRadialTestMeasurableLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceRadialTestMeasurableLevelTwoStatement.{u} E := by
  constructor
  · intro h hdim A X δ y hrows a ha i
    have := h hdim A X δ y hrows a ha i
    rw [radialDimGen_four] at this
    exact this
  · intro h hdim A X δ y hrows a ha i
    rw [radialDimGen_four]
    exact h hdim A X δ y hrows a ha i

theorem rowSliceDriftDefectAveragedLevelTwoStatementGen'_four :
    RowSliceDriftDefectAveragedLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceDriftDefectAveragedLevelTwoStatement.{u} E := by
  constructor
  · intro h hdim A X δ y hrows htime hself
    have := h hdim (by norm_num) A X δ y hrows htime hself
    rw [radialDimGen_four] at this
    exact this
  · intro h hdim _ A X δ y hrows htime hself
    rw [radialDimGen_four]
    exact h hdim A X δ y hrows htime hself

theorem rowSliceGradientDefectAveragedLevelTwoStatementGen'_four :
    RowSliceGradientDefectAveragedLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceGradientDefectAveragedLevelTwoStatement.{u} E :=
  ⟨fun h hdim => h hdim (by norm_num), fun h hdim _ => h hdim⟩

theorem rowSliceSmallMassTimeRegularityLevelTwoStatementGen'_four :
    RowSliceSmallMassTimeRegularityLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceSmallMassTimeRegularityLevelTwoStatement.{u} E :=
  Iff.rfl

theorem rowSliceSmallRadialTailLevelTwoStatementGen'_four :
    RowSliceSmallRadialTailLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceSmallRadialTailLevelTwoStatement.{u} E :=
  ⟨fun h hdim => h hdim rfl, fun h hdim _ => h hdim⟩

theorem rowSliceClaimGoodSetLevelTwoStatementGen'_four :
    RowSliceClaimGoodSetLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceClaimGoodSetLevelTwoStatement.{u} E :=
  Iff.rfl

theorem rowSliceClaimRadialMassLevelTwoStatementGen'_four :
    RowSliceClaimRadialMassLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceClaimRadialMassLevelTwoStatement.{u} E := by
  have h32 : (8 * ((4 : ℕ) : ℝ)) = 32 := by norm_num
  constructor
  · intro h hdim A X δ y hrows htime hself t hage η hη s hs
    have := h hdim A X δ y hrows htime hself t hage η hη s hs
    rw [h32] at this
    exact this
  · intro h hdim A X δ y hrows htime hself t hage η hη s hs
    rw [h32]
    exact h hdim A X δ y hrows htime hself t hage η hη s hs

/-! ## Glue in dimension `n` -/

/-- **The averaged tested identity in dimension `n` over its four children.** On a window
`W ⊆ [T - 2, T - 1]` the tested integral is squeezed between `-1 - |m - 4| / a` and
`a⁻¹ D + a⁻² G` (`m = 2(n - k)`), so it is integrable, and
`∫_W ≤ a⁻¹ ∫_band D + a⁻² ∫_band G`, which is eventually `< ε h`. -/
theorem rowSliceRadialTestAveragedGen'_of_children {n k : ℕ}
    (hbound : RowSliceRadialTestSliceBoundStatementGen'.{u} E n k)
    (hmeas : RowSliceRadialTestMeasurableLevelTwoStatementGen'.{u} E n k)
    (hdrift : RowSliceDriftDefectAveragedLevelTwoStatementGen'.{u} E n k)
    (hgrad : RowSliceGradientDefectAveragedLevelTwoStatementGen'.{u} E n k) (hn : 0 < n) :
    RowSliceRadialTestAveragedLevelTwoStatementGen'.{u} E n k := by
  intro hdim A X δ y hrows htime hself a ha ε hε h hh0 hh1 u hu
  set m := radialDimGen n k
  obtain ⟨hDi, hD⟩ := hdrift hdim hn A X δ y hrows htime hself
  obtain ⟨hGi, hG⟩ := hgrad hdim hn A X δ y hrows htime hself
  have hsum : Tendsto (fun i =>
      a⁻¹ * (∫ t in Icc ((X i).time - 2) ((X i).time - 1),
        rowSliceDriftDefectGen m (X i) (y i) t) +
        a⁻¹ ^ 2 * ∫ t in Icc ((X i).time - 2) ((X i).time - 1),
          rowSliceGradientDefectGen (X i) (y i) t) atTop (𝓝 0) := by
    have h := (hD.const_mul a⁻¹).add (hG.const_mul (a⁻¹ ^ 2))
    rwa [mul_zero, mul_zero, add_zero] at h
  filter_upwards [hsum.eventually (gt_mem_nhds (mul_pos hε hh0))] with i hi
  set W := Icc (u i) (u i + h) with hWdef
  set B := Icc ((X i).time - 2) ((X i).time - 1) with hBdef
  have hWB : W ⊆ B := Icc_subset_Icc (by linarith [(hu i).2]) (by linarith [(hu i).1])
  have hage : ∀ t ∈ W, (X i).time - t ∈ Icc (1 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.2, (hu i).1], by linarith [ht.1, (hu i).2]⟩
  have hslice : ∀ t ∈ W,
      Integrable (fun x => radialTestGeneratorGen m a ((X i).time - t)
          (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) t x))
        (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint t) ∧
      rowSliceRadialTestGen m (X i) (y i) a t ≤
        a⁻¹ * rowSliceDriftDefectGen m (X i) (y i) t +
          a⁻¹ ^ 2 * rowSliceGradientDefectGen (X i) (y i) t := fun t ht => by
    have hb := hbound hdim A X δ y hrows (rowSliceSeq X i t) (rowSliceSeq_age (hage t ht)) a ha i
    rw [rowSliceSeq_self] at hb
    exact hb
  have hDnn : ∀ t, 0 ≤ rowSliceDriftDefectGen m (X i) (y i) t := fun t =>
    integral_nonneg fun x => abs_nonneg _
  have hGnn : ∀ t, 0 ≤ rowSliceGradientDefectGen (X i) (y i) t := fun t =>
    integral_nonneg fun x => abs_nonneg _
  set c : ℝ := 1 + |m - 4| / a with hc
  have hlow : ∀ t ∈ W, -c ≤ rowSliceRadialTestGen m (X i) (y i) a t := fun t ht => by
    have := rowSlice_isProbabilityMeasure hrows (hage t ht)
    have h1 := radialTestGen_integral_ge ha (hage t ht).1 (hslice t ht).1
    rw [hc]
    unfold rowSliceRadialTestGen
    linarith
  have hDW : IntegrableOn (rowSliceDriftDefectGen m (X i) (y i)) W := (hDi i).mono_set hWB
  have hGW : IntegrableOn (rowSliceGradientDefectGen (X i) (y i)) W := (hGi i).mono_set hWB
  have hup : IntegrableOn (fun t => a⁻¹ * rowSliceDriftDefectGen m (X i) (y i) t +
      a⁻¹ ^ 2 * rowSliceGradientDefectGen (X i) (y i) t) W :=
    (hDW.const_mul a⁻¹).add (hGW.const_mul (a⁻¹ ^ 2))
  have hdom : IntegrableOn (fun t => c + (a⁻¹ * rowSliceDriftDefectGen m (X i) (y i) t +
      a⁻¹ ^ 2 * rowSliceGradientDefectGen (X i) (y i) t)) W :=
    (continuous_const.integrableOn_Icc).add hup
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hFint : IntegrableOn (fun t => rowSliceRadialTestGen m (X i) (y i) a t) W := by
    refine Integrable.mono' hdom
      ((hmeas hdim A X δ y hrows a ha i).mono_measure (Measure.restrict_mono hWB le_rfl)) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => ?_)
    have h1 := hlow t ht
    have h2 := (hslice t ht).2
    have h3 : 0 ≤ a⁻¹ * rowSliceDriftDefectGen m (X i) (y i) t +
        a⁻¹ ^ 2 * rowSliceGradientDefectGen (X i) (y i) t := by
      have := hDnn t; have := hGnn t; positivity
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine ⟨fun t ht => (hslice t ht).1, hFint, ?_⟩
  have hDle : ∫ t in W, rowSliceDriftDefectGen m (X i) (y i) t ≤
      ∫ t in B, rowSliceDriftDefectGen m (X i) (y i) t :=
    setIntegral_mono_set (hDi i) (Eventually.of_forall hDnn) hWB.eventuallyLE
  have hGle : ∫ t in W, rowSliceGradientDefectGen (X i) (y i) t ≤
      ∫ t in B, rowSliceGradientDefectGen (X i) (y i) t :=
    setIntegral_mono_set (hGi i) (Eventually.of_forall hGnn) hWB.eventuallyLE
  calc ∫ t in W, rowSliceRadialTestGen m (X i) (y i) a t
      ≤ ∫ t in W, (a⁻¹ * rowSliceDriftDefectGen m (X i) (y i) t +
          a⁻¹ ^ 2 * rowSliceGradientDefectGen (X i) (y i) t) :=
        setIntegral_mono_on hFint hup measurableSet_Icc fun t ht => (hslice t ht).2
    _ = a⁻¹ * (∫ t in W, rowSliceDriftDefectGen m (X i) (y i) t) +
          a⁻¹ ^ 2 * ∫ t in W, rowSliceGradientDefectGen (X i) (y i) t := by
        rw [integral_add (hDW.const_mul a⁻¹) (hGW.const_mul (a⁻¹ ^ 2)), integral_const_mul,
          integral_const_mul]
    _ ≤ a⁻¹ * (∫ t in B, rowSliceDriftDefectGen m (X i) (y i) t) +
          a⁻¹ ^ 2 * ∫ t in B, rowSliceGradientDefectGen (X i) (y i) t := by
        have : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
        gcongr
    _ ≤ ε * h := hi.le

/-- **The small-`q` tail in dimension `n`, `k = n - 2`, over the averaged identity and time
regularity.** As in `rowSliceSmallRadialTailLevelTwo_of_averaged`: in codimension two the
radial dimension `2(n - k)` is `4`, so the generator is `radialTestGenerator` and the
slicewise Markov bound `ν{q ≤ a} ≤ 9a/2` applies. -/
theorem rowSliceSmallRadialTailGen'_of_averaged {n k : ℕ}
    (havg : RowSliceRadialTestAveragedLevelTwoStatementGen'.{u} E n k)
    (hreg : RowSliceSmallMassTimeRegularityLevelTwoStatementGen'.{u} E n k) :
    RowSliceSmallRadialTailLevelTwoStatementGen'.{u} E n k := by
  intro hdim hnk _hWA A X δ y hrows htime hself t hage η hη
  have hs : 0 < η / 20 := by positivity
  refine ⟨η / 20, hs, ?_⟩
  obtain ⟨h, hh0, hh1, hR⟩ :=
    hreg hdim A X δ y hrows htime hself t hage (η / 20) hs (η / 2) (half_pos hη)
  let u : ℕ → ℝ := fun i => min (t i) ((X i).time - 1 - h)
  have hu : ∀ i, (X i).time - u i ∈ Icc (1 + h) 2 := fun i => by
    have h1 : u i ≤ (X i).time - 1 - h := min_le_right _ _
    have h2 : (X i).time - 2 ≤ u i := le_min (by linarith [(hage i).2]) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hA := havg hdim A X δ y hrows htime hself (2 * (η / 20)) (by positivity) 1 one_pos
    h hh0 hh1 u hu
  rw [radialDimGen_of_add hnk] at hA
  filter_upwards [hA, hR] with i hAi hRi
  obtain ⟨hint, hFint, hFle⟩ := hAi
  have hvol : volume (Icc (u i) (u i + h)) = ENNReal.ofReal h := by
    rw [Real.volume_Icc, add_sub_cancel_left]
  obtain ⟨t', ht', hle⟩ := exists_le_setAverage
    (by rw [hvol]; exact (ENNReal.ofReal_pos.mpr hh0).ne')
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) hFint
  have hav : ⨍ t in Icc (u i) (u i + h), rowSliceRadialTestGen 4 (X i) (y i) (2 * (η / 20)) t
      ≤ 1 := by
    rw [setAverage_eq, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left,
      smul_eq_mul]
    calc h⁻¹ * ∫ t in Icc (u i) (u i + h), rowSliceRadialTestGen 4 (X i) (y i) (2 * (η / 20)) t
        ≤ h⁻¹ * (1 * h) := by gcongr
      _ = 1 := by field_simp
  have hage' : (X i).time - t' ∈ Icc (1 : ℝ) 2 :=
    ⟨by linarith [ht'.2, (hu i).1], by linarith [ht'.1, (hu i).2]⟩
  have hdist : |t' - t i| ≤ h := by
    have hu1 : u i ≤ t i := min_le_left _ _
    have hu2 : t i ≤ u i + h := by
      rcases le_total (t i) ((X i).time - 1 - h) with hc | hc
      · have : u i = t i := min_eq_left hc
        linarith
      · have : u i = (X i).time - 1 - h := min_eq_right hc
        linarith [(hage i).1]
    rw [abs_le]
    constructor <;> linarith [ht'.1, ht'.2]
  have := rowSlice_isProbabilityMeasure hrows hage'
  have hmark := radialTest_markov (by positivity) hage'.1 (hint t' ht') (hle.trans hav)
  calc _ ≤ _ := hRi t' hage' hdist
    _ ≤ ENNReal.ofReal (9 * (2 * (η / 20)) / 2) + ENNReal.ofReal (η / 2) := by gcongr
    _ = ENNReal.ofReal (9 * (2 * (η / 20)) / 2 + η / 2) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)

/-- **The small-`q` tail in dimension `n`, `k = n - 2`, over the five averaged children.** -/
theorem rowSliceSmallRadialTailGen'_of_averagedChildren {n k : ℕ}
    (hbound : RowSliceRadialTestSliceBoundStatementGen'.{u} E n k)
    (hmeas : RowSliceRadialTestMeasurableLevelTwoStatementGen'.{u} E n k)
    (hdrift : RowSliceDriftDefectAveragedLevelTwoStatementGen'.{u} E n k)
    (hgrad : RowSliceGradientDefectAveragedLevelTwoStatementGen'.{u} E n k)
    (hreg : RowSliceSmallMassTimeRegularityLevelTwoStatementGen'.{u} E n k) :
    RowSliceSmallRadialTailLevelTwoStatementGen'.{u} E n k := fun hdim hnk =>
  rowSliceSmallRadialTailGen'_of_averaged
    (rowSliceRadialTestAveragedGen'_of_children hbound hmeas hdrift hgrad (by omega)) hreg
    hdim hnk

end RicciFlow.Bamler.Structure
