/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenSliceBound
import RicciFlow.Bamler.Structure.RowSliceGenTimeReg

/-! # The small-`q` row tail in dimension `n` (import-clean)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5856), case `k = n - Δ = n - 2`, and `Prop_construction_almost_radial`
(lines 4010–4130).

* `rowSliceGradientDefectAveragedGn` proves `RowSliceGradientDefectAveragedLevelTwoStatementGen'`
  (clause `Eq` at `α = 0`).
* `rowSliceDriftDefectAveragedGn` proves `RowSliceDriftDefectAveragedLevelTwoStatementGen'`
  from the pointwise drift bound and the pairing moment (`√n √H ≤ n H / (4b) + b`, clause `Hq`,
  the Gram bound `k δᵢ`, clause `Eq`).
* `rowSliceRadialTestAveragedGn` proves `RowSliceRadialTestAveragedLevelTwoStatementGen'` for
  `0 < n`: the slice bound squeezes the tested integral between `-1 - |m - 4| / a` and
  `a⁻¹ D + a⁻² G`.
* `rowSliceSmallRadialTailGen'` proves `RowSliceSmallRadialTailLevelTwoStatementGen'`: in
  codimension two the radial dimension `2(n - k)` is `4`; the averaged identity at `a = 2s`
  and the first moment method give a slice `t'` with tested integral `≤ 1`, slicewise Markov
  gives `ν_{t'}{q ≤ 2s} ≤ 9s`, and the time regularity gives `ν_{tᵢ}{q ≤ s} ≤ η`.

No `n = 4` proof module is imported: the glue of `RowSliceGenRadial` and `RowSliceGenDefects`
is restated here over the import-clean leaves.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Operator RicciFlow.Analysis
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The radial generator in radial dimension four -/

/-- The pointwise bounds of the radial generator of radial dimension four: `≥ -1` everywhere,
and `≥ 4 / (9 a) - 1` on `x ≤ a`, for `a > 0` and `τ ≥ 1`. -/
theorem radialTestGeneratorGen_four_bounds {a τ x : ℝ} (ha : 0 < a) (hτ : 1 ≤ τ) :
    -1 + (if x ≤ a then 4 / (9 * a) else 0) ≤ radialTestGeneratorGen 4 a τ x := by
  set u := Real.sqrt (x ^ 2 + a ^ 2) with hu
  have hu2 : u ^ 2 = x ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hua : a ≤ u := by nlinarith [sq_nonneg x]
  have hupos : 0 < u := ha.trans_le hua
  have hux : x < u := by nlinarith [sq_nonneg (u - x), sq_nonneg (u + x)]
  have hunx : -x < u := by nlinarith [sq_nonneg (u - x), sq_nonneg (u + x)]
  set σ := radialTestShiftGen a x with hσdef
  have hσ : σ = (x + u) / 2 := rfl
  have hσpos : 0 < σ := by rw [hσ]; linarith
  have hσx : x ≤ σ := by rw [hσ]; linarith
  have hprod : σ * (u - x) = a ^ 2 / 2 := by rw [hσ]; linear_combination hu2 / 2
  set D := a + σ with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have hnum : 4 * D * u - 4 * x * σ = 4 * a * u + 2 * a ^ 2 := by
    rw [hD]; linear_combination 4 * hprod
  have hform : radialTestGeneratorGen 4 a τ x =
      (4 * D * u - 4 * x * σ) / (u * D ^ 2) - x / (τ * D) := by
    have hτ0 : τ ≠ 0 := by positivity
    simp only [radialTestGeneratorGen, ← hu, ← hσdef, ← hD]
    field_simp
    ring
  rw [hform, hnum]
  have hfirst : 4 * a / D ^ 2 ≤ (4 * a * u + 2 * a ^ 2) / (u * D ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg a, sq_nonneg D, mul_pos hupos (pow_pos hDpos 2)]
  have hsecond : x / (τ * D) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hpos : 0 ≤ 4 * a / D ^ 2 := by positivity
  split_ifs with hxa
  · have hD3 : D ≤ 3 * a := by
      rcases le_total x 0 with hx0 | hx0
      · have h1 : a ≤ u - x := by linarith
        have h2 : σ ≤ a / 2 := by
          by_contra h
          nlinarith [mul_le_mul_of_nonneg_left h1 hσpos.le, not_le.mp h]
        rw [hD]; linarith
      · have h1 : u ≤ 2 * a := by nlinarith
        rw [hD, hσ]; linarith
    have h3 : 4 / (9 * a) ≤ 4 * a / D ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hD3 hD3 hDpos.le (by linarith)]
    linarith
  · linarith

/-- The generator of radial dimension `m` is at least `-1 - |m - 4| / a`, for `a > 0`,
`τ ≥ 1`. -/
theorem radialTestGeneratorGen_ge_of_pos {m a τ x : ℝ} (ha : 0 < a) (hτ : 1 ≤ τ) :
    -1 - |m - 4| / a ≤ radialTestGeneratorGen m a τ x := by
  have he : radialTestGeneratorGen m a τ x =
      radialTestGeneratorGen 4 a τ x + (m - 4) / (a + radialTestShiftGen a x) := by
    unfold radialTestGeneratorGen
    ring
  rw [he]
  have hb := radialTestGeneratorGen_four_bounds (x := x) ha hτ
  have h0 : (0 : ℝ) ≤ if x ≤ a then 4 / (9 * a) else 0 := by
    split_ifs <;> positivity
  have hσ := radialTestShiftGen_pos ha x
  have hD : a ≤ a + radialTestShiftGen a x := by linarith
  have h1 : |(m - 4) / (a + radialTestShiftGen a x)| ≤ |m - 4| / a := by
    rw [abs_div, abs_of_pos (by linarith : 0 < a + radialTestShiftGen a x)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ha hD
  linarith [neg_abs_le ((m - 4) / (a + radialTestShiftGen a x))]

/-- The tested integral is at least `-1 - |m - 4| / a` on a probability measure. -/
theorem radialTestGen_integral_ge_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {q : α → ℝ} {m a τ : ℝ} (ha : 0 < a) (hτ : 1 ≤ τ)
    (hint : Integrable (fun x => radialTestGeneratorGen m a τ (q x)) μ) :
    -1 - |m - 4| / a ≤ ∫ x, radialTestGeneratorGen m a τ (q x) ∂μ := by
  have h := integral_mono (integrable_const (-1 - |m - 4| / a)) hint fun x =>
    radialTestGeneratorGen_ge_of_pos (x := q x) ha hτ
  simpa [integral_const, probReal_univ] using h

/-- **Slicewise Markov in radial dimension four.** If the tested integral is at most one,
then `μ{q ≤ a} ≤ 9a/2`. -/
theorem radialTestGen_four_markov {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {q : α → ℝ} {a τ : ℝ} (ha : 0 < a) (hτ : 1 ≤ τ)
    (hint : Integrable (fun x => radialTestGeneratorGen 4 a τ (q x)) μ)
    (hle : ∫ x, radialTestGeneratorGen 4 a τ (q x) ∂μ ≤ 1) :
    μ {x | q x ≤ a} ≤ ENNReal.ofReal (9 * a / 2) := by
  have hFint : Integrable (fun x => radialTestGeneratorGen 4 a τ (q x) + 1) μ :=
    hint.add (integrable_const 1)
  have hFnn : 0 ≤ᵐ[μ] fun x => radialTestGeneratorGen 4 a τ (q x) + 1 :=
    Eventually.of_forall fun x => by
      have h := radialTestGeneratorGen_four_bounds (x := q x) ha hτ
      have h0 : (0 : ℝ) ≤ if q x ≤ a then 4 / (9 * a) else 0 := by
        split_ifs <;> positivity
      simp only [Pi.zero_apply]
      linarith
  have hFle : ∫ x, (radialTestGeneratorGen 4 a τ (q x) + 1) ∂μ ≤ 2 := by
    rw [integral_add hint (integrable_const 1)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  set c : ℝ := 4 / (9 * a) with hc
  have hcpos : 0 < c := by positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hFnn hFint c
  have hsub : {x | q x ≤ a} ⊆ {x | c ≤ radialTestGeneratorGen 4 a τ (q x) + 1} := by
    intro x hx
    have h := radialTestGeneratorGen_four_bounds (x := q x) ha hτ
    have hx' : q x ≤ a := hx
    simp only [hx', ↓reduceIte] at h
    change c ≤ radialTestGeneratorGen 4 a τ (q x) + 1
    linarith
  have hreal : μ.real {x | c ≤ radialTestGeneratorGen 4 a τ (q x) + 1} ≤ 9 * a / 2 := by
    have h2 : c * μ.real {x | c ≤ radialTestGeneratorGen 4 a τ (q x) + 1} ≤ 2 :=
      hmarkov.trans hFle
    have h3 : μ.real {x | c ≤ radialTestGeneratorGen 4 a τ (q x) + 1} ≤ 2 / c := by
      rw [le_div_iff₀ hcpos]; linarith
    calc _ ≤ 2 / c := h3
      _ = 9 * a / 2 := by rw [hc]; field_simp; ring
  calc μ {x | q x ≤ a}
        ≤ μ {x | c ≤ radialTestGeneratorGen 4 a τ (q x) + 1} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {x | c ≤ radialTestGeneratorGen 4 a τ (q x) + 1}) :=
      (ofReal_measureReal (by finiteness)).symm
    _ ≤ ENNReal.ofReal (9 * a / 2) := ENNReal.ofReal_le_ofReal hreal

/-! ## Slices as sequences -/

/-- One slice of row `i`, extended by slices of age one to a sequence of slices. -/
def rowSliceSeqGn (X : ℕ → ClosedUnitRicciSource.{u} E) (i : ℕ) (t' : ℝ) : ℕ → ℝ :=
  fun j => if j = i then t' else (X j).time - 1

theorem rowSliceSeqGn_self (X : ℕ → ClosedUnitRicciSource.{u} E) (i : ℕ) (t' : ℝ) :
    rowSliceSeqGn X i t' i = t' := ite_eq_left rfl

theorem rowSliceSeqGn_age {X : ℕ → ClosedUnitRicciSource.{u} E} {i : ℕ} {t' : ℝ}
    (h : (X i).time - t' ∈ Icc (1 : ℝ) 2) :
    ∀ j, (X j).time - rowSliceSeqGn X i t' j ∈ Icc (1 : ℝ) 2 := by
  intro j
  unfold rowSliceSeqGn
  split_ifs with hj
  · subst hj; exact h
  · exact ⟨by linarith, by linarith⟩

/-! ## The averaged defects -/

/-- **`RowSliceGradientDefectAveragedLevelTwoStatementGen'`** for every `n` and `k`: clause
`Eq` at `α = 0`, `r = 1`. -/
theorem rowSliceGradientDefectAveragedGn {n k : ℕ} :
    RowSliceGradientDefectAveragedLevelTwoStatementGen'.{u} E n k := by
  intro hdim hn A X δ y hrows _htime hself
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  refine ⟨fun i => hrows.ageBand_integrableOnGn i _ (hrows.continuousOn_energyDefectGn i),
    tendsto_zero_of_forall_small_eventually_le (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => abs_nonneg _) fun e he0 he => ?_⟩
  filter_upwards [hrows.tolerance_tendsto.eventually
    (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1)] with i hi
  exact (hrows.ageBand_radial_clausesGn hself he0 he hi).2

/-- **`RowSliceDriftDefectAveragedLevelTwoStatementGen'`** for every `n` and `k`. Slicewise,
`D ≤ n ∫H / (4b) + b + 2 ∫Gram + ∫E + ∫P` by `√n √H ≤ n H / (4b) + b`; integrate over the age
band (length one), let `δᵢ → 0` (the Gram term is `≤ k δᵢ`), then `b → 0`. -/
theorem rowSliceDriftDefectAveragedGn {n k : ℕ} :
    RowSliceDriftDefectAveragedLevelTwoStatementGen'.{u} E n k := by
  intro hdim hn A X δ y hrows htime hself
  have hpt := rowSliceDriftPointwiseGen' (E := E) (n := n) (k := k)
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set m := radialDimGen n k with hm
  set ν := fun i t => conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint t with hν
  set B := fun i => Icc ((X i).time - 2) ((X i).time - 1) with hB
  have hDint : ∀ i, IntegrableOn (rowSliceDriftDefectGen m (X i) (y i)) (B i) := fun i =>
    hrows.ageBand_integrableOnGn i (fun t x => |rowBandDriftIntegrandGen (X i) (y i) m t x|)
      (hrows.continuousOn_driftIntegrandGn_abs i m)
  refine ⟨hDint, ?_⟩
  set aH := fun i => ∫ t in B i, ∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t with haH
  set aG := fun i => ∫ t in B i, ∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t with haG
  set aE := fun i => ∫ t in B i, ∫ x, rowBandEnergyDefectGen (X i) (y i) t x ∂ν i t with haE
  set aP := fun i => ∫ t in B i, ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t with haP
  have hthr : ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop,
      δ i ≤ almostRadialThreshold (Module.finrank ℝ E) A e := fun e he0 =>
    hrows.tolerance_tendsto.eventually
      (ge_mem_nhds (almostRadialThreshold_spec (Module.finrank ℝ E) A he0).1)
  have hH : Tendsto aH atTop (𝓝 0) :=
    tendsto_zero_of_forall_small_eventually_le (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => normSq0S_nonneg _ _ _ _) fun e he0 he =>
      (hthr e he0).mono fun i hi => (hrows.ageBand_radial_clausesGn hself he0 he hi).1
  have hE : Tendsto aE atTop (𝓝 0) :=
    tendsto_zero_of_forall_small_eventually_le (fun i => setIntegral_nonneg measurableSet_Icc
      fun t _ => integral_nonneg fun x => abs_nonneg _) fun e he0 he =>
      (hthr e he0).mono fun i hi => (hrows.ageBand_radial_clausesGn hself he0 he hi).2
  have hG : Tendsto aG atTop (𝓝 0) := by
    refine squeeze_zero (fun i => setIntegral_nonneg measurableSet_Icc fun t _ =>
      integral_nonneg fun x => Finset.sum_nonneg fun j _ => abs_nonneg _)
      (fun i => hrows.ageBand_gramDefect_leGn i) ?_
    simpa using hrows.tolerance_tendsto.const_mul (k : ℝ)
  have hP : Tendsto aP atTop (𝓝 0) :=
    rowSlicePairingMomentAveragedGen' (E := E) (n := n) (k := k) hdim A X δ y hrows htime hself
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hband : ∀ b : ℝ, 0 < b → ∀ i,
      ∫ t in B i, rowSliceDriftDefectGen m (X i) (y i) t ≤
        n * aH i / (4 * b) + b + 2 * aG i + aE i + aP i := by
    intro b hb i
    have hHc := hrows.continuousOn_hessDefectGn i
    have hGc := hrows.continuousOn_gramDefectGn i
    have hEc := hrows.continuousOn_energyDefectGn i
    have hPc := hrows.continuousOn_pairingDefectGn i
    have hslice : ∀ t ∈ B i, rowSliceDriftDefectGen m (X i) (y i) t ≤
        n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b +
          2 * (∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t) +
          (∫ x, rowBandEnergyDefectGen (X i) (y i) t x ∂ν i t) +
          ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t := by
      intro t ht
      have := hrows.ageBand_probGn i ht
      have iH := hrows.ageBand_slice_integrableGn i _ hHc ht
      have iG := hrows.ageBand_slice_integrableGn i _ hGc ht
      have iE := hrows.ageBand_slice_integrableGn i _ hEc ht
      have iP := hrows.ageBand_slice_integrableGn i _ hPc ht
      have iD := hrows.ageBand_slice_integrableGn i
        (fun t x => |rowBandDriftIntegrandGen (X i) (y i) m t x|)
        (hrows.continuousOn_driftIntegrandGn_abs i m) ht
      have i1 : Integrable (fun x => n * rowBandHessDefectGen (X i) (y i) t x / (4 * b))
          (ν i t) := (iH.const_mul _).div_const _
      have i2 : Integrable (fun x => n * rowBandHessDefectGen (X i) (y i) t x / (4 * b) + b)
          (ν i t) := i1.add (integrable_const b)
      have i3 : Integrable (fun x => n * rowBandHessDefectGen (X i) (y i) t x / (4 * b) + b +
          2 * rowBandGramDefectGen (X i) (y i) t x) (ν i t) := i2.add (iG.const_mul 2)
      have i4 : Integrable (fun x => n * rowBandHessDefectGen (X i) (y i) t x / (4 * b) + b +
          2 * rowBandGramDefectGen (X i) (y i) t x + rowBandEnergyDefectGen (X i) (y i) t x)
          (ν i t) := i3.add iE
      have i5 : Integrable (fun x => n * rowBandHessDefectGen (X i) (y i) t x / (4 * b) + b +
          2 * rowBandGramDefectGen (X i) (y i) t x + rowBandEnergyDefectGen (X i) (y i) t x +
          rowBandPairingDefectGen (X i) (y i) t x) (ν i t) := i4.add iP
      have hmono : rowSliceDriftDefectGen m (X i) (y i) t ≤ ∫ x,
          (n * rowBandHessDefectGen (X i) (y i) t x / (4 * b) + b +
            2 * rowBandGramDefectGen (X i) (y i) t x +
            rowBandEnergyDefectGen (X i) (y i) t x + rowBandPairingDefectGen (X i) (y i) t x)
            ∂ν i t := by
        refine integral_mono iD i5 fun x => (hpt hdim A X δ y hrows i t ht x).trans ?_
        have h2 := sqrt_mul_sqrt_le_mul_div_add hn0 (normSq0S_nonneg _ _ _ _) hb
          (H := rowBandHessDefectGen (X i) (y i) t x)
        linarith
      refine hmono.trans_eq ?_
      rw [integral_add i4 iP, integral_add i3 iE, integral_add i2 (iG.const_mul 2),
        integral_add i1 (integrable_const b), integral_div, integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul]
    have hiH := hrows.ageBand_integrableOnGn i _ hHc
    have hiG := hrows.ageBand_integrableOnGn i _ hGc
    have hiE := hrows.ageBand_integrableOnGn i _ hEc
    have hiP := hrows.ageBand_integrableOnGn i _ hPc
    have j0 : IntegrableOn (fun _ : ℝ => b) (B i) := continuous_const.integrableOn_Icc
    have j1 : IntegrableOn
        (fun t => n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b))
        (B i) := (hiH.const_mul _).div_const _
    have j2 : IntegrableOn
        (fun t => n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b)
        (B i) := j1.add j0
    have j3 : IntegrableOn
        (fun t => n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b +
        2 * (∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t)) (B i) :=
      j2.add (hiG.const_mul 2)
    have j4 : IntegrableOn
        (fun t => n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b +
        2 * (∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t) +
        (∫ x, rowBandEnergyDefectGen (X i) (y i) t x ∂ν i t)) (B i) := j3.add hiE
    have j5 : IntegrableOn
        (fun t => n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b +
        2 * (∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t) +
        (∫ x, rowBandEnergyDefectGen (X i) (y i) t x ∂ν i t) +
        ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t) (B i) := j4.add hiP
    calc ∫ t in B i, rowSliceDriftDefectGen m (X i) (y i) t
        ≤ ∫ t in B i, (n * (∫ x, rowBandHessDefectGen (X i) (y i) t x ∂ν i t) / (4 * b) + b +
          2 * (∫ x, rowBandGramDefectGen (X i) (y i) t x ∂ν i t) +
          (∫ x, rowBandEnergyDefectGen (X i) (y i) t x ∂ν i t) +
          ∫ x, rowBandPairingDefectGen (X i) (y i) t x ∂ν i t) :=
        setIntegral_mono_on (hDint i) j5 measurableSet_Icc hslice
      _ = n * aH i / (4 * b) + b + 2 * aG i + aE i + aP i := by
        rw [integral_add j4 hiP, integral_add j3 hiE, integral_add j2 (hiG.const_mul 2),
          integral_add j1 j0, integral_div,
          integral_const_mul, integral_const_mul, setIntegral_const,
          Real.volume_real_Icc_of_le (by linarith)]
        simp only [smul_eq_mul, haH, haG, haE, haP]
        ring
  refine tendsto_zero_of_forall_small_eventually_le (fun i => setIntegral_nonneg
    measurableSet_Icc fun t _ => integral_nonneg fun x => abs_nonneg _) fun e he0 _ => ?_
  have hS : Tendsto (fun i => n * aH i / (4 * (e / 2)) + 2 * aG i + aE i + aP i) atTop
      (𝓝 0) := by
    have := ((((hH.const_mul (n : ℝ)).div_const (4 * (e / 2))).add (hG.const_mul 2)).add
      hE).add hP
    simpa using this
  filter_upwards [hS.eventually (ge_mem_nhds (half_pos he0))] with i hi
  have := hband (e / 2) (half_pos he0) i
  linarith

/-! ## The averaged tested identity -/

/-- **`RowSliceRadialTestAveragedLevelTwoStatementGen'`** for `0 < n`. On a window
`W ⊆ [T - 2, T - 1]` the tested integral is squeezed between `-1 - |m - 4| / a` and
`a⁻¹ D + a⁻² G` (`m = 2(n - k)`), so it is integrable, and
`∫_W ≤ a⁻¹ ∫_band D + a⁻² ∫_band G`, which is eventually `< ε h`. -/
theorem rowSliceRadialTestAveragedGn {n k : ℕ} (hn : 0 < n) :
    RowSliceRadialTestAveragedLevelTwoStatementGen'.{u} E n k := by
  intro hdim A X δ y hrows htime hself a ha ε hε h hh0 hh1 u hu
  set m := radialDimGen n k
  obtain ⟨hDi, hD⟩ :=
    rowSliceDriftDefectAveragedGn (E := E) (n := n) (k := k) hdim hn A X δ y hrows htime hself
  obtain ⟨hGi, hG⟩ :=
    rowSliceGradientDefectAveragedGn (E := E) (n := n) (k := k) hdim hn A X δ y hrows htime
      hself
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
    have hb := rowSliceRadialTestSliceBoundGen' (E := E) (n := n) (k := k) hdim A X δ y hrows
      (rowSliceSeqGn X i t) (rowSliceSeqGn_age (hage t ht)) a ha i
    rw [rowSliceSeqGn_self] at hb
    exact hb
  have hDnn : ∀ t, 0 ≤ rowSliceDriftDefectGen m (X i) (y i) t := fun t =>
    integral_nonneg fun x => abs_nonneg _
  have hGnn : ∀ t, 0 ≤ rowSliceGradientDefectGen (X i) (y i) t := fun t =>
    integral_nonneg fun x => abs_nonneg _
  set c : ℝ := 1 + |m - 4| / a with hc
  have hlow : ∀ t ∈ W, -c ≤ rowSliceRadialTestGen m (X i) (y i) a t := fun t ht => by
    have := hrows.ageBand_probGn i (hWB ht)
    have h1 := radialTestGen_integral_ge_of_prob ha (hage t ht).1 (hslice t ht).1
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
  have hFint : IntegrableOn (fun t => rowSliceRadialTestGen m (X i) (y i) a t) W := by
    refine Integrable.mono' hdom
      ((rowSliceRadialTestMeasurableGen' (E := E) (n := n) (k := k) hdim A X δ y hrows a ha
        i).mono_measure (Measure.restrict_mono hWB le_rfl)) ?_
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => ?_)
    have h1 := hlow t ht
    have h2 := (hslice t ht).2
    have h3 : 0 ≤ a⁻¹ * rowSliceDriftDefectGen m (X i) (y i) t +
        a⁻¹ ^ 2 * rowSliceGradientDefectGen (X i) (y i) t := by
      have := hDnn t; have := hGnn t; positivity
    have hc0 : 0 ≤ c := by rw [hc]; positivity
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

/-! ## The small-`q` tail -/

/-- **`RowSliceSmallRadialTailLevelTwoStatementGen'`** (Bamler III, `RF-30-arxiv-2.tex`,
`Thm_limit_from_almost_cone`, lines 5742–5856, case `k = n - 2`). In codimension two the
radial dimension `2(n - k)` is `4`; the averaged identity at `a = 2s`, `ε = 1` and the first
moment method give a slice `t'` in the window with tested integral `≤ 1`; slicewise Markov
gives `ν_{t'}{q ≤ 2s} ≤ 9s`, and the time regularity gives `ν_{tᵢ}{q ≤ s} ≤ 9s + η / 2 ≤ η`. -/
theorem rowSliceSmallRadialTailGen' {n k : ℕ} :
    RowSliceSmallRadialTailLevelTwoStatementGen'.{u} E n k := by
  intro hdim hnk _hWA A X δ y hrows htime hself t hage η hη
  have hn : 0 < n := by omega
  have hs : 0 < η / 20 := by positivity
  refine ⟨η / 20, hs, ?_⟩
  obtain ⟨h, hh0, hh1, hR⟩ :=
    rowSliceSmallMassTimeRegularityGen'_of_pos (E := E) (k := k) hn hdim A X δ y hrows htime
      hself t hage (η / 20) hs (η / 2) (half_pos hη)
  let u : ℕ → ℝ := fun i => min (t i) ((X i).time - 1 - h)
  have hu : ∀ i, (X i).time - u i ∈ Icc (1 + h) 2 := fun i => by
    have h1 : u i ≤ (X i).time - 1 - h := min_le_right _ _
    have h2 : (X i).time - 2 ≤ u i := le_min (by linarith [(hage i).2]) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hA := rowSliceRadialTestAveragedGn (E := E) (k := k) hn hdim A X δ y hrows htime hself
    (2 * (η / 20)) (by positivity) 1 one_pos h hh0 hh1 u hu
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
  have := hrows.ageBand_probGn i (show t' ∈ Icc ((X i).time - 2) ((X i).time - 1) from
    ⟨by linarith [hage'.2], by linarith [hage'.1]⟩)
  have hmark := radialTestGen_four_markov (by positivity) hage'.1 (hint t' ht') (hle.trans hav)
  calc _ ≤ _ := hRi t' hage' hdist
    _ ≤ ENNReal.ofReal (9 * (2 * (η / 20)) / 2) + ENNReal.ofReal (η / 2) := by gcongr
    _ = ENNReal.ofReal (9 * (2 * (η / 20)) / 2 + η / 2) :=
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)

end RicciFlow.Bamler.Structure
