/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenStatements
import RicciFlow.Bamler.Structure.ConeLimitProperShells
import RicciFlow.Bamler.Structure.AlmostStaticIntegral
import RicciFlow.Geometry.Flow.RicciFlow.ScalarExpectation
import RicciFlow.Analysis.Heat.Evolving.ConjugateMeanReproduction
import RicciFlow.Bamler.Transport.CenterSeparation
import RicciFlow.Bamler.Transport.KernelNeighborhoodBridge
import RicciFlow.Bamler.Variance.CenterSeparation
import RicciFlow.Bamler.Entropy.ParabolicNeighborhoodNashLower

/-! # The good set of the Claim in dimension `n` (import-clean)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim in `Thm_limit_from_almost_cone`
(lines 5800–5838), lines 5815–5817, with `k` splitting coordinates.

`rowSliceClaimGoodSetGen'_of_pos` proves `RowSliceClaimGoodSetLevelTwoStatementGen'` for
`0 < n`, over four proved leaves, all ported from the `n = 4` file
`RowSliceClaimTailLeavesProof` with `Fin 2` replaced by `Fin k`:

* the transport tail (`Lem_nu_Pstar_bound`, lines 4668–4672) with the constant `Hₙ`;
* the Nash floor on `P*(pole; A')`, taken directly at every scale `r ∈ (0, 1]` by
  `pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood` with `ρ = r`;
* the Ricci-energy and scalar-mean tails of the re-pointed staticity (reproduction formula,
  `□R = 2|Ric|²`, Markov).

No dimension constant enters except `Hₙ`; the positivity `0 < n` is the `NeZero` hypothesis
of the `Hₙ`-centers and of the Nash lower bound. No `n = 4` proof module is imported.
-/

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open RicciFlow.Bamler.Variance RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The re-pointed scalar mean `∫ R(g_w) dν_{x,t;w}`. -/
def rowSliceScalarMeanGn (X : ClosedUnitRicciSource.{u} E) (t w : ℝ) (x : X.data.M) : ℝ :=
  ∫ z, metricScalarAt (X.data.S.base.metric w) z ∂conjugateKernelMeasure X.data.S.base.metric
    X.kernel t x w

section Rows
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

/-- Eventually the tolerance is below `c` and the scale-`r` band at the slice lies in the
pole's band at scale one. -/
theorem SplitStaticRows.eventually_claim_band_subsetGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {ε r : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, δ i < c ∧ Icc (splittingStart (t i) ε r) (splittingEnd (t i) ε r) ⊆
      Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) := by
  have hc' : 0 < (2 + ε⁻¹)⁻¹ := by have := hε.1; positivity
  filter_upwards [hrows.tolerance_tendsto.eventually (gt_mem_nhds hc'),
    hrows.tolerance_tendsto.eventually (gt_mem_nhds hc)] with i hi hic
  refine ⟨hic, fun s hs => ?_⟩
  have hδ := hrows.tolerance_pos i
  have hinv : 2 + ε⁻¹ < (δ i)⁻¹ := by
    have h := (inv_lt_inv₀ hc' hδ).mpr hi
    rwa [inv_inv] at h
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε.1
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2
  have hr2pos : 0 < r ^ 2 := by have := hr.1; positivity
  have hstart : (δ i)⁻¹ ≥ 2 + ε⁻¹ * r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hr2 hεinv.le]
  have ha := hage i
  have h4 := hrows.tolerance_le i
  simp only [splittingStart, splittingEnd, one_pow, mul_one] at hs ⊢
  constructor
  · linarith [hs.1, ha.1, ha.2]
  · nlinarith [hs.2, ha.1, ha.2, mul_pos hε.1 hr2pos]

/-- The re-pointed scalar means at a time of the pole's band: continuity, reproduction, and
the bounds `-δᵢ ≤ ·` and `|pole mean| ≤ δᵢ`. -/
theorem SplitStaticRows.slice_scalar_mean_factsGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) {w : ℝ}
    (hw : w ∈ Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1))
    (hwt : w < t i) :
    Continuous (rowSliceScalarMeanGn (X i) (t i) w) ∧
      (∫ x, rowSliceScalarMeanGn (X i) (t i) w x ∂conjugateKernelMeasure
        (X i).data.S.base.metric (X i).kernel (X i).time (X i).data.basepoint (t i)) =
        rowSliceScalarMeanGn (X i) (X i).time w (X i).data.basepoint ∧
      (∀ x, -δ i ≤ rowSliceScalarMeanGn (X i) (t i) w x) ∧
      -δ i ≤ rowSliceScalarMeanGn (X i) (X i).time w (X i).data.basepoint ∧
      rowSliceScalarMeanGn (X i) (X i).time w (X i).data.basepoint ≤ δ i := by
  have hks := hrows.kernel_start i
  have haw : (X i).kernelStart ≤ w := hks.trans hw.1
  have htT : t i ≤ (X i).time := by linarith [(hage i).1]
  have hR := (metricScalar_smooth ((X i).data.S.base.metric w)).continuous
  have hlow (z : (X i).data.M) : -δ i ≤ metricScalarAt ((X i).data.S.base.metric w) z := by
    have h := (hrows.static i).scalar_lower w hw z
    simpa using h
  have hmean (μ : Measure (X i).data.M) [IsProbabilityMeasure μ] :
      -δ i ≤ ∫ z, metricScalarAt ((X i).data.S.base.metric w) z ∂μ := by
    have h := integral_mono (integrable_const (μ := μ) (-δ i))
      (hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hlow
    simpa using h
  obtain ⟨hc, hrep⟩ := (X i).isKernel.continuous_and_integral_conjugate_mean haw hwt htT
    le_rfl _ hR (X i).data.basepoint
  refine ⟨hc, hrep, fun x => ?_, ?_, (hrows.static i).scalar_upper w hw⟩
  · have := (X i).isKernel.isProbabilityMeasure_conjugate haw hwt.le htT x
    exact hmean _
  · have := (X i).isKernel.isProbabilityMeasure_conjugate haw (hwt.le.trans htT) le_rfl
      (X i).data.basepoint
    exact hmean _

/-- The re-pointed scalar mean is nondecreasing on the scale-`r` band at the slice. -/
theorem SplitStaticRows.slice_scalar_mean_monoGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) {s v : ℝ}
    (hs : (X i).kernelStart ≤ s) (hsv : s ≤ v) (hvt : v ≤ t i) (x : (X i).data.M) :
    rowSliceScalarMeanGn (X i) (t i) s x ≤ rowSliceScalarMeanGn (X i) (t i) v x := by
  have htT : t i ≤ (X i).time := by linarith [(hage i).1]
  exact integral_conjugate_scalar_mono (X i).data.S (X i).data.isSolution
    (fun w hw => hrows.regular i ⟨hw.1.le, hw.2.le.trans htT⟩)
    ((X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular (hrows.regular i))
    (X i).isKernel hs hsv hvt htT
    (fun w hw => (X i).domain.regular_subset
      (hrows.regular i ⟨hs.trans hw.1, hw.2.trans (hvt.trans htT)⟩)) x

/-- **The proved frame of the re-pointed staticity.** Eventually the time domain of the
scale-`r` band at every slice point lies in the flow, and the scalar lower bound holds there,
both from the pole's staticity at scale one with `δᵢ → 0`. -/
theorem SplitStaticRows.eventually_claim_static_frameGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {ε r : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∀ᶠ i in atTop, Icc (splittingStart (t i) ε r) (t i) ⊆ (X i).domain.carrier ∧
      ∀ s ∈ Icc (splittingStart (t i) ε r) (splittingEnd (t i) ε r), ∀ x : (X i).data.M,
        -ε * r⁻¹ ^ 2 ≤ metricScalarAt ((X i).data.S.base.metric s) x := by
  filter_upwards [hrows.eventually_window hage (φ := id) tendsto_id hε.1 r,
    hrows.eventually_claim_band_subsetGn hage hε hr hε.1] with i hwin hb
  refine ⟨hwin.2, fun s hs x => ?_⟩
  have hδε : δ i ≤ ε := hb.1.le
  have hlow := (hrows.static i).scalar_lower s (hb.2 hs) x
  have hrinv : 1 ≤ r⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hr.1).mpr hr.2)
  simp only [inv_one, one_pow, mul_one] at hlow
  nlinarith [mul_le_mul_of_nonneg_left hrinv hε.1.le]

end Rows

/-! ## The four leaves -/

section Leaves
variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

/-- **The scalar-mean tail of the re-pointed staticity** (line 5817). Off a set of slice mass
`≤ 2δᵢ/ε`, every scale-`r` scalar mean is `≤ ε`. -/
theorem SplitStaticRows.claimScalarMeanTailGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | ¬ ∀ s ∈ Icc (splittingStart (t i) ε r) (splittingEnd (t i) ε r),
          r ^ 2 * (∫ z, metricScalarAt ((X i).data.S.base.metric s) z
            ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x s) ≤ ε} ≤
      ENNReal.ofReal η := by
  have hc : 0 < η * ε / 2 := by have := hε.1; positivity
  filter_upwards [hrows.eventually_claim_band_subsetGn hage hε hr hc] with i hi
  obtain ⟨hδc, hband⟩ := hi
  have hδ := hrows.tolerance_pos i
  have hord := splitting_time_order (T := t i) hε.1 hε.2 hr.1
  have hks := hrows.kernel_start i
  have htT : t i ≤ (X i).time := by linarith [(hage i).1]
  have hat : (X i).kernelStart ≤ t i := (hrows.kernelStart_lt_slice hage i).le
  have hv := hband ⟨hord.1.le, le_rfl⟩
  obtain ⟨hIc, hIrep, hIlow, -, hup⟩ := hrows.slice_scalar_mean_factsGn hage i hv hord.2
  have hP := (X i).isKernel.isProbabilityMeasure_conjugate hat htT le_rfl (X i).data.basepoint
  have hfi : Integrable (fun x => rowSliceScalarMeanGn (X i) (t i) (splittingEnd (t i) ε r) x +
      δ i) (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) :=
    (hIc.add continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf0 : 0 ≤ᵐ[conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i)]
      fun x => rowSliceScalarMeanGn (X i) (t i) (splittingEnd (t i) ε r) x + δ i :=
    Eventually.of_forall fun x => by
      have := hIlow x
      simp only [Pi.zero_apply]
      linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg hf0 hfi ε
  have hint : (∫ x, (rowSliceScalarMeanGn (X i) (t i) (splittingEnd (t i) ε r) x + δ i)
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) =
      rowSliceScalarMeanGn (X i) (X i).time (splittingEnd (t i) ε r) (X i).data.basepoint +
        δ i := by
    rw [integral_add (hIc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _), hIrep]
    simp
  have hreal : (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i)).real
      {x | ε ≤ rowSliceScalarMeanGn (X i) (t i) (splittingEnd (t i) ε r) x + δ i} ≤ η := by
    refine le_of_mul_le_mul_left ?_ hε.1
    linarith
  refine le_trans (measure_mono ?_) ((ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hreal))
  intro x hx
  simp only [mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨s, hs, hlt⟩ := hx
  change ε ≤ rowSliceScalarMeanGn (X i) (t i) (splittingEnd (t i) ε r) x + δ i
  have hmono := hrows.slice_scalar_mean_monoGn hage i (hks.trans (hband hs).1) hs.2
    hord.2.le x
  have hJ := pos_of_mul_pos_right (hε.1.trans hlt) (sq_nonneg r)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hr.1.le hr.2) hJ.le
  have h4 : ε < rowSliceScalarMeanGn (X i) (t i) s x := by
    unfold rowSliceScalarMeanGn
    linarith
  linarith

/-- **The Ricci-energy tail of the re-pointed staticity** (line 5817). The scale-`r` Ricci
energy at `x` is `r²/2` times the increase of the re-pointed scalar mean over the band; off a
set of slice mass `≤ δᵢ/ε` it is `≤ ε`. -/
theorem SplitStaticRows.claimRicciEnergyTailGn (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | ¬ staticRicciEnergy (X i).data.S.base.metric (X i).kernel (t i) ε r x ≤
          ENNReal.ofReal ε} ≤
      ENNReal.ofReal η := by
  have hc : 0 < η * ε := by have := hε.1; positivity
  filter_upwards [hrows.eventually_claim_band_subsetGn hage hε hr hc] with i hi
  obtain ⟨hδc, hband⟩ := hi
  have hord := splitting_time_order (T := t i) hε.1 hε.2 hr.1
  have hks := hrows.kernel_start i
  have htT : t i ≤ (X i).time := by linarith [(hage i).1]
  have hat : (X i).kernelStart ≤ t i := (hrows.kernelStart_lt_slice hage i).le
  have hu := hband ⟨le_rfl, hord.1.le⟩
  have hv := hband ⟨hord.1.le, le_rfl⟩
  have hau : (X i).kernelStart ≤ splittingStart (t i) ε r := hks.trans hu.1
  obtain ⟨hIcv, hIrepv, -, -, hupv⟩ := hrows.slice_scalar_mean_factsGn hage i hv hord.2
  obtain ⟨hIcu, hIrepu, -, hlowu, -⟩ :=
    hrows.slice_scalar_mean_factsGn hage i hu (hord.1.trans hord.2)
  have hflow : Ioo (X i).kernelStart (t i) ⊆ (X i).domain.regular :=
    fun w hw => hrows.regular i ⟨hw.1.le, hw.2.le.trans htT⟩
  have hcarrier : Icc (splittingStart (t i) ε r) (splittingEnd (t i) ε r) ⊆
      (X i).domain.carrier := fun w hw => (X i).domain.regular_subset
    (hrows.regular i ⟨hau.trans hw.1, hw.2.trans (hord.2.le.trans htT)⟩)
  have hlsm := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
    (hrows.regular i)
  have hE (x : (X i).data.M) :
      staticRicciEnergy (X i).data.S.base.metric (X i).kernel (t i) ε r x =
        ENNReal.ofReal (r ^ 2 *
          ((rowSliceScalarMeanGn (X i) (t i) (splittingEnd (t i) ε r) x -
            rowSliceScalarMeanGn (X i) (t i) (splittingStart (t i) ε r) x) / 2)) := by
    rw [staticRicciEnergy_eq_ofReal_integral (X i).data.S (X i).data.isSolution (X i).isKernel
      hlsm hflow hau htT hcarrier hε.1 hε.2 hr.1 x]
    have h2 := (integral_conjugate_ricciSq_integrable_and_eq (X i).data.S (X i).data.isSolution
      hflow hlsm (X i).isKernel hau hord.1.le hord.2.le htT hcarrier x).2
    congr 2
    unfold rowSliceScalarMeanGn
    linarith
  have hP := (X i).isKernel.isProbabilityMeasure_conjugate hat htT le_rfl (X i).data.basepoint
  have hint := hIcv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i))
  have hinu := hIcu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i))
  have hf0 : 0 ≤ᵐ[conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i)]
      fun x => rowSliceScalarMeanGn (X i) (t i) (splittingEnd (t i) ε r) x -
        rowSliceScalarMeanGn (X i) (t i) (splittingStart (t i) ε r) x :=
    Eventually.of_forall fun x => by
      have := hrows.slice_scalar_mean_monoGn hage i hau hord.1.le hord.2.le x
      simp only [Pi.zero_apply]
      linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg hf0 (hint.sub hinu) (2 * ε)
  rw [integral_sub hint hinu, hIrepv, hIrepu] at hmk
  have hreal : (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i)).real
      {x | 2 * ε ≤ rowSliceScalarMeanGn (X i) (t i) (splittingEnd (t i) ε r) x -
        rowSliceScalarMeanGn (X i) (t i) (splittingStart (t i) ε r) x} ≤ η := by
    refine le_of_mul_le_mul_left ?_ (by linarith [hε.1] : (0 : ℝ) < 2 * ε)
    linarith
  refine le_trans (measure_mono ?_) ((ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hreal))
  intro x hx
  simp only [mem_ofPred_eq] at hx
  rw [hE x, ENNReal.ofReal_le_ofReal_iff hε.1.le, not_le] at hx
  change 2 * ε ≤ rowSliceScalarMeanGn (X i) (t i) (splittingEnd (t i) ε r) x -
    rowSliceScalarMeanGn (X i) (t i) (splittingStart (t i) ε r) x
  have hJ := pos_of_mul_pos_right (hε.1.trans hx) (sq_nonneg r)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hr.1.le hr.2) hJ.le
  linarith

/-- **The transport tail** (line 5815, `Lem_nu_Pstar_bound`, lines 4668–4672). With
`R² ≥ 2Hₙ/η` and `A' = R + √(2Hₙ) + 2`, a slice point within `R` of an `Hₙ`-center of
`ν_{pole;tᵢ}` lies in `P*(pole; A')` once `kernelStart ≤ T - A'²`. -/
theorem SplitStaticRows.claimTransportTailGn {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 0 < n) (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {η : ℝ} (hη : 0 < η) :
    ∃ A' : ℝ, ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | hrows.slabSlicePoint hage i x ∉ transportBall (X i).data.S.base.metric
            (X i).kernel (X i).isKernel (hrows.slabPole i) A'} ≤
      ENNReal.ofReal η := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hH := Hn_pos n
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Real.sqrt (2 * Hn n / η) + 1 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hsq0 := Real.sqrt_nonneg (2 * Hn n)
  refine ⟨R + Real.sqrt (2 * Hn n) + 2, ?_⟩
  obtain ⟨A', hA'def⟩ : ∃ A' : ℝ, A' = R + Real.sqrt (2 * Hn n) + 2 := ⟨_, rfl⟩
  rw [← hA'def]
  have hA'2 : 2 ≤ A' := by linarith
  have hc : 0 < (A' ^ 2 + 4)⁻¹ := by positivity
  filter_upwards [hrows.tolerance_tendsto.eventually (gt_mem_nhds hc)] with i hi
  have hδ := hrows.tolerance_pos i
  have hinv : A' ^ 2 + 4 < (δ i)⁻¹ := by
    have h := (inv_lt_inv₀ hc hδ).mpr hi
    rwa [inv_inv] at h
  have hks := hrows.kernel_start i
  simp only [splittingStart, one_pow, mul_one] at hks
  have ha := hage i
  have hA'sq : 4 ≤ A' ^ 2 := by nlinarith
  have hpast : (X i).kernelStart ≤ (hrows.slabPole i).2.1 - A' ^ 2 := by
    change (X i).kernelStart ≤ (X i).time - A' ^ 2
    linarith
  have hat : (X i).kernelStart ≤ t i := (hrows.kernelStart_lt_slice hage i).le
  have htT : t i ≤ (X i).time := by linarith [ha.1]
  have hsr : (hrows.slabPole i).2.1 - A' ^ 2 ≤ t i := by
    change (X i).time - A' ^ 2 ≤ t i
    linarith [ha.2]
  have hflow : Ioo (X i).kernelStart (X i).time ⊆ (X i).domain.regular :=
    Ioo_subset_Icc_self.trans (hrows.regular i)
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
    (hrows.regular i)
  have hSR : ∀ r ∈ Ioo (X i).kernelStart (X i).time, ∀ (x : (X i).data.M)
      (w : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor ((X i).data.S.base.metric r) x w w ≤
        deriv (fun s => ((X i).data.S.base.metric s).inner x w w) r := by
    intro r hr x w
    have hh := (metricDerivAt (X i).data.S (X i).data.isSolution ⟨r, hflow hr⟩ x w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  obtain ⟨w, hw⟩ := (X i).isKernel.exists_isHnCenter hg hSR hat htT le_rfl
    (X i).data.basepoint
  have hsub : {x | hrows.slabSlicePoint hage i x ∉ transportBall (X i).data.S.base.metric
      (X i).kernel (X i).isKernel (hrows.slabPole i) A'} ⊆
      (riemannianBallOf ((X i).data.S.base.metric (t i)) w R)ᶜ := by
    intro x hx hxball
    apply hx
    have hcenter := distanceAt_le_center_dist_add (X i).isKernel (hrows.slabPole i)
      (hrows.slabSlicePoint hage i x) hat htT le_rfl hw
      (isHnCenter_self (X i).data.S.base.metric (X i).kernel x (t i))
    have hcontract := distanceAt_mono (X i).data.S.base.metric (X i).kernel (X i).isKernel hg
      hSR (hrows.slabPole i) (hrows.slabSlicePoint hage i x) hpast hsr htT le_rfl
    have hd : (riemannianEDistOf ((X i).data.S.base.metric (t i)) w x).toReal < R :=
      ENNReal.toReal_lt_of_lt_ofReal hxball
    have hroot : Real.sqrt (Hn (Module.finrank ℝ E) * ((hrows.slabPole i).2.1 - t i)) ≤
        Real.sqrt (2 * Hn n) := by
      change Real.sqrt (Hn (Module.finrank ℝ E) * ((X i).time - t i)) ≤ _
      rw [hdim]
      apply Real.sqrt_le_sqrt
      nlinarith [mul_le_mul_of_nonneg_left ha.2 hH.le]
    have hzero : Real.sqrt (Hn (Module.finrank ℝ E) *
        ((hrows.slabSlicePoint hage i x).2.1 - t i)) = 0 := by
      change Real.sqrt (Hn (Module.finrank ℝ E) * (t i - t i)) = 0
      simp
    refine ⟨hpast, by linarith, hsr, ?_, ?_⟩
    · change t i ≤ (X i).time + A' ^ 2
      linarith
    · linarith
  have hmass := hw.compl_ball_mass_le (X i).isKernel hat le_rfl hR
  have hP := (X i).isKernel.isProbabilityMeasure_conjugate hat htT le_rfl (X i).data.basepoint
  have hs2 : Real.sqrt (2 * Hn n / η) ^ 2 = 2 * Hn n / η := Real.sq_sqrt (by positivity)
  have hR2 : Real.sqrt (2 * Hn n / η) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  have h5 : η * Real.sqrt (2 * Hn n / η) ^ 2 = 2 * Hn n := by
    rw [hs2]
    field_simp
  have hbound : Hn (Module.finrank ℝ E) * ((X i).time - t i) / R ^ 2 ≤ η := by
    rw [hdim, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hR2 hη.le, mul_le_mul_of_nonneg_left ha.2 hH.le]
  exact (measure_mono hsub).trans ((ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hmass.trans hbound)))

/-- **The Nash floor on the transport ball, at every scale `r ∈ (0, 1]`** (line 5816). The
entropy budget `-A ≤ N_pole(1)` and the Nash lower bound on transport neighborhoods (with
`ρ = r ≤ η/2`, `η = 2`) give `N_{x,tᵢ}(r²) ≥ -Y` on `P*(pole; A')` once
`kernelStart ≤ T - A'² - 4`, with `Y` independent of `r`. -/
theorem SplitStaticRows.claimNashFloorGn {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 0 < n) (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (A' : ℝ) :
    ∃ Y : ℝ, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
    hrows.slabSlicePoint hage i x ∈ transportBall (X i).data.S.base.metric
        (X i).kernel (X i).isKernel (hrows.slabPole i) A' →
      ∀ r ∈ Ioc (0 : ℝ) 1,
      -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t i - r ^ 2) (t i) x := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  refine ⟨parabolicNeighborhoodNashLowerBudget (Module.finrank ℝ E) A 1 A'.toNNReal
    (A'.toNNReal ^ 2) (A'.toNNReal ^ 2) 2, ?_⟩
  have hc : 0 < (A' ^ 2 + 8)⁻¹ := by positivity
  filter_upwards [hrows.tolerance_tendsto.eventually (gt_mem_nhds hc)] with i hi x hx r hr
  have hδ := hrows.tolerance_pos i
  have hinv : A' ^ 2 + 8 < (δ i)⁻¹ := by
    have h := (inv_lt_inv₀ hc hδ).mpr hi
    rwa [inv_inv] at h
  have hks := hrows.kernel_start i
  simp only [splittingStart, one_pow, mul_one] at hks
  rcases le_or_gt A' 0 with hA0 | hA0
  · exfalso
    obtain ⟨has, hsp, hsq, -, hd⟩ := hx
    exact absurd (hd.trans_le hA0) (not_lt.mpr (distanceAt_nonneg _ _ _ _ _ has hsp hsq))
  have hA'eq : ((A'.toNNReal : ℝ)) = A' := Real.coe_toNNReal A' hA0.le
  rw [← hA'eq, ← preimage_kernelParabolicBall_slab] at hx
  have hmem : (x, t i) ∈ kernelParabolicNeighborhood (X i).isKernel
      ((X i).data.basepoint, (X i).time) A'.toNNReal (A'.toNNReal ^ 2) (A'.toNNReal ^ 2) := hx
  have hreg := hrows.regular i
  have hpast : (X i).kernelStart ≤
      ((X i).data.basepoint, (X i).time).2 - ((A'.toNNReal ^ 2 : ℝ≥0) : ℝ) - 2 ^ 2 := by
    rw [NNReal.coe_pow, hA'eq]
    change (X i).kernelStart ≤ (X i).time - A' ^ 2 - 2 ^ 2
    linarith
  have hρ : r ∈ Ioc (0 : ℝ) (2 / 2) := ⟨hr.1, by linarith [hr.2]⟩
  exact pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood (ρ := r) (X i).data.S
    (X i).data.isSolution (X i).isKernel
    ((X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg)
    (Ioo_subset_Icc_self.trans hreg) (hreg.trans (X i).domain.regular_subset)
    ((X i).data.basepoint, (X i).time) (x, t i) A'.toNNReal (A'.toNNReal ^ 2)
    (A'.toNNReal ^ 2) one_pos two_pos
    (by change (X i).kernelStart ≤ (X i).time - 1; nlinarith [sq_nonneg A']) hpast hmem
    hρ (hrows.entropy i)

end Leaves

/-! ## The good set -/

/-- **`RowSliceClaimGoodSetLevelTwoStatementGen'` in positive dimension.** Off the transport
tail and the two staticity tails, a slice point lies in `P*(pole; A')`, has `N(r²) ≥ -Y`, and
is scale-normalized `(ε, r)`-static (frame proved, energy and scalar mean off the tails). -/
theorem rowSliceClaimGoodSetGen'_of_pos {n k : ℕ} (hn : 0 < n) :
    RowSliceClaimGoodSetLevelTwoStatementGen'.{u} E n k := by
  intro hdim A X δ y hrows _htime _hself t hage η hη
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨A', hA'⟩ := hrows.claimTransportTailGn hdim hn hage hη3
  obtain ⟨Y, hY⟩ := hrows.claimNashFloorGn hdim hn hage A'
  refine ⟨A', Y, fun ε hε r hr => ?_⟩
  filter_upwards [hA', hY, hrows.claimRicciEnergyTailGn hage hε hr hη3,
    hrows.claimScalarMeanTailGn hage hε hr hη3,
    hrows.eventually_claim_static_frameGn hage hε hr] with i h1 h2 h3 h4 h5
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add h1 h3)) h4).trans_eq ?_))
  rotate_left
  · rw [← ENNReal.ofReal_add hη3.le hη3.le, ← ENNReal.ofReal_add (by positivity) hη3.le]
    congr 1
    ring
  intro x hx
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
  obtain ⟨⟨hT, hE⟩, hS⟩ := hnot
  apply hx
  refine ⟨hT, h2 x hT r hr, ?_⟩
  exact ⟨hε.1, hε.2, hr.1, h5.1, hE, hS, h5.2⟩

end RicciFlow.Bamler.Structure
