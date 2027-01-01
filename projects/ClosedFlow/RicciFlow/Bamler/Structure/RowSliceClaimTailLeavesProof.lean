/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceClaimTailKidsProof
import RicciFlow.Bamler.Structure.AlmostStaticIntegral
import RicciFlow.Geometry.Flow.RicciFlow.ScalarExpectation
import RicciFlow.Analysis.Heat.Evolving.ConjugateMeanReproduction
import RicciFlow.Bamler.Transport.CenterSeparation
import RicciFlow.Bamler.Transport.KernelNeighborhoodBridge
import RicciFlow.Bamler.Variance.CenterSeparation
import RicciFlow.Bamler.Entropy.ParabolicNeighborhoodNashLower

/-! # The staticity tails of the Claim at level two

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim in `Thm_limit_from_almost_cone`
(lines 5800–5838), line 5817: the scale-normalized staticity propagates from the pole to most
re-pointed slice points.

* `rowSliceClaimScalarMeanTailLevelTwo` proves `RowSliceClaimScalarMeanTailLevelTwoStatement`:
  the re-pointed scalar mean is nondecreasing in time (`□R = 2|Ric|² ≥ 0`), at least `-δᵢ`, and
  its mean over the slice is the pole's scalar mean (reproduction formula), at most `δᵢ`;
  Markov's inequality gives the tail.
* `rowSliceClaimRicciEnergyTailLevelTwo` proves `RowSliceClaimRicciEnergyTailLevelTwoStatement`:
  the re-pointed Ricci energy is half the increase of the re-pointed scalar mean over the band;
  its mean over the slice is half the increase of the pole's scalar mean, at most `δᵢ`.
* `rowSliceClaimTransportTailLevelTwo` proves `RowSliceClaimTransportTailLevelTwoStatement`
  (`Lem_nu_Pstar_bound`, lines 4668–4672): the transport distance at time `T - A'²` is at most
  the one at the slice (`W₁`-monotonicity), hence at most `√(Hₙ(T - tᵢ)) + d_{tᵢ}(z, x)` for an
  `Hₙ`-center `z` of `ν_{pole;tᵢ}`; the variance bound gives the tail.
* `rowSliceClaimNashFloorLevelTwo` proves `RowSliceClaimNashFloorLevelTwoStatement`: the
  entropy budget anchors `N_pole(1) ≥ -A`, and the proved Nash lower bound on general
  transport neighborhoods (`pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood`) gives a
  uniform floor for `N_{x,tᵢ}(1)` on `P*(pole; A')`.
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
def rowSliceScalarMean (X : ClosedUnitRicciSource.{u} E) (t w : ℝ) (x : X.data.M) : ℝ :=
  ∫ z, metricScalarAt (X.data.S.base.metric w) z ∂conjugateKernelMeasure X.data.S.base.metric
    X.kernel t x w

section Leaves
variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}

/-- Eventually the tolerance is below `c` and the scale-`r` band at the slice lies in the
pole's band at scale one. -/
theorem SplitStaticRows.eventually_claim_band_subset (hrows : SplitStaticRows 2 A X δ y)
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

/-- **The re-pointed scalar means at a time of the pole's band.** For `w` in the pole's band
strictly before the slice, `x ↦ ∫ R dν_{x,tᵢ;w}` is continuous, its slice mean is the pole's
scalar mean at `w` (reproduction formula), it is at least `-δᵢ`, and the pole's scalar mean at
`w` lies in `[-δᵢ, δᵢ]`. -/
theorem SplitStaticRows.slice_scalar_mean_facts (hrows : SplitStaticRows 2 A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) {w : ℝ}
    (hw : w ∈ Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1))
    (hwt : w < t i) :
    Continuous (rowSliceScalarMean (X i) (t i) w) ∧
      (∫ x, rowSliceScalarMean (X i) (t i) w x ∂conjugateKernelMeasure
        (X i).data.S.base.metric (X i).kernel (X i).time (X i).data.basepoint (t i)) =
        rowSliceScalarMean (X i) (X i).time w (X i).data.basepoint ∧
      (∀ x, -δ i ≤ rowSliceScalarMean (X i) (t i) w x) ∧
      -δ i ≤ rowSliceScalarMean (X i) (X i).time w (X i).data.basepoint ∧
      rowSliceScalarMean (X i) (X i).time w (X i).data.basepoint ≤ δ i := by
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
theorem SplitStaticRows.slice_scalar_mean_mono (hrows : SplitStaticRows 2 A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) {s v : ℝ}
    (hs : (X i).kernelStart ≤ s) (hsv : s ≤ v) (hvt : v ≤ t i) (x : (X i).data.M) :
    rowSliceScalarMean (X i) (t i) s x ≤ rowSliceScalarMean (X i) (t i) v x := by
  have htT : t i ≤ (X i).time := by linarith [(hage i).1]
  exact integral_conjugate_scalar_mono (X i).data.S (X i).data.isSolution
    (fun w hw => hrows.regular i ⟨hw.1.le, hw.2.le.trans htT⟩) (hrows.locallySmooth i)
    (X i).isKernel hs hsv hvt htT
    (fun w hw => (X i).domain.regular_subset
      (hrows.regular i ⟨hs.trans hw.1, hw.2.trans (hvt.trans htT)⟩)) x

end Leaves

/-! ## The scalar-mean tail -/

/-- **The scalar-mean tail of the re-pointed staticity** (Bamler III, `RF-30-arxiv-2.tex`,
line 5817). Off a set of slice mass `≤ 2δᵢ/ε`, every scale-`r` scalar mean is `≤ ε`. -/
theorem rowSliceClaimScalarMeanTailLevelTwo :
    RowSliceClaimScalarMeanTailLevelTwoStatement.{u} E := by
  intro _ A X δ y hrows _ _ t hage ε hε r hr η hη
  have hc : 0 < η * ε / 2 := by have := hε.1; positivity
  filter_upwards [hrows.eventually_claim_band_subset hage hε hr hc] with i hi
  obtain ⟨hδc, hband⟩ := hi
  have hδ := hrows.tolerance_pos i
  have hord := splitting_time_order (T := t i) hε.1 hε.2 hr.1
  have hks := hrows.kernel_start i
  have htT : t i ≤ (X i).time := by linarith [(hage i).1]
  have hat : (X i).kernelStart ≤ t i := (hrows.kernelStart_lt_slice hage i).le
  have hv := hband ⟨hord.1.le, le_rfl⟩
  obtain ⟨hIc, hIrep, hIlow, -, hup⟩ := hrows.slice_scalar_mean_facts hage i hv hord.2
  have hP := (X i).isKernel.isProbabilityMeasure_conjugate hat htT le_rfl (X i).data.basepoint
  have hfi : Integrable (fun x => rowSliceScalarMean (X i) (t i) (splittingEnd (t i) ε r) x +
      δ i) (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) :=
    (hIc.add continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hf0 : 0 ≤ᵐ[conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i)]
      fun x => rowSliceScalarMean (X i) (t i) (splittingEnd (t i) ε r) x + δ i :=
    Eventually.of_forall fun x => by
      have := hIlow x
      simp only [Pi.zero_apply]
      linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg hf0 hfi ε
  have hint : (∫ x, (rowSliceScalarMean (X i) (t i) (splittingEnd (t i) ε r) x + δ i)
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) =
      rowSliceScalarMean (X i) (X i).time (splittingEnd (t i) ε r) (X i).data.basepoint +
        δ i := by
    rw [integral_add (hIc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _), hIrep]
    simp
  have hreal : (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i)).real
      {x | ε ≤ rowSliceScalarMean (X i) (t i) (splittingEnd (t i) ε r) x + δ i} ≤ η := by
    refine le_of_mul_le_mul_left ?_ hε.1
    linarith
  refine le_trans (measure_mono ?_) ((ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hreal))
  intro x hx
  simp only [mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨s, hs, hlt⟩ := hx
  change ε ≤ rowSliceScalarMean (X i) (t i) (splittingEnd (t i) ε r) x + δ i
  have hmono := hrows.slice_scalar_mean_mono hage i (hks.trans (hband hs).1) hs.2
    hord.2.le x
  have hJ := pos_of_mul_pos_right (hε.1.trans hlt) (sq_nonneg r)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hr.1.le hr.2) hJ.le
  have h4 : ε < rowSliceScalarMean (X i) (t i) s x := by
    unfold rowSliceScalarMean
    linarith
  linarith

/-! ## The Ricci-energy tail -/

/-- **The Ricci-energy tail of the re-pointed staticity** (Bamler III, `RF-30-arxiv-2.tex`,
line 5817). The scale-`r` Ricci energy at `x` is `r²/2` times the increase of the re-pointed
scalar mean over the band; off a set of slice mass `≤ δᵢ/ε` it is `≤ ε`. -/
theorem rowSliceClaimRicciEnergyTailLevelTwo :
    RowSliceClaimRicciEnergyTailLevelTwoStatement.{u} E := by
  intro _ A X δ y hrows _ _ t hage ε hε r hr η hη
  have hc : 0 < η * ε := by have := hε.1; positivity
  filter_upwards [hrows.eventually_claim_band_subset hage hε hr hc] with i hi
  obtain ⟨hδc, hband⟩ := hi
  have hord := splitting_time_order (T := t i) hε.1 hε.2 hr.1
  have hks := hrows.kernel_start i
  have htT : t i ≤ (X i).time := by linarith [(hage i).1]
  have hat : (X i).kernelStart ≤ t i := (hrows.kernelStart_lt_slice hage i).le
  have hu := hband ⟨le_rfl, hord.1.le⟩
  have hv := hband ⟨hord.1.le, le_rfl⟩
  have hau : (X i).kernelStart ≤ splittingStart (t i) ε r := hks.trans hu.1
  obtain ⟨hIcv, hIrepv, -, -, hupv⟩ := hrows.slice_scalar_mean_facts hage i hv hord.2
  obtain ⟨hIcu, hIrepu, -, hlowu, -⟩ :=
    hrows.slice_scalar_mean_facts hage i hu (hord.1.trans hord.2)
  have hflow : Ioo (X i).kernelStart (t i) ⊆ (X i).domain.regular :=
    fun w hw => hrows.regular i ⟨hw.1.le, hw.2.le.trans htT⟩
  have hcarrier : Icc (splittingStart (t i) ε r) (splittingEnd (t i) ε r) ⊆
      (X i).domain.carrier := fun w hw => (X i).domain.regular_subset
    (hrows.regular i ⟨hau.trans hw.1, hw.2.trans (hord.2.le.trans htT)⟩)
  have hE (x : (X i).data.M) :
      staticRicciEnergy (X i).data.S.base.metric (X i).kernel (t i) ε r x =
        ENNReal.ofReal (r ^ 2 *
          ((rowSliceScalarMean (X i) (t i) (splittingEnd (t i) ε r) x -
            rowSliceScalarMean (X i) (t i) (splittingStart (t i) ε r) x) / 2)) := by
    rw [staticRicciEnergy_eq_ofReal_integral (X i).data.S (X i).data.isSolution (X i).isKernel
      (hrows.locallySmooth i) hflow hau htT hcarrier hε.1 hε.2 hr.1 x]
    have h2 := (integral_conjugate_ricciSq_integrable_and_eq (X i).data.S (X i).data.isSolution
      hflow (hrows.locallySmooth i) (X i).isKernel hau hord.1.le hord.2.le htT hcarrier x).2
    congr 2
    unfold rowSliceScalarMean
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
      fun x => rowSliceScalarMean (X i) (t i) (splittingEnd (t i) ε r) x -
        rowSliceScalarMean (X i) (t i) (splittingStart (t i) ε r) x :=
    Eventually.of_forall fun x => by
      have := hrows.slice_scalar_mean_mono hage i hau hord.1.le hord.2.le x
      simp only [Pi.zero_apply]
      linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg hf0 (hint.sub hinu) (2 * ε)
  rw [integral_sub hint hinu, hIrepv, hIrepu] at hmk
  have hreal : (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i)).real
      {x | 2 * ε ≤ rowSliceScalarMean (X i) (t i) (splittingEnd (t i) ε r) x -
        rowSliceScalarMean (X i) (t i) (splittingStart (t i) ε r) x} ≤ η := by
    refine le_of_mul_le_mul_left ?_ (by linarith [hε.1] : (0 : ℝ) < 2 * ε)
    linarith
  refine le_trans (measure_mono ?_) ((ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hreal))
  intro x hx
  simp only [mem_ofPred_eq] at hx
  rw [hE x, ENNReal.ofReal_le_ofReal_iff hε.1.le, not_le] at hx
  change 2 * ε ≤ rowSliceScalarMean (X i) (t i) (splittingEnd (t i) ε r) x -
    rowSliceScalarMean (X i) (t i) (splittingStart (t i) ε r) x
  have hJ := pos_of_mul_pos_right (hε.1.trans hx) (sq_nonneg r)
  have h3 := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hr.1.le hr.2) hJ.le
  linarith

/-! ## The transport tail -/

/-- **The transport tail** (Bamler III, `RF-30-arxiv-2.tex`, line 5815, `Lem_nu_Pstar_bound`,
lines 4668–4672). With `R² ≥ 2Hₙ/η` and `A' = R + √(2Hₙ) + 2`, a slice point within `R` of an
`Hₙ`-center of `ν_{pole;tᵢ}` lies in `P*(pole; A')` once `kernelStart ≤ T - A'²`. -/
theorem rowSliceClaimTransportTailLevelTwo :
    RowSliceClaimTransportTailLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows _ _ t hage η hη
  have hn : 0 < Module.finrank ℝ E := by omega
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  have hH := Hn_pos 4
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Real.sqrt (2 * Hn 4 / η) + 1 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hsq0 := Real.sqrt_nonneg (2 * Hn 4)
  refine ⟨R + Real.sqrt (2 * Hn 4) + 2, ?_⟩
  obtain ⟨A', hA'def⟩ : ∃ A' : ℝ, A' = R + Real.sqrt (2 * Hn 4) + 2 := ⟨_, rfl⟩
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
  have hg := hrows.locallySmooth i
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
        Real.sqrt (2 * Hn 4) := by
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
  have hs2 : Real.sqrt (2 * Hn 4 / η) ^ 2 = 2 * Hn 4 / η := Real.sq_sqrt (by positivity)
  have hR2 : Real.sqrt (2 * Hn 4 / η) ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  have h5 : η * Real.sqrt (2 * Hn 4 / η) ^ 2 = 2 * Hn 4 := by
    rw [hs2]
    field_simp
  have hbound : Hn (Module.finrank ℝ E) * ((X i).time - t i) / R ^ 2 ≤ η := by
    rw [hdim, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hR2 hη.le, mul_le_mul_of_nonneg_left ha.2 hH.le]
  exact (measure_mono hsub).trans ((ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal (hmass.trans hbound)))

/-! ## The Nash floor -/

/-- **The Nash floor at scale one on the transport ball** (Bamler III, `RF-30-arxiv-2.tex`,
line 5816). The entropy budget `-A ≤ N_pole(1)` and the Nash lower bound on transport
neighborhoods give `N_{x,tᵢ}(1) ≥ -Y` on `P*(pole; A')` once `kernelStart ≤ T - A'² - 4`. -/
theorem rowSliceClaimNashFloorLevelTwo :
    RowSliceClaimNashFloorLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows _ _ t hage A'
  have hn : 0 < Module.finrank ℝ E := by omega
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  refine ⟨parabolicNeighborhoodNashLowerBudget (Module.finrank ℝ E) A 1 A'.toNNReal
    (A'.toNNReal ^ 2) (A'.toNNReal ^ 2) 2, ?_⟩
  have hc : 0 < (A' ^ 2 + 8)⁻¹ := by positivity
  filter_upwards [hrows.tolerance_tendsto.eventually (gt_mem_nhds hc)] with i hi x hx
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
  have h := pointedNashEntropy_ge_of_mem_kernelParabolicNeighborhood (ρ := 1) (X i).data.S
    (X i).data.isSolution (X i).isKernel (hrows.locallySmooth i)
    (Ioo_subset_Icc_self.trans hreg) (hreg.trans (X i).domain.regular_subset)
    ((X i).data.basepoint, (X i).time) (x, t i) A'.toNNReal (A'.toNNReal ^ 2)
    (A'.toNNReal ^ 2) one_pos two_pos
    (by change (X i).kernelStart ≤ (X i).time - 1; nlinarith [sq_nonneg A']) hpast hmem
    (by norm_num) (hrows.entropy i)
  refine h.trans_eq ?_
  norm_num

/-! ## The good set -/

/-- **`RowSliceClaimGoodSetLevelTwoStatement`**, from its four proved children. -/
theorem rowSliceClaimGoodSetLevelTwo : RowSliceClaimGoodSetLevelTwoStatement.{u} E :=
  rowSliceClaimGoodSetLevelTwo_of_children rowSliceClaimTransportTailLevelTwo
    rowSliceClaimNashFloorLevelTwo rowSliceClaimRicciEnergyTailLevelTwo
    rowSliceClaimScalarMeanTailLevelTwo

/-! ## The mean drift over two row children -/

/-- The heat residual `∂ₜq - Δq` of the almost-radial potential, with the time derivative
taken within the wide band `[T - 3, T - 1]`. -/
def rowBandBoxResidual (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (r : ℝ) (x : X.data.M) : ℝ :=
  derivWithin (fun v => almostRadialPotential X.data.S.base.metric X.kernel X.time 1
      X.data.basepoint y v x) (Icc (X.time - 3) (X.time - 1)) r -
    sliceLaplacian X.data.S.base.metric r
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y r) x

/-- The box defect `|□q + 4|` of the almost-radial potential (`n - k = 2`). -/
def rowBandBoxDefect (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (r : ℝ) (x : X.data.M) : ℝ :=
  |rowBandBoxResidual X y r x + 4|

/-- The re-pointed mean `∫ q_σ dν_{x,t;σ}` of the almost-radial potential. -/
def rowSliceRadialMean (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t σ : ℝ) (x : X.data.M) : ℝ :=
  ∫ z, almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint y σ z
    ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x σ

/-- The re-pointed box defect `∫ |□q + 4| dν_{x,t;r}`. -/
def rowSliceBoxMean (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t r : ℝ) (x : X.data.M) : ℝ :=
  ∫ z, rowBandBoxDefect X y r z ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x r

/-- The window error `∫_{t-2τ'}^{t-τ'} ∫ |□q + 4| dν_{x,t;r} dr`. -/
def rowSliceWindowError (X : ClosedUnitRicciSource.{u} E) (y : Fin 2 → ℝ → X.data.M → ℝ)
    (t τ' : ℝ) (x : X.data.M) : ℝ :=
  ∫ r in (t - 2 * τ')..(t - τ'), rowSliceBoxMean X y t r x

/-- **The box defect along the pole tends to zero** (Bamler III, `RF-30-arxiv-2.tex`,
`Prop_construction_almost_radial`, lines 4010–4032, clauses `Dq`, `Hq`, with the Gram bound of
the strong splitting map, lines 4034–4130). Along `(2, δᵢ, 1)`-split, static and selfsimilar
rows with `δᵢ → 0`, `∫_{T-3}^{T-1} ∫ |□q + 4| dν_{pole;r} dr → 0`.

Why it is true. On the band, with `n = 4` and `k = 2`, `□q + 4 = ∂ₜq - (Δq - 4)` and
`Δq - 4 = tr(∇²q - 2(g - Σ dyⱼ ⊗ dyⱼ)) + 2Σ(1 - |∇yⱼ|²)`, so
`|□q + 4| ≤ |∂ₜq| + 2|∇²q - 2(g - Σ dyⱼ²)| + 2Σ||∇yⱼ|² - 1|`. The time integrals over
`[T - ε⁻¹, T - ε] ⊇ [T - 3, T - 1]` (`ε ≤ 1/3`) of the first two are small by clauses `Dq` and
`Hq` of `almostRadial_homogeneous_estimates` at `α = 0`, `r = 1` (with `2√H ≤ H/b + b`), and
the Gram part is `≤ 2δᵢ` by the strong splitting estimate. Inside the band the within
derivative is the derivative, and the band ends are a null set. -/
def RowSliceBoxDefectBandLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  Tendsto (fun i => ∫ r in ((X i).time - 3)..((X i).time - 1),
    rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint) atTop (𝓝 0)

/-- **The forward Duhamel bound for the box defect** (Bamler III, `RF-30-arxiv-2.tex`,
line 5814, the reproduction formula with `□q ≈ -4`). On split static rows, for
`T - 3 ≤ σ < t ≤ T - 1`, `∫ |q_t - ∫ q_σ dν_{·,t;σ} + 4(t - σ)| dν_{pole;t}` is at most
`∫_σ^t ∫ |□q + 4| dν_{pole;r} dr`.

Why it is true. `w_r = q_r + 4r - P_{σ→r}(q_σ + 4σ)`, with `P` the heat evolution of the same
kernel (smooth on `[σ, T] × M` by the contract field `smoothInitial`), vanishes at `r = σ`, is
smooth on `[σ, t]`, and `□w = □q + 4` on `(σ, t)` (`P` solves the heat equation there). The
conjugate `L¹` growth bound `conjugate_integral_abs_le_initial_add_heat_residual` at the pole,
with `t < T`, gives the claim, since `w_t(x) = q_t(x) - ∫ q_σ dν_{x,t;σ} + 4(t - σ)`
(`kernelEvolution_eq_integral`). Pole kernel times are all strictly before `T`. -/
def RowSliceBoxDuhamelLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  ∀ i, ∀ σ t : ℝ, (X i).time - 3 ≤ σ → σ < t → t ≤ (X i).time - 1 →
    (∫ x, |almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) t x - rowSliceRadialMean (X i) (y i) t σ x + 4 * (t - σ)|
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint t) ≤
      ∫ r in σ..t, rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint

/-- A window `[t - 2τ', t - τ']`, `τ' ≤ 1/32`, at a slice of age in `[1, 2]` lies in
`[T - 3, T - 1]`. -/
theorem window_subset_wideBand {T t τ' : ℝ} (ht : T - t ∈ Icc (1 : ℝ) 2)
    (hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 32)) : Icc (t - 2 * τ') (t - τ') ⊆ Icc (T - 3) (T - 1) :=
  Icc_subset_Icc (by linarith [ht.2, hτ'.2]) (by linarith [ht.1, hτ'.1])

section Drift
variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}

theorem SplitStaticRows.wideBand_subset (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    Icc ((X i).time - 3) ((X i).time - 1) ⊆
      Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) := by
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have h4 : (4 : ℝ) ≤ (δ i)⁻¹ := by
    have := one_div_le_one_div_of_le hδ hδ4
    simpa using this
  simp only [splittingStart, splittingEnd, one_pow, mul_one]
  exact Icc_subset_Icc (by linarith) (by linarith)

theorem SplitStaticRows.wideBand_subset_kernel (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    Icc ((X i).time - 3) ((X i).time - 1) ⊆ Ico (X i).kernelStart (X i).time := fun σ hσ =>
  ⟨(hrows.kernel_start i).trans (hrows.wideBand_subset i hσ).1, by linarith [hσ.2]⟩

theorem SplitStaticRows.wideBand_potential (hrows : SplitStaticRows 2 A X δ y) (i : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (almostRadialPotential (X i).data.S.base.metric (X i).kernel
        (X i).time 1 (X i).data.basepoint (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  almostRadialPotential_contMDiffOn (X i).isKernel le_rfl (hrows.wideBand_subset_kernel i)
    (fun j => ((hrows.split i).smooth j).mono (prod_mono (hrows.wideBand_subset i) subset_rfl))
    1 _

theorem SplitStaticRows.continuousOn_boxResidual (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) : ContinuousOn (Function.uncurry (rowBandBoxResidual (X i) (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) := by
  have hmetric := (hrows.locallySmooth i).contMDiffOn.mono (prod_mono
    (fun σ hσ => ⟨(hrows.wideBand_subset_kernel i hσ).1,
      (hrows.wideBand_subset_kernel i hσ).2.le⟩) subset_rfl)
  exact (contMDiffOn_heat_residual_within _ (uniqueDiffOn_Icc (by linarith)) hmetric
    (hrows.wideBand_potential i)).continuousOn

theorem SplitStaticRows.continuousOn_boxDefect (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) : ContinuousOn (Function.uncurry (rowBandBoxDefect (X i) (y i)))
      (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ) :=
  ((hrows.continuousOn_boxResidual i).add continuousOn_const).abs

/-- Moving re-pointed means of band-continuous tests are continuous strictly before the
slice. -/
theorem SplitStaticRows.continuousOn_slice_moving (hrows : SplitStaticRows 2 A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) (x : (X i).data.M)
    {J : Set ℝ} (hJ : J ⊆ Icc ((X i).time - 3) ((X i).time - 1)) (hJt : ∀ r ∈ J, r < t i)
    (f : ℝ → (X i).data.M → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc ((X i).time - 3) ((X i).time - 1) ×ˢ univ)) :
    ContinuousOn (fun r => ∫ z, f r z
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x r) J :=
  (X i).isKernel.continuousOn_conjugate_moving_integral (hrows.locallySmooth i)
    (hrows.kernelStart_lt_slice hage i) (by linarith [(hage i).1]) x
    (fun r hr => ⟨(hrows.wideBand_subset_kernel i (hJ hr)).1, (hJt r hr).le⟩) f
    (hf.mono (prod_mono hJ subset_rfl))

/-- The pole's box mean is continuous on the wide band (strictly before `T`). -/
theorem SplitStaticRows.continuousOn_poleBoxMean (hrows : SplitStaticRows 2 A X δ y)
    (i : ℕ) : ContinuousOn (fun r => rowSliceBoxMean (X i) (y i) (X i).time r
      (X i).data.basepoint) (Icc ((X i).time - 3) ((X i).time - 1)) :=
  (X i).isKernel.continuousOn_conjugate_moving_integral (hrows.locallySmooth i)
    (hrows.kernelStart_lt_time i) le_rfl _
    (fun _ hr => ⟨(hrows.wideBand_subset_kernel i hr).1,
      (hrows.wideBand_subset_kernel i hr).2.le⟩) _ (hrows.continuousOn_boxDefect i)

/-- Re-pointed box means at a band time before the slice: continuity and reproduction. -/
theorem SplitStaticRows.sliceBoxMean_facts (hrows : SplitStaticRows 2 A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) {r : ℝ}
    (hr : r ∈ Icc ((X i).time - 3) ((X i).time - 1)) (hrt : r < t i) :
    Continuous (rowSliceBoxMean (X i) (y i) (t i) r) ∧
      (∫ x, rowSliceBoxMean (X i) (y i) (t i) r x ∂conjugateKernelMeasure
        (X i).data.S.base.metric (X i).kernel (X i).time (X i).data.basepoint (t i)) =
        rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint :=
  (X i).isKernel.continuous_and_integral_conjugate_mean
    (hrows.wideBand_subset_kernel i hr).1 hrt (by linarith [(hage i).1]) le_rfl _
    (continuousOn_univ.mp ((hrows.continuousOn_boxDefect i).uncurry_left r hr))
    (X i).data.basepoint

/-- Re-pointed radial means at a band time before the slice are continuous. -/
theorem SplitStaticRows.continuous_radialMean (hrows : SplitStaticRows 2 A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) {σ : ℝ}
    (hσ : σ ∈ Icc ((X i).time - 3) ((X i).time - 1)) (hσt : σ < t i) :
    Continuous (rowSliceRadialMean (X i) (y i) (t i) σ) :=
  ((X i).isKernel.continuous_and_integral_conjugate_mean
    (hrows.wideBand_subset_kernel i hσ).1 hσt (by linarith [(hage i).1]) le_rfl _
    (continuousOn_univ.mp ((hrows.wideBand_potential i).continuousOn.uncurry_left σ hσ))
    (X i).data.basepoint).1

/-- **The drift inside the window** (strictly before the slice). For `σ` in the window,
`∫ q_σ dν_{x,tᵢ;σ} ≥ ∫ q_{tᵢ-τ'} dν_{x,tᵢ;tᵢ-τ'} - E(x)`, by the conjugate residual identity and
`□q ≤ |□q + 4|`. -/
theorem SplitStaticRows.window_drift_le (hrows : SplitStaticRows 2 A X δ y) {t : ℕ → ℝ}
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {τ' : ℝ} (hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 32))
    (i : ℕ) (x : (X i).data.M) {σ : ℝ} (hσ : σ ∈ Icc (t i - 2 * τ') (t i - τ')) :
    rowSliceRadialMean (X i) (y i) (t i) (t i - τ') x -
        rowSliceWindowError (X i) (y i) (t i) τ' x ≤
      rowSliceRadialMean (X i) (y i) (t i) σ x := by
  have hW := window_subset_wideBand (hage i) hτ'
  have ha := hage i
  have hτ := hτ'.1
  have htT : t i ≤ (X i).time := by linarith [ha.1]
  have hWt : ∀ r ∈ Icc (t i - 2 * τ') (t i - τ'), r < t i := fun r hr => by linarith [hr.2]
  have hE0 (r : ℝ) : 0 ≤ rowSliceBoxMean (X i) (y i) (t i) r x :=
    integral_nonneg fun z => abs_nonneg _
  have hEint : IntervalIntegrable (fun r => rowSliceBoxMean (X i) (y i) (t i) r x) volume
      (t i - 2 * τ') (t i - τ') :=
    (hrows.continuousOn_slice_moving hage i x hW hWt _
      (hrows.continuousOn_boxDefect i)).intervalIntegrable_of_Icc (by linarith)
  have hmono : (∫ r in σ..(t i - τ'), rowSliceBoxMean (X i) (y i) (t i) r x) ≤
      rowSliceWindowError (X i) (y i) (t i) τ' x := by
    unfold rowSliceWindowError
    exact intervalIntegral.integral_mono_interval hσ.1 hσ.2 le_rfl
      (Eventually.of_forall fun r => hE0 r) hEint
  rcases hσ.2.eq_or_lt with heq | hlt
  · rw [heq, intervalIntegral.integral_same] at hmono
    rw [heq]
    linarith
  have hJ : Icc σ (t i - τ') ⊆ Icc (t i - 2 * τ') (t i - τ') := Icc_subset_Icc hσ.1 le_rfl
  have hJt : ∀ r ∈ Icc σ (t i - τ'), r < t i := fun r hr => hWt r (hJ hr)
  have hσa : (X i).kernelStart ≤ σ := (hrows.wideBand_subset_kernel i (hW hσ)).1
  have hres := conjugate_integral_heat_residual_eq_sub (X i).isKernel (hrows.locallySmooth i)
    hσa hlt (by linarith : t i - τ' < t i) htT
    (by linarith : (X i).time - 3 < (X i).time - 1)
    (fun r hr => ⟨(hrows.wideBand_subset_kernel i hr).1,
      (hrows.wideBand_subset_kernel i hr).2.le⟩) (hJ.trans hW) x _
    (hrows.wideBand_potential i)
  change (∫ r in σ..(t i - τ'), ∫ z, rowBandBoxResidual (X i) (y i) r z
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x r) =
    rowSliceRadialMean (X i) (y i) (t i) (t i - τ') x -
      rowSliceRadialMean (X i) (y i) (t i) σ x at hres
  have hRc := hrows.continuousOn_slice_moving hage i x (hJ.trans hW) hJt _
    (hrows.continuousOn_boxResidual i)
  have hBc := hrows.continuousOn_slice_moving hage i x (hJ.trans hW) hJt _
    (hrows.continuousOn_boxDefect i)
  have hle : (∫ r in σ..(t i - τ'), ∫ z, rowBandBoxResidual (X i) (y i) r z
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x r) ≤
      ∫ r in σ..(t i - τ'), rowSliceBoxMean (X i) (y i) (t i) r x := by
    refine intervalIntegral.integral_mono_on hlt.le (hRc.intervalIntegrable_of_Icc hlt.le)
      (hBc.intervalIntegrable_of_Icc hlt.le) fun r hr => ?_
    have hrb := hW (hJ hr)
    have hP := (X i).isKernel.isProbabilityMeasure_conjugate
      (hrows.wideBand_subset_kernel i hrb).1 (hJt r hr).le htT x
    have hc := continuousOn_univ.mp ((hrows.continuousOn_boxResidual i).uncurry_left r hrb)
    unfold rowSliceBoxMean
    refine integral_mono (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      ((hc.add continuous_const).abs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun z => ?_
    have := le_abs_self (rowBandBoxResidual (X i) (y i) r z + 4)
    change rowBandBoxResidual (X i) (y i) r z ≤ |rowBandBoxResidual (X i) (y i) r z + 4|
    linarith
  linarith

/-- **The window error is small in slice mass** (Tonelli and the reproduction formula, strictly
before the slice): `ν_{pole;tᵢ}{E ≥ c} ≤ c⁻¹ ∫_{tᵢ-2τ'}^{tᵢ-τ'} ∫ |□q + 4| dν_{pole;r} dr`. -/
theorem SplitStaticRows.windowError_mass_le (hrows : SplitStaticRows 2 A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {τ' : ℝ}
    (hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 32)) (i : ℕ) {c : ℝ} (hc : 0 < c) :
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) {x | c ≤ rowSliceWindowError (X i) (y i) (t i) τ' x} ≤
      ENNReal.ofReal ((∫ r in (t i - 2 * τ')..(t i - τ'),
        rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint) / c) := by
  have hW := window_subset_wideBand (hage i) hτ'
  have ha := hage i
  have hτ := hτ'.1
  have hle : t i - 2 * τ' ≤ t i - τ' := by linarith
  have hWt : ∀ r ∈ Icc (t i - 2 * τ') (t i - τ'), r < t i := fun r hr => by linarith [hr.2]
  have htT : t i ≤ (X i).time := by linarith [ha.1]
  have hat : (X i).kernelStart ≤ t i := (hrows.kernelStart_lt_slice hage i).le
  have hP := (X i).isKernel.isProbabilityMeasure_conjugate hat htT le_rfl (X i).data.basepoint
  obtain ⟨P, hPc, hPmem, hPeq⟩ : ∃ P : ℝ → ℝ, Continuous P ∧
      (∀ r, P r ∈ Icc (t i - 2 * τ') (t i - τ')) ∧
      ∀ r ∈ Icc (t i - 2 * τ') (t i - τ'), P r = r :=
    ⟨fun r => projIcc _ _ hle r, continuous_subtype_val.comp continuous_projIcc,
      fun r => (projIcc _ _ hle r).2, fun r hr => by simp only [projIcc_of_mem hle hr]⟩
  have hfacts (r : ℝ) (hr : r ∈ Icc (t i - 2 * τ') (t i - τ')) :=
    hrows.sliceBoxMean_facts hage i (hW hr) (hWt r hr)
  have hGc (x : (X i).data.M) :
      Continuous (fun r => rowSliceBoxMean (X i) (y i) (t i) (P r) x) :=
    (hrows.continuousOn_slice_moving hage i x hW hWt _
      (hrows.continuousOn_boxDefect i)).comp_continuous hPc hPmem
  have hG0 (r : ℝ) (x : (X i).data.M) : 0 ≤ rowSliceBoxMean (X i) (y i) (t i) r x :=
    integral_nonneg fun z => abs_nonneg _
  have hGm : Measurable (Function.uncurry fun r x => rowSliceBoxMean (X i) (y i) (t i) (P r) x) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun r x => rowSliceBoxMean (X i) (y i) (t i) (P r) x) hGc
      (fun r => (hfacts (P r) (hPmem r)).1.measurable)
  have hsw : Measurable fun z : (X i).data.M × ℝ =>
      ENNReal.ofReal (rowSliceBoxMean (X i) (y i) (t i) (P z.2) z.1) :=
    (hGm.comp measurable_swap).ennreal_ofReal
  have hΦm : Measurable fun x => ∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'),
      ENNReal.ofReal (rowSliceBoxMean (X i) (y i) (t i) (P r) x) :=
    Measurable.lintegral_prod_right' hsw
  have hEl (x : (X i).data.M) : ENNReal.ofReal (rowSliceWindowError (X i) (y i) (t i) τ' x) =
      ∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'),
        ENNReal.ofReal (rowSliceBoxMean (X i) (y i) (t i) (P r) x) := by
    have hE : rowSliceWindowError (X i) (y i) (t i) τ' x =
        ∫ r in Ioc (t i - 2 * τ') (t i - τ'), rowSliceBoxMean (X i) (y i) (t i) (P r) x := by
      unfold rowSliceWindowError
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      simp only [hPeq r (Ioc_subset_Icc_self hr)]
    rw [hE]
    exact ofReal_integral_eq_lintegral_ofReal
      ((hGc x).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun r => hG0 _ x)
  have hswap : (∫⁻ x, (∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'),
      ENNReal.ofReal (rowSliceBoxMean (X i) (y i) (t i) (P r) x))
      ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)) =
      ∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'), ∫⁻ x,
        ENNReal.ofReal (rowSliceBoxMean (X i) (y i) (t i) (P r) x)
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i) :=
    lintegral_lintegral_swap (by exact hsw.aemeasurable)
  have hpole := ((hrows.continuousOn_poleBoxMean i).mono hW).integrableOn_Icc (μ := volume)
  have hinner : (∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'), ∫⁻ x,
        ENNReal.ofReal (rowSliceBoxMean (X i) (y i) (t i) (P r) x)
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)) =
      ENNReal.ofReal (∫ r in (t i - 2 * τ')..(t i - τ'),
        rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint) := by
    rw [intervalIntegral.integral_of_le hle, ofReal_integral_eq_lintegral_ofReal
      (hpole.mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun r => integral_nonneg fun z => abs_nonneg _)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hr' := Ioc_subset_Icc_self hr
    rw [hPeq r hr', ← (hfacts r hr').2, ofReal_integral_eq_lintegral_ofReal
      ((hfacts r hr').1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun x => hG0 r x)]
  calc _ ≤ conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) {x | ENNReal.ofReal c ≤ ∫⁻ r in Ioc (t i - 2 * τ') (t i - τ'),
          ENNReal.ofReal (rowSliceBoxMean (X i) (y i) (t i) (P r) x)} :=
        measure_mono fun x hx => by
          change ENNReal.ofReal c ≤ _
          rw [← hEl x]
          exact ENNReal.ofReal_le_ofReal hx
    _ ≤ _ := meas_ge_le_lintegral_div hΦm.aemeasurable
        (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
    _ = _ := by rw [hswap, hinner, ENNReal.ofReal_div_of_pos hc]

end Drift

/-- **The mean drift over its two row children.** Off the window-error tail and the Duhamel
tail, `∫ q_σ dν_{x,tᵢ;σ} ≥ ∫ q_{tᵢ-τ'} dν - E(x) ≥ q_{tᵢ}(x) - |D(x)| - E(x) > q_{tᵢ}(x) - s/2`;
both tails have mass `≤ (4/s) ∫_{T-3}^{T-1} ∫ |□q + 4| dν_{pole}` `→ 0`. -/
theorem rowSliceClaimMeanDriftLevelTwo_of_children
    (hbox : RowSliceBoxDefectBandLevelTwoStatement.{u} E)
    (hduh : RowSliceBoxDuhamelLevelTwoStatement.{u} E) :
    RowSliceClaimMeanDriftLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows htime hself t hage s hs η hη τ' hτ'
  have hc : 0 < η * s / 8 := by positivity
  filter_upwards [(hbox hdim A X δ y hrows htime hself).eventually (gt_mem_nhds hc)] with i hi
  obtain ⟨ha1, ha2⟩ := hage i
  have hτ := hτ'.1
  have hτ1 := hτ'.2
  have htT : t i ≤ (X i).time := by linarith
  have hat : (X i).kernelStart ≤ t i := (hrows.kernelStart_lt_slice hage i).le
  have hW := window_subset_wideBand (hage i) hτ'
  have hp0 (r : ℝ) : 0 ≤ rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint :=
    integral_nonneg fun z => abs_nonneg _
  have hpI := (hrows.continuousOn_poleBoxMean i).intervalIntegrable_of_Icc (μ := volume)
    (by linarith : (X i).time - 3 ≤ (X i).time - 1)
  have hm1 : (∫ r in (t i - 2 * τ')..(t i - τ'),
      rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint) ≤
      ∫ r in ((X i).time - 3)..((X i).time - 1),
        rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun r => hp0 r) hpI
  have hm2 : (∫ r in (t i - τ')..(t i),
      rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint) ≤
      ∫ r in ((X i).time - 3)..((X i).time - 1),
        rowSliceBoxMean (X i) (y i) (X i).time r (X i).data.basepoint :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun r => hp0 r) hpI
  have hE := hrows.windowError_mass_le hage hτ' i (c := s / 4) (by positivity)
  have hD := hduh A X δ y hrows i (t i - τ') (t i) (by linarith) (by linarith) (by linarith)
  have hP := (X i).isKernel.isProbabilityMeasure_conjugate hat htT le_rfl (X i).data.basepoint
  have htb : t i ∈ Icc ((X i).time - 3) ((X i).time - 1) := ⟨by linarith, by linarith⟩
  have hqc := continuousOn_univ.mp ((hrows.wideBand_potential i).continuousOn.uncurry_left
    (t i) htb)
  have hFc := hrows.continuous_radialMean hage i (hW ⟨by linarith, le_rfl⟩)
    (by linarith : t i - τ' < t i)
  have hDc : Continuous (fun x => |almostRadialPotential (X i).data.S.base.metric
      (X i).kernel (X i).time 1 (X i).data.basepoint (y i) (t i) x -
      rowSliceRadialMean (X i) (y i) (t i) (t i - τ') x + 4 * (t i - (t i - τ'))|) :=
    ((hqc.sub hFc).add continuous_const).abs
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg _)
    (hDc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i))) (s / 4)
  have hreal : (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
      (X i).data.basepoint (t i)).real {x | s / 4 ≤
        |almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x -
          rowSliceRadialMean (X i) (y i) (t i) (t i - τ') x + 4 * (t i - (t i - τ'))|} ≤
      η / 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < s / 4)
    linarith
  have hsub : {x | ∃ σ ∈ Icc (t i - 2 * τ') (t i - τ'),
      ∫ z, almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) σ z
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ <
      almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x - s / 2} ⊆
      {x | s / 4 ≤ rowSliceWindowError (X i) (y i) (t i) τ' x} ∪
      {x | s / 4 ≤ |almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
          (X i).data.basepoint (y i) (t i) x -
          rowSliceRadialMean (X i) (y i) (t i) (t i - τ') x + 4 * (t i - (t i - τ'))|} := by
    intro x hx
    obtain ⟨σ, hσ, hlt⟩ := hx
    have hdr := hrows.window_drift_le hage hτ' i x hσ
    change rowSliceRadialMean (X i) (y i) (t i) σ x < _ at hlt
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hno
    have habs := le_abs_self (almostRadialPotential (X i).data.S.base.metric (X i).kernel
      (X i).time 1 (X i).data.basepoint (y i) (t i) x -
      rowSliceRadialMean (X i) (y i) (t i) (t i - τ') x + 4 * (t i - (t i - τ')))
    linarith [hno.1, hno.2]
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        refine add_le_add (hE.trans (ENNReal.ofReal_le_ofReal ?_))
          ((ofReal_measureReal (measure_ne_top _ _)).ge.trans (ENNReal.ofReal_le_ofReal hreal))
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **The Claim tail over the two box children** (the good set is proved). -/
theorem rowSliceRadiusClaimTailLevelTwo_of_boxChildren
    (hbox : RowSliceBoxDefectBandLevelTwoStatement.{u} E)
    (hduh : RowSliceBoxDuhamelLevelTwoStatement.{u} E) :
    RowSliceRadiusClaimTailLevelTwoStatement.{u} E :=
  rowSliceRadiusClaimTailLevelTwo_of_claimKids rowSliceClaimTransportTailLevelTwo
    rowSliceClaimNashFloorLevelTwo rowSliceClaimRicciEnergyTailLevelTwo
    rowSliceClaimScalarMeanTailLevelTwo (rowSliceClaimMeanDriftLevelTwo_of_children hbox hduh)

end RicciFlow.Bamler.Structure
