/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BadCenterChargeRows

/-! # The projected failures of the stopping test vanish on the rows

Bamler III, Proposition 17.3, display `eq_phi_S_small`, for the stopping
test "no strict stopping failure below `rmin`". For each integer potential
cutoff `m` the parameters are fixed first; along actual closed rows whose
splitting tolerance tends to zero, the outer measure of the projected
failures tends to zero. Inputs: the transformed endpoint statement
(Chat A) and the charged radius statement, as named hypotheses.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

theorem originalSlicingChargeMassBound_nonneg (A δ β : ℝ) :
    0 ≤ originalSlicingChargeMassBound A δ β := by
  unfold originalSlicingChargeMassBound
  positivity

theorem continuous_originalSlicingChargeMassBound (A δ : ℝ) :
    Continuous (fun β => originalSlicingChargeMassBound A δ β) := by
  unfold originalSlicingChargeMassBound
  fun_prop

/-- For each integer cutoff, fixed stopping parameters make the projected
failures of the stopping test vanish along the rows. -/
theorem exists_stopping_test_projected_bad_tendsto_zero
    (hEnd : OriginalStoppingPairEndpointStatement.{u, uE})
    (hRad : ChargedRadiusAtStopStatement.{u, uE})
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (m : ℕ) :
    ∃ σ rmin : ℝ, σ ∈ Ioc (0 : ℝ) (1 / 2) ∧ rmin ∈ Ioc (0 : ℝ) (1 / 10) ∧
    ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
      (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
    (∀ i, (X i).time = 0) → (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) →
    (∀ i, (X i).kernelStart ≤ splittingStart (X i).time (δ i) 1) →
    (∀ i, Icc (X i).kernelStart (X i).time ⊆ (X i).domain.regular) →
    (∀ i, -A ≤ (X i).entropy) → (∀ i, (X i).almostStatic (δ i)) →
    (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel 0 (δ i) 1
      (X i).data.basepoint (y i)) →
    Tendsto (fun i => (volume.prod (volume.prod volume))
      (closedRowProjectedBadSet (X i) (y i)
        (fun _ t x => noStrictStoppingFailure (X i) (y i) σ rmin t x) m)) atTop (𝓝 0) := by
  classical
  obtain ⟨η₀, hη₀, hη₀20, hE⟩ := hEnd A (m : ℝ)
  obtain ⟨η₁, hη₁, hR⟩ := hRad
  set η := min η₀ η₁ with hηdef
  have hη : 0 < η := lt_min hη₀ hη₁
  have hη20 : η ≤ 1 / 20 := (min_le_left _ _).trans hη₀20
  obtain ⟨σ, hσ, hE2⟩ := hE η ⟨hη, min_le_left _ _⟩
  obtain ⟨rmin, hrmin, δ₀, hδ₀, -, hE3⟩ := hE2 σ ⟨hσ.1, le_rfl⟩
  set α : ℝ := 1 / 60000 with hαdef
  have hα : α ∈ Ioc (0 : ℝ) (1 / 30720) := by rw [hαdef]; constructor <;> norm_num
  obtain ⟨K, Rmax, -, mstar, hmstar, hR2⟩ :=
    hR η ⟨hη, min_le_right _ _⟩ A (m : ℝ) σ α hσ hα
  refine ⟨σ, rmin, hσ, hrmin, ?_⟩
  intro X δ y htime hδpos hδ ha hJ hN hst hy
  let Mb : ℕ → ℝ → ℝ := fun i β => originalSlicingChargeMassBound A (δ i) β
  have hMb0 : Tendsto (fun i => Mb i 0) atTop (𝓝 0) :=
    tendsto_originalSlicingChargeMassBound_zero A hδ tendsto_const_nhds
  have hupper : Tendsto (fun i => (K : ℝ≥0∞) * ENNReal.ofReal (Mb i 0)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hMb0)
      (Or.inr ENNReal.coe_ne_top) (a := (K : ℝ≥0∞))
    simpa only [ENNReal.ofReal_zero, mul_zero] using h
  have hev : ∀ᶠ i in atTop, δ i ≤ δ₀ ∧ δ i ≤ 1 / 512 ∧ δ i ≤ η / 32 ∧ Mb i 0 < mstar := by
    have h1 := hδ.eventually (gt_mem_nhds hδ₀)
    have h2 := hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 512))
    have h3 := hδ.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 32))
    have h4 := hMb0.eventually (gt_mem_nhds hmstar)
    filter_upwards [h1, h2, h3, h4] with i a b c d
    exact ⟨a.le, b.le, c.le, d⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with i ⟨hiδ₀, hi512, hiη, hiM⟩
  -- the row `i`
  let Xi := X i
  let g := Xi.data.S.base.metric
  let μ : ℝ → Measure (Xi.data.M × ℝ) := fun β =>
    Xi.slicingChargeMeasure (y i) α (if 0 < β then β else 1)
  have hfin (β : ℝ) (hβ : 0 < β) := Xi.original_slicing_charge_measure_finite_and_le hdim A
    (htime i) ⟨hδpos i, hi512⟩ (ha i) (hJ i) (hN i) (hst i) (y i) (hy i) ⟨hα.1.le, hα.2⟩ hβ
  have hμβ (β : ℝ) (hβ : 0 < β) : μ β = Xi.slicingChargeMeasure (y i) α β := by
    simp only [μ, hβ, ↓reduceIte]
  have : ∀ β, IsFiniteMeasure (μ β) := fun β => by
    by_cases hβ : 0 < β
    · rw [hμβ β hβ]; exact (hfin β hβ).1
    · have : μ β = Xi.slicingChargeMeasure (y i) α 1 := by simp only [μ, hβ, ↓reduceIte]
      rw [this]; exact (hfin 1 one_pos).1
  let Φ : Xi.data.M × ℝ → ℝ × (ℝ × ℝ) := fun w => (w.2, y i 0 w.2 w.1, y i 1 w.2 w.1)
  let S : Set (Xi.data.M × ℝ) := {w | w.2 ∈ Ioo (-2 : ℝ) (-1) ∧ y i 0 w.2 w.1 ∈ Ioo (-1 : ℝ) 1 ∧
      y i 1 w.2 w.1 ∈ Ioo (-1 : ℝ) 1 ∧
      kernelPotential g Xi.kernel w.2 0 Xi.data.basepoint w.1 ≤ (m : ℝ) ∧
      ¬ noStrictStoppingFailure Xi (y i) σ rmin w.2 w.1}
  let Good : Xi.data.M × ℝ → ℝ → Prop := fun w ρ =>
    ρ ∈ Ioc (0 : ℝ) (1 / 10) ∧
    twoCoordinateStoppingCost g Xi.kernel (y i) w.2 w.1 (w.2 - ρ ^ 2) (w.2 - σ * ρ ^ 2) =
      (σ / ρ ^ 2) * min
        (∫ v in (w.2 - ρ ^ 2)..(w.2 - ρ ^ 2 / 2), ∫ x,
          regularizedGradientLength g (y i 0) 0 v x ∂conjugateKernelMeasure g Xi.kernel w.2 w.1 v)
        (∫ v in (w.2 - ρ ^ 2)..(w.2 - ρ ^ 2 / 2), ∫ x,
          regularizedOrderedTwoJacobian g (y i) 0 v x
            ∂conjugateKernelMeasure g Xi.kernel w.2 w.1 v) ∧
    ∃ Aρ : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g Xi.kernel w.2 η ρ w.1
        (poleShiftedCoordinates (y i) w.2 w.1)) Aρ ∧
      (∀ j, 1 - η < Aρ j j) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Aρ‖ < 10 * Real.rpow ρ (-η) ∧
      ρ ^ 2 / 4 ≤ Aρ 0 0 * (∫ v in (w.2 - ρ ^ 2)..(w.2 - ρ ^ 2 / 2), ∫ x,
          regularizedGradientLength g (y i 0) 0 v x ∂conjugateKernelMeasure g Xi.kernel w.2 w.1 v) ∧
      ρ ^ 2 / 4 ≤ Aρ.det * (∫ v in (w.2 - ρ ^ 2)..(w.2 - ρ ^ 2 / 2), ∫ x,
          regularizedOrderedTwoJacobian g (y i) 0 v x
            ∂conjugateKernelMeasure g Xi.kernel w.2 w.1 v) ∧
      (∀ r ∈ Icc ρ 1, ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
        IsPositiveLowerGramNormalizer (averagedSplittingGram g Xi.kernel w.2 η r w.1
          (poleShiftedCoordinates (y i) w.2 w.1)) B ∧
        IsStrongSplittingMap g Xi.kernel w.2 η r w.1
          (splittingLinearAction B (poleShiftedCoordinates (y i) w.2 w.1)))
  -- small regularization keeps the total mass below `mstar`
  have hMc : ContinuousWithinAt (Mb i) (Ioi 0) 0 :=
    (continuous_originalSlicingChargeMassBound A (δ i)).continuousWithinAt
  obtain ⟨βstar, hβstar, hβstarM⟩ : ∃ βstar : ℝ, 0 < βstar ∧
      ∀ β ∈ Ioc (0 : ℝ) βstar, Mb i β ≤ mstar := by
    have hev' : ∀ᶠ β in 𝓝 (0 : ℝ), Mb i β < mstar :=
      (continuous_originalSlicingChargeMassBound A (δ i)).continuousAt.eventually
        (gt_mem_nhds hiM)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev'
    refine ⟨ε / 2, by positivity, fun β hβ => (hball ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hβ.1]
    linarith only [hβ.2, hε]
  let βk : ℕ → ℝ := fun k => σ * (1 - η) * (1 / ((k : ℝ) + 1)) ^ (2 * η) / 1600
  have hη1 : 0 < 1 - η := by linarith only [hη20]
  have hβk (k : ℕ) : 0 < βk k := by
    have : 0 < (1 / ((k : ℝ) + 1)) ^ (2 * η) := Real.rpow_pos_of_pos (by positivity) _
    have := hσ.1
    positivity
  have hmain := Xi.volume_image_le_of_stop_charges (hJ i) μ Φ S Good Rmax K (Mb i) hMc
    hβstar βk hβk ?hS ?hcharge ?hmass
  case hS =>
    intro w hw
    obtain ⟨ht, -, -, hpot, hfail⟩ := hw
    simp only [noStrictStoppingFailure, not_forall, not_le, exists_prop] at hfail
    obtain ⟨rb, hrb, hpos⟩ := hfail
    have hq : Real.exp (-(m : ℝ) / 4) / 2 ≤ Real.exp (-kernelPotential g Xi.kernel w.2 0
        Xi.data.basepoint w.1 / 4) := by
      have h1 : Real.exp (-(m : ℝ) / 4) ≤ Real.exp (-kernelPotential g Xi.kernel w.2 0
          Xi.data.basepoint w.1 / 4) := Real.exp_le_exp.mpr (by linarith only [hpot])
      linarith only [h1, Real.exp_pos (-(m : ℝ) / 4)]
    have hend := hE3 E hdim Xi (htime i) (δ i) ⟨hδpos i, hiδ₀⟩ (ha i) (hJ i) (hN i) (hst i)
      (y i) (hy i) w.2 ⟨ht.1.le, ht.2.le⟩ w.1 hq rb hrb hpos
    obtain ⟨ρ, hρ, heq, -, Aρ, hAn, -, -, hAd, hAo, hp1, hp2, hbr⟩ := hend
    refine ⟨ρ, hrb.1.trans hρ.1, ⟨hrb.1.trans hρ.1, (hρ.2.le.trans hrmin.2)⟩, heq, Aρ, hAn,
      hAd, hAo, hp1, hp2, fun r hr => ?_⟩
    obtain ⟨B, hBn, hBs, -⟩ := hbr r hr
    exact ⟨B, hBn, hBs⟩
  case hcharge =>
    intro k β hβ w hw ρ hG hρk
    obtain ⟨ht, -, -, hpot, -⟩ := hw
    obtain ⟨hρ, heq, Aρ, hAn, hAd, hAo, hp1, hp2, hbr⟩ := hG
    have hβ0 : 0 < β := hβ.1
    have h2β : 2 * β ≤ σ * (1 - η) * ρ ^ (2 * η) / 800 := by
      have hk : β ≤ βk k := hβ.2.trans (min_le_right _ _)
      have hpow : (1 / ((k : ℝ) + 1)) ^ (2 * η) ≤ ρ ^ (2 * η) :=
        Real.rpow_le_rpow (by positivity) hρk (by positivity)
      have hc : 0 ≤ σ * (1 - η) := mul_nonneg hσ.1.le hη1.le
      have := mul_le_mul_of_nonneg_left hpow hc
      simp only [βk] at hk
      nlinarith only [hk, this]
    have hmassβ : (Xi.slicingChargeMeasure (y i) α β univ).toReal ≤ mstar :=
      (ENNReal.toReal_le_of_le_ofReal (originalSlicingChargeMassBound_nonneg _ _ _)
        (hfin β hβ0).2).trans (hβstarM β ⟨hβ0, hβ.2.trans (min_le_left _ _)⟩)
    obtain ⟨R, hR0, hRle, htop, hadm, hpos, hbox⟩ := hR2 E hdim Xi (htime i)
      ⟨hδpos i, hi512⟩ hiη (ha i) (hJ i) (hN i) (hst i) (y i) (hy i)
      ⟨ht.1.le, ht.2.le⟩ hρ hβ0 w.1 hpot heq Aρ hAn hAd hAo hp1 hp2 hbr h2β hmassβ
    refine ⟨R, hR0, hRle, htop, hadm, ?_, ?_⟩
    · rw [hμβ β hβ0]; exact hpos
    · rw [hμβ β hβ0]; exact hbox
  case hmass =>
    intro β hβ
    rw [hμβ β hβ.1]
    exact (hfin β hβ.1).2
  exact hmain

end RicciFlow.Bamler.Structure
