/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173Statement
import RicciFlow.Bamler.Structure.BadCenterChargeUnconditional
import RicciFlow.Bamler.Structure.SelectedFiberSliceOscillation

/-! # Proposition 17.3 over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` in the subsection "Proof of the main proposition"
(lines ~7300–7346), with `Lem_curv_bound_slice` (line 6981), the Slicing Theorem
`Prop_Slicing` (line 6425) and `Lem_improve_rrm_10` (line 7078).

The contradiction is assembled here:

1. failure of the unit statement gives actual counterexample rows with
   tolerances tending to zero (proved below);
2. the rows are moved to pole time `0` with regular kernel slabs
   (child `TwoSplitInteriorPoleNormalizationStatement`);
3. transverse disks of the two coordinates exist on a tail
   (child `TwoSplitTransverseDiskStatement`);
4. for stopping parameters below any prescribed positive ceiling, the projected
   failures of the stopping test vanish (proved below, from the proved endpoint
   and charged-radius statements), so the proved selector gives one regular
   two-scalar fiber per row passing the stopping test;
5. the slice charts (`SelectedFiberSliceChartStatement`, open) give the potential
   oscillation on those fibers;
6. point picking and the factor-ten improvement give a positive curvature-radius
   floor on each potential sublevel of the fibers (child
   `SelectedFiberFactorTenStatement`);
7. the floor, the vanishing pole radius and the cone-limit argument are
   contradictory (child `SelectedFiberConeLinkStatement`).

The ceiling in step 4 is necessary: the proved selector
`exists_common_actual_closed_row_regular_fibers_passing_stopping_test` returns
opaque stopping parameters, while `Cl_rprime_A` needs the stopping constant `ε'`
small in terms of the entropy budget and the target tolerance.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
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

/-! ## Counterexample rows -/

/-- One genuine bad row for Proposition 17.3 at unit scale: two strong coordinates,
staticity and selfsimilarity at the tolerance, and radius below the tolerance. -/
structure UnitTwoSplitStaticSelfsimilarCounterexample (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) where
  /-- The actual positive tolerance. -/
  tolerance : ℝ
  /-- Tolerance is positive. -/
  positive : 0 < tolerance
  /-- The time windows are physical. -/
  small : tolerance < 1
  /-- The actual closed source. -/
  source : ClosedUnitRicciSource.{u} E
  /-- The supplied kernel slab includes the splitting window. -/
  kernel_start_before : source.kernelStart ≤ splittingStart source.time tolerance 1
  /-- The entropy budget. -/
  entropy_lower : -A ≤ source.entropy
  /-- Two strong coordinates. -/
  split : source.twoSplit tolerance
  /-- Staticity on the same row. -/
  static : source.almostStatic tolerance
  /-- Selfsimilarity on the same row. -/
  selfsimilar : source.almostSelfsimilar tolerance
  /-- Failure of the radius lower bound. -/
  bad_radius : source.radius < ENNReal.ofReal tolerance

/-- Failure of the unit statement produces counterexamples at strictly decreasing
tolerances tending to zero. -/
theorem exists_twoSplitStaticSelfsimilar_counterexample_sequence {A : ℝ}
    (hfail : ¬ UnitTwoSplitStaticSelfsimilarRadiusBound.{u} E A) :
    ∃ X : ℕ → UnitTwoSplitStaticSelfsimilarCounterexample.{u} E A,
      StrictAnti (fun i => (X i).tolerance) ∧
      Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) := by
  classical
  have hpick (b : ℝ) (hb : 0 < b) :
      ∃ X : UnitTwoSplitStaticSelfsimilarCounterexample.{u} E A, X.tolerance ≤ b := by
    by_contra hnone
    apply hfail
    refine ⟨min b (1 / 2), lt_min hb (by norm_num), ?_⟩
    intro η hη X ha hN hs ht hss
    by_contra hr
    apply hnone
    refine ⟨⟨η, hη.1, (hη.2.trans (min_le_right _ _)).trans_lt (by norm_num),
      X, ha, hN, hs, ht, hss, lt_of_not_ge hr⟩, ?_⟩
    exact hη.2.trans (min_le_left _ _)
  let pick (b : ℝ) (hb : 0 < b) := (hpick b hb).choose
  have hpick_le (b : ℝ) (hb : 0 < b) : (pick b hb).tolerance ≤ b :=
    (hpick b hb).choose_spec
  let X : ℕ → UnitTwoSplitStaticSelfsimilarCounterexample.{u} E A :=
    Nat.rec (pick (1 / 2) (by norm_num)) (fun i prev =>
      pick (min (prev.tolerance / 2) (1 / ((i : ℝ) + 3)))
        (lt_min (by linarith only [prev.positive]) (by positivity)))
  have hstep (i : ℕ) : (X (i + 1)).tolerance ≤
      min ((X i).tolerance / 2) (1 / ((i : ℝ) + 3)) := by
    exact hpick_le _ (lt_min (by linarith only [(X i).positive]) (by positivity))
  have hanti : StrictAnti (fun i => (X i).tolerance) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have hle := (hstep i).trans (min_le_left _ _)
    linarith only [hle, (X i).positive]
  have hbound (i : ℕ) : (X i).tolerance ≤ 1 / ((i : ℝ) + 2) := by
    cases i with
    | zero =>
      simpa only [X, Nat.rec_zero, Nat.cast_zero, zero_add] using
        hpick_le (1 / 2) (by norm_num)
    | succ i =>
      convert (hstep i).trans (min_le_right _ _) using 1
      norm_num [Nat.cast_add]
      ring
  have hlimit : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i => (X i).positive.le) hbound
  exact ⟨X, hanti, hlimit⟩

/-- Normalized rows: pole time `0`, regular kernel slab, one entropy budget, two
strong coordinates, staticity and selfsimilarity at tolerances tending to zero.
These are exactly the row inputs of the proved fiber selector. -/
structure NormalizedTwoSplitRows (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) : Prop where
  time_eq : ∀ i, (X i).time = 0
  tolerance_pos : ∀ i, 0 < δ i
  tolerance_tendsto : Tendsto δ atTop (𝓝 0)
  tolerance_le : ∀ i, δ i ≤ 1 / 4
  kernel_start : ∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1
  regular : ∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular
  entropy : ∀ i, -A ≤ (X i).entropy
  split : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
    0 (δ i) 1 (X i).data.basepoint (y i)
  selfsimilar : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel
    0 (δ i) 1 (X i).data.basepoint
  static : ∀ i, (X i).almostStatic (δ i)

/-- Normalized rows remain normalized along a tail. -/
theorem NormalizedTwoSplitRows.shift {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}
    (h : NormalizedTwoSplitRows A X δ y) (N : ℕ) :
    NormalizedTwoSplitRows A (fun i => X (i + N)) (fun i => δ (i + N))
      (fun i => y (i + N)) :=
  ⟨fun _ => h.time_eq _, fun _ => h.tolerance_pos _,
    h.tolerance_tendsto.comp (tendsto_add_atTop_nat N), fun _ => h.tolerance_le _,
    fun _ => h.kernel_start _, fun _ => h.regular _, fun _ => h.entropy _,
    fun _ => h.split _, fun _ => h.selfsimilar _, fun _ => h.static _⟩

/-! ## Stopping parameters below a prescribed ceiling -/

/-- For each integer cutoff and every positive ceiling `s`, stopping parameters
`σ ≤ s` make the projected failures of the stopping test vanish along the rows.
Same proof as `exists_stopping_test_projected_bad_tendsto_zero`, using that the
proved endpoint statement allows every `σ` below its threshold. -/
theorem exists_small_stopping_test_projected_bad_tendsto_zero
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (m : ℕ) (s : ℝ) (hs : 0 < s) :
    ∃ σ rmin : ℝ, σ ∈ Ioc (0 : ℝ) s ∧ σ ∈ Ioc (0 : ℝ) (1 / 2) ∧
    rmin ∈ Ioc (0 : ℝ) (1 / 10) ∧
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
  obtain ⟨η₀, hη₀, hη₀20, hE⟩ := originalStoppingPairEndpoint.{u, uE} A (m : ℝ)
  obtain ⟨η₁, hη₁, hR⟩ := chargedRadiusAtStopStatement.{u, uE}
  set η := min η₀ η₁ with hηdef
  have hη : 0 < η := lt_min hη₀ hη₁
  have hη20 : η ≤ 1 / 20 := (min_le_left _ _).trans hη₀20
  obtain ⟨σ₀, hσ₀, hE2⟩ := hE η ⟨hη, min_le_left _ _⟩
  obtain ⟨σ, hσ, hσs, hσσ₀⟩ : ∃ σ : ℝ, σ ∈ Ioc (0 : ℝ) (1 / 2) ∧ σ ≤ s ∧ σ ≤ σ₀ :=
    ⟨min σ₀ s, ⟨lt_min hσ₀.1 hs, (min_le_left _ _).trans hσ₀.2⟩, min_le_right _ _,
      min_le_left _ _⟩
  obtain ⟨rmin, hrmin, δ₀, hδ₀, -, hE3⟩ := hE2 σ ⟨hσ.1, hσσ₀⟩
  set α : ℝ := 1 / 60000 with hαdef
  have hα : α ∈ Ioc (0 : ℝ) (1 / 30720) := by rw [hαdef]; constructor <;> norm_num
  obtain ⟨K, Rmax, -, mstar, hmstar, hR2⟩ :=
    hR η ⟨hη, min_le_right _ _⟩ A (m : ℝ) σ α hσ hα
  refine ⟨σ, rmin, ⟨hσ.1, hσs⟩, hσ, hrmin, ?_⟩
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

/-! ## The slice-chart oscillation, as a statement -/

/-- The conclusion of `selected_fiber_potential_oscillation_of_slice_charts`
(`Prop_Slicing_c`, display `eq_ef4_ef4_diff`) for entropy budget `A`, as a
statement. It is proved below from `SelectedFiberSliceChartStatement`. -/
def SelectedFiberOscillationBound (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) : Prop :=
    ∃ a P Q η₀ : ℝ, a ∈ Ioc (0 : ℝ) (1 / 20) ∧ 0 ≤ P ∧ 0 < Q ∧ 0 < η₀ ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
      (δ : ℝ) (y : Fin 2 → ℝ → X.data.M → ℝ),
    X.time = 0 → X.kernelStart ≤ -2 → Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    let g := fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e
    let w := fun t x => ENNReal.ofReal
      (normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2 *
        Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x))
    let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
    ∀ z : RegularTimeTwoScalarFiber (n := 2) g (y 0) (y 1) w 0
      (((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2),
    let θ := kernelPotential X.data.S.base.metric X.kernel z.time 0 X.data.basepoint
    ∀ (q : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second})
      (η s : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
    η ∈ Ioc (0 : ℝ) η₀ → s ∈ Ioc (0 : ℝ) (1 / 10) →
    X.kernelStart ≤ splittingStart z.time η s →
    splittingStart 0 δ 1 ≤ splittingStart z.time η s →
    z.time + s ^ 2 ≤ splittingEnd 0 δ 1 →
    ENNReal.ofReal s ≤ DifferentialGeometry.PDE.RicciFlow.curvatureRadius X.data.S q.1.1 z.time →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart z.time η s)
      z.time q.1.1 →
    0 < B.det →
    IsStrongSplittingMap X.data.S.base.metric X.kernel z.time η s q.1.1
      (splittingLinearAction B (poleShiftedCoordinates y z.time q.1.1)) →
    let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
    let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
    let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : X.data.M // y 0 z.time x = z.first} => y 1 z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    ∀ p : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second},
      riemannianEDistOf gFiber q p < ENNReal.ofReal (s / 10) →
      |Real.exp (-θ p.1.1 / 4) - Real.exp (-θ q.1.1 / 4)| ≤
        ((Nat.floor (1 / (10 * a)) + 1 : ℕ) : ℝ) *
          RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant *
            (a * s) ^ (1 / 2 : ℝ) *
              (P ^ 2 * Q * ((1 / 256 : ℝ) * (2 / B.det) *
                (((2 * (C + 1) + 2 : ℝ≥0) : ℝ)))) ^ (1 / 4 : ℝ)

/-- The slice charts give the oscillation bound at every entropy budget. -/
theorem selectedFiberOscillationBound_of_slice_charts
    (hChart : SelectedFiberSliceChartStatement.{u, uE}) (hdim : Module.finrank ℝ E = 4)
    (A : ℝ) : SelectedFiberOscillationBound.{u} E A :=
  ClosedUnitRicciSource.selected_fiber_potential_oscillation_of_slice_charts hChart hdim A

/-! ## Children -/

/-- **Child (normalization).** Bamler III, proof of `Prop_eps_reg_codim_4_weaker`
("without loss of generality `r = 1` and `t_0 = 0`"), in the actual-row form of
`exists_regular_counterexample_sequence_of_unit_bound_failure`: a sequence of
two-split static selfsimilar counterexamples with tolerances tending to zero is
replaced by normalized rows on the same original solutions (pole time `0`,
regular kernel slab, budget `A + 1`), two strong coordinates, staticity and
selfsimilarity at new tolerances tending to zero, and radius below the new
tolerance. The one-split analogue is proved; the two-split and selfsimilar
transfer is not. -/
def TwoSplitInteriorPoleNormalizationStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (A : ℝ) (Z : ℕ → UnitTwoSplitStaticSelfsimilarCounterexample.{u} E A),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∃ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
      (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
      NormalizedTwoSplitRows (A + 1) X δ y ∧ ∀ i, (X i).radius < ENNReal.ofReal (δ i)

/-- **Child (transverse disks).** Bamler III, proof of `Prop_Slicing` (choice of a
regular value `(a, t') ∈ [-1,1]^{n-2} × [-2,-1]` with nonempty fiber), in the form
consumed by the proved selector: on a tail of normalized rows there are maps of the
closed radius-three disk, for every `t ∈ [-2,-1]`, on which the two coordinates
are `1/4`-close to the identity in `C¹`, centered within `1/4`, with potential at
most one fixed `F₀`. See the project notes,
"Selection from the quantitative slicing proof" (smooth convergence to the
projection on a common tail). -/
def TwoSplitTransverseDiskStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∃ F₀ : ℝ, ∀ᶠ i in atTop, ∃ Ψ : ℝ → EuclideanSpace ℝ (Fin 2) → (X i).data.M,
    (∀ t ∈ Icc (-2 : ℝ) (-1), ∀ z ∈ Metric.closedBall 0 3,
      DifferentiableAt ℝ (fun z => WithLp.toLp 2 (fun j => y i j t (Ψ t z))) z) ∧
    (∀ t ∈ Icc (-2 : ℝ) (-1), ∀ z ∈ Metric.closedBall 0 3,
      ‖fderiv ℝ (fun z => WithLp.toLp 2 (fun j => y i j t (Ψ t z))) z -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 4) ∧
    (∀ t ∈ Icc (-2 : ℝ) (-1), ‖WithLp.toLp 2 (fun j => y i j t (Ψ t 0))‖ ≤ 1 / 4) ∧
    (∀ t ∈ Icc (-2 : ℝ) (-1), ∀ z ∈ Metric.closedBall 0 3,
      kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint
        (Ψ t z) ≤ F₀)

/-- **Child (point picking and factor ten).** Bamler III, `Lem_curv_bound_slice`
(line 6981) on the selected fibers: `Cl_Y_prime_F`, `Cl_rprime_A` (passing the
stopping test gives the strong splitting and staticity at the fiber point at all
scales `≤ 1/10`, which needs the stopping constant `ε'` small, hence the ceiling
`σbar`), `Cl_r_pp_point_picking` (with the oscillation `Prop_Slicing_c`, supplied
here as `SelectedFiberOscillationBound`), and `Lem_improve_rrm_10` (line 7078).
For normalized rows and regular two-scalar fibers of the selector's type that pass
the stopping test with parameters below the ceiling, each potential sublevel of the
fibers has a positive curvature-radius floor on late rows. See
the project notes, "Selecting a low-radius point on
the fiber" and "From the picked point to the tenfold radius". -/
def SelectedFiberFactorTenStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → (∀ A' : ℝ, SelectedFiberOscillationBound.{u} E A') →
  ∀ A : ℝ, ∃ σbar : ℕ → ℝ, (∀ m, 0 < σbar m) ∧
  ∀ σ rmin : ℕ → ℝ, (∀ m, σ m ∈ Ioc (0 : ℝ) (σbar m) ∧ rmin m ∈ Ioc (0 : ℝ) (1 / 10)) →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∀ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
    let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
    let w := fun i t x => ENNReal.ofReal
      (normGradSqFun ((X i).data.S.base.metric t)
        (kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint) x ^ 2 *
        Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
          (X i).data.basepoint x))
    let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
    ∀ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
        (((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2),
    (∀ F : ℝ, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
        kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
          (X i).data.basepoint x ≤ F →
        noStrictStoppingFailure (X i) (y i) (σ (max 1 (Nat.ceil F)))
          (rmin (max 1 (Nat.ceil F))) (z i).time x) →
    ∀ F : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
        kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
          (X i).data.basepoint x ≤ F →
        ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x (z i).time

/-- **Child (cone link).** Bamler III, proof of `Prop_eps_reg_codim_4_weaker`,
subsection "Proof of the main proposition" (displays `eq_q_i_f_i_y_i_j_codim_3`,
`eq_RR_RRp_R_n_2`, `eq_volN_codim_4`): vanishing pole radii give `W_∞ < 0`
(Bamler I entropy ε-regularity); the limit is a flat cone over a link of length
`2π e^{W_∞}` times `ℝ²`; a positive curvature-radius floor on every potential
sublevel of the selected fibers makes the limit fiber complete, so every link
component has length `2π`, i.e. `W_∞ ≥ 0`. -/
def SelectedFiberConeLinkStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  Tendsto (fun i => (X i).radius) atTop (𝓝 0) →
  ∀ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
    let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
    let w := fun i t x => ENNReal.ofReal
      (normGradSqFun ((X i).data.S.base.metric t)
        (kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint) x ^ 2 *
        Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
          (X i).data.basepoint x))
    let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
    ∀ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
        (((2 * (C + 1) : ℝ≥0) : ℝ≥0∞) + 2),
    (∀ F : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
        kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
          (X i).data.basepoint x ≤ F →
        ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x (z i).time) →
    False

/-! ## Assembly -/

/-- **Proposition 17.3 over its children.** The open inputs are the four named
children above and the open slice-chart statement. -/
theorem prop173_of_children
    (hNorm : TwoSplitInteriorPoleNormalizationStatement.{u} E)
    (hDisk : TwoSplitTransverseDiskStatement.{u} E)
    (hChart : SelectedFiberSliceChartStatement.{u, uE})
    (hTen : SelectedFiberFactorTenStatement.{u} E)
    (hCone : SelectedFiberConeLinkStatement.{u} E) :
    Prop173Statement.{u} E := by
  intro hdim A
  by_contra hfail
  obtain ⟨Z, -, hZlim⟩ := exists_twoSplitStaticSelfsimilar_counterexample_sequence hfail
  obtain ⟨X₀, δ₀, y₀, hrows₀, hbad₀⟩ := hNorm A Z hZlim
  obtain ⟨F₀, hΨev⟩ := hDisk hdim (A + 1) X₀ δ₀ y₀ hrows₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp hΨev
  set X : ℕ → ClosedUnitRicciSource.{u} E := fun i => X₀ (i + N) with hXdef
  set δ : ℕ → ℝ := fun i => δ₀ (i + N) with hδdef
  set y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ := fun i => y₀ (i + N) with hydef
  have hrows : NormalizedTwoSplitRows (A + 1) X δ y := hrows₀.shift N
  have hrad : Tendsto (fun i => (X i).radius) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i => ENNReal.ofReal (δ i)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrows.tolerance_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => bot_le) (fun i => (hbad₀ (i + N)).le)
  choose Ψ hΨd hΨD hΨc hΨp using fun i => hN (i + N) (Nat.le_add_left N i)
  obtain ⟨σbar, hσbar, hfloor⟩ :=
    hTen hdim (fun A' => selectedFiberOscillationBound_of_slice_charts hChart hdim A') (A + 1)
  choose σ rmin hσs hσ hrmin hrow using
    fun m => exists_small_stopping_test_projected_bad_tendsto_zero hdim (A + 1) m
      (σbar m) (hσbar m)
  obtain ⟨e, z, -, hzP⟩ := exists_common_actual_closed_row_regular_fibers_of_projected_bad_outer
    hdim X δ y hrows.time_eq hrows.tolerance_le hrows.kernel_start hrows.regular hrows.split
    hrows.selfsimilar hrows.static Ψ F₀ hΨd hΨD hΨc hΨp
    (fun i m t x => noStrictStoppingFailure (X i) (y i) (σ m) (rmin m) t x)
    (fun m => hrow m X δ y hrows.time_eq hrows.tolerance_pos hrows.tolerance_tendsto
      (fun i => by rw [hrows.time_eq i]; exact hrows.kernel_start i)
      (fun i => by rw [hrows.time_eq i]; exact hrows.regular i) hrows.entropy hrows.static
      hrows.split)
  exact hCone hdim (A + 1) X δ y hrows hrad e z
    (hfloor σ rmin (fun m => ⟨hσs m, hrmin m⟩) X δ y hrows e z hzP)

end RicciFlow.Bamler.Structure
