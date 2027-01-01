/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FactorTen
import RicciFlow.Bamler.Structure.Prop173PassingPoint
import RicciFlow.Bamler.Structure.Prop173Normalization
import RicciFlow.Bamler.Structure.Prop173ConeLink
import RicciFlow.Bamler.Structure.Prop173ConeFiberPoints
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelector
import RicciFlow.Bamler.Structure.StrongSplittingPushforwardMass

/-! # Proposition 17.3 from the attained-area selector

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` (~7300–7346). A second assembly of
`prop173_of_children` in which the transverse-disk child is replaced by the
attained-area route:

1. the proved central mass `NormalizedTwoSplitRows.exists_shift_square_sublevel_mass`
   feeds `ClosedRowAttainedAreaOfKernelMassStatement` (open), giving a uniform
   attained area `κ > 0` on a tail;
2. the proved area selector
   `exists_common_actual_closed_row_regular_fibers_of_projected_bad_outer_of_area`,
   with the stopping parameters below the factor-ten ceiling
   (`exists_small_stopping_test_projected_bad_tendsto_zero`), gives one regular
   two-scalar fiber per row, with energy bound `2(C+1)/κ + 2`.

Two shape mismatches with the frozen statements are resolved here.

* `ClosedRowAttainedAreaSelectorStatement` returns opaque stopping parameters
  `σ m ∈ (0, 1/2]`, while `SelectedFiberFactorTenStatement` needs `σ m ≤ σbar m`.
  The selector is therefore used in its projected-bad form, with the ceiling.
* The selected fibers have energy bound `2(C+1)/κ + 2`, while
  `SelectedFiberOscillationBound`, `SelectedFiberFactorTenStatement` and
  `SelectedFiberConeLinkStatement` are frozen at `2(C+1) + 2`; since `κ` is opaque
  (and may be `< 1`) these do not apply. The statements are restated here for an
  arbitrary energy bound `K + 2` and reproved from the same children: the slice
  oscillation, the factor-ten floor (proof of `selectedFiberFactorTen_of_children`
  with `2(C+1)` replaced by `K`), and the cone-link contradiction (which does not
  use the energy).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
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

/-! ## The oscillation at an arbitrary energy bound -/

/-- `SelectedFiberOscillationBound` for fibers of energy bound `K + 2`. -/
def SelectedFiberOscillationBoundAt (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) (K : ℝ≥0) : Prop :=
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
    ∀ z : RegularTimeTwoScalarFiber (n := 2) g (y 0) (y 1) w 0 ((K : ℝ≥0∞) + 2),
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
              (P ^ 2 * Q * ((1 / 256 : ℝ) * (2 / B.det) * (((K + 2 : ℝ≥0) : ℝ)))) ^ (1 / 4 : ℝ)

/-- The slice charts give the oscillation at every entropy budget and energy bound
(`ClosedUnitRicciSource.selected_fiber_potential_oscillation_of_slice_charts`
with `2(C+1)` replaced by `K`). -/
theorem selectedFiberOscillationBoundAt_of_slice_charts
    (hChart : SelectedFiberSliceChartStatement.{u, uE}) (hdim : Module.finrank ℝ E = 4)
    (A : ℝ) (K : ℝ≥0) : SelectedFiberOscillationBoundAt.{u} E A K := by
  obtain ⟨a, P, Q, ha, hP, hQ, η₀, hη₀, hC⟩ := hChart A
  refine ⟨a, P, Q, η₀, ha, hP, hQ, hη₀, ?_⟩
  intro X e δ y htime hstart hJ hy g w z θ q η s B hη hs hk h1 h2 hR hN hB hBy
  have hcover := hC E hdim X e δ y w _ htime hJ hy z q η s B hη hs hk h1 h2 hR hN hB hBy
  have ht : z.time ∈ Ioo (-2 : ℝ) (-1) := by
    simpa only [zero_sub] using z.time_mem
  have hθold : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ θ :=
    kernelPotential_contMDiff X.isKernel (by linarith only [hstart, ht.1])
      (by linarith only [ht.2]) (by simp only [htime, le_refl]) X.data.basepoint
  have hθ : ContMDiff ((𝓘(ℝ, E)).transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) ∞ θ :=
    e.contMDiff_transContinuousLinearEquiv_left.mpr hθold
  have hw : ∀ x, w z.time x = ENNReal.ofReal
      (normGradSqFun (g z.time) θ x ^ 2 * Real.exp (-θ x)) := by
    intro x
    dsimp only [g, w, θ]
    rw [normGradSqFun_transContinuousLinearEquiv _ e _ x
      (hθold.mdifferentiableAt (by simp))]
  have hL : (K : ℝ≥0∞) + 2 ≤ ENNReal.ofReal (((K + 2 : ℝ≥0) : ℝ)) := by
    simp only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_add, ENNReal.coe_ofNat, le_refl]
  have hosc := z.intrinsicCutoffOscillationBound hθ hw (NNReal.coe_nonneg (K + 2)) hL
  exact hosc.of_chartCover q ha.1 hs.1 hP hQ (by positivity) hcover

/-! ## The factor-ten floor at an arbitrary energy bound -/

/-- `SelectedFiberFactorTenStatement` for fibers of energy bound `K + 2`. -/
def SelectedFiberFactorTenAtStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → ∀ K : ℝ≥0, (∀ A' : ℝ, SelectedFiberOscillationBoundAt.{u} E A' K) →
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
    ∀ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
        ((K : ℝ≥0∞) + 2),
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

private theorem area_slice_oscillation_quarter_le {K0 a X0 L' d h : ℝ} (hK0 : 0 ≤ K0)
    (ha : 0 < a) (hX0 : 0 ≤ X0) (hL' : 0 ≤ L') (hd : 1 / 2 ≤ d) (hh : 0 < h) (h1 : h ≤ 1) :
    K0 * (a * h) ^ (1 / 2 : ℝ) * (X0 * ((1 / 256 : ℝ) * (2 / d) * L')) ^ (1 / 4 : ℝ) ≤
      (K0 * a ^ (1 / 2 : ℝ) * (X0 * ((1 / 256 : ℝ) * 4 * L')) ^ (1 / 4 : ℝ)) *
        h ^ (1 / 4 : ℝ) := by
  have hd0 : 0 < d := by linarith only [hd]
  have h2d : 2 / d ≤ 4 := by
    rw [div_le_iff₀ hd0]
    linarith only [hd]
  have hbase : X0 * ((1 / 256 : ℝ) * (2 / d) * L') ≤ X0 * ((1 / 256 : ℝ) * 4 * L') := by
    apply mul_le_mul_of_nonneg_left _ hX0
    apply mul_le_mul_of_nonneg_right _ hL'
    linarith only [h2d]
  have hbase0 : 0 ≤ X0 * ((1 / 256 : ℝ) * (2 / d) * L') := by positivity
  have hq := Real.rpow_le_rpow hbase0 hbase (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hpow : h ^ (1 / 2 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by norm_num)
  rw [Real.mul_rpow ha.le hh.le]
  have hA : 0 ≤ K0 * a ^ (1 / 2 : ℝ) := mul_nonneg hK0 (Real.rpow_nonneg ha.le _)
  have hP1 : 0 ≤ h ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh.le _
  have hP2 : 0 ≤ (X0 * ((1 / 256 : ℝ) * (2 / d) * L')) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg hbase0 _
  calc K0 * (a ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) *
        (X0 * ((1 / 256 : ℝ) * (2 / d) * L')) ^ (1 / 4 : ℝ)
      = (K0 * a ^ (1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ) *
        (X0 * ((1 / 256 : ℝ) * (2 / d) * L')) ^ (1 / 4 : ℝ) := by ring
    _ ≤ (K0 * a ^ (1 / 2 : ℝ)) * h ^ (1 / 4 : ℝ) *
        (X0 * ((1 / 256 : ℝ) * 4 * L')) ^ (1 / 4 : ℝ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hA) hq hP2
      exact mul_nonneg hA (Real.rpow_nonneg hh.le _)
    _ = _ := by ring

/-- A point with `e^{-F/4}/2 < e^{-f/4}` has `f < F + 3`. -/
private theorem area_lt_add_three_of_half_exp_lt {F f : ℝ}
    (h : Real.exp (-F / 4) / 2 < Real.exp (-f / 4)) : f < F + 3 := by
  have h1 : Real.exp (-F / 4) / 2 = Real.exp (-F / 4 - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log two_pos]
  rw [h1] at h
  have h2 := Real.exp_lt_exp.mp h
  have h3 := Real.log_two_lt_d9
  linarith only [h2, h3]

/-- `selectedFiberFactorTen_of_children` at an arbitrary energy bound `K + 2`: the
proof is the same, with `2(C+1)` replaced by `K`. -/
theorem selectedFiberFactorTenAt_of_children
    (hYc : PotentialSublevelEntropyFloorStatement.{u} E)
    (hLow : UnitSlicePotentialLowerStatement.{u} E)
    (hPass : PassingPointSplittingStaticStatement.{u} E)
    (hTen : FactorTenImprovementStatement.{u} E) :
    SelectedFiberFactorTenAtStatement.{u} E := by
  intro hdim K hOsc A
  choose Yf hYf using hYc hdim A
  choose Df εf hDf hεf _hεf hTenf using hTen hdim
  have hOsc' := fun A' => hOsc A'
  unfold SelectedFiberOscillationBoundAt at hOsc'
  choose oa oP oQ oη ha hP hQ hη hOscf using hOsc'
  let Ym : ℕ → ℝ := fun m => Yf (m : ℝ)
  let εm : ℕ → ℝ := fun m => min (min (εf (Ym m)) (oη (Ym m))) (1 / 4)
  have hεm : ∀ m, εm m ∈ Ioc (0 : ℝ) (1 / 4) := fun m =>
    ⟨lt_min (lt_min (hεf _) (hη _)) (by norm_num), min_le_right _ _⟩
  choose σb hσb hPassf using fun m : ℕ => hPass hdim A (m : ℝ) (εm m) (hεm m)
  refine ⟨σb, hσb, ?_⟩
  intro σ rmin hσr X δ y hrows e g4 w z hpass F
  obtain ⟨B0, hB0⟩ := hLow hdim A
  -- the cutoff index and the constants it fixes
  let m : ℕ := max 1 (Nat.ceil (F + 3))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmF : F + 3 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  let ε := εm m
  have hε : ε ∈ Ioc (0 : ℝ) (1 / 4) := hεm m
  let Y := Ym m
  have hεη : ε ≤ oη Y := (min_le_left _ _).trans (min_le_right _ _)
  have hεf' : ε ≤ εf Y := (min_le_left _ _).trans (min_le_left _ _)
  let Dt := Df Y
  let L' : ℝ := (((K + 2 : ℝ≥0) : ℝ))
  have hL' : 0 ≤ L' := NNReal.coe_nonneg _
  let K0 : ℝ := ((Nat.floor (1 / (10 * oa Y)) + 1 : ℕ) : ℝ) *
    RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant
  have hK0 : 0 ≤ K0 :=
    mul_nonneg (Nat.cast_nonneg _)
      RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant_nonneg
  let C1 : ℝ := K0 * (oa Y) ^ (1 / 2 : ℝ) *
    (oP Y ^ 2 * oQ Y * ((1 / 256 : ℝ) * 4 * L')) ^ (1 / 4 : ℝ)
  let hs : ℝ := min (1 / 20) (Real.sqrt (ε / 10))
  have hhs : 0 < hs := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith only [hε.1]))
  let Bu : ℝ := Real.exp (B0 / 4)
  let Cosc : ℝ := max C1 (2 * Bu / hs ^ (1 / 4 : ℝ))
  have hCosc : 0 ≤ Cosc := le_max_of_le_right (by positivity)
  let thr := potentialRadiusPointPickingThreshold Cosc F Dt
  have hthr := potentialRadiusPointPickingThreshold_mem hCosc F Dt
  refine ⟨min thr hs, lt_min hthr.1 hhs, ?_⟩
  have hpassm := hpass (m : ℝ)
  simp only [Nat.ceil_natCast, max_eq_right hm1] at hpassm
  filter_upwards [hpassm, hPassf m (σ m) (hσr m).1 (rmin m) (hσr m).2 X δ y hrows]
    with i hpi hAi
  intro x hx1 hx2 hxF
  by_contra hlt
  rw [not_le] at hlt
  -- facts about the row
  have htime := hrows.time_eq i
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have hinv : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hδ4]
  have hst0 : splittingStart 0 (δ i) 1 ≤ -4 := by
    simp only [splittingStart, one_pow, mul_one, zero_sub]
    linarith only [hinv]
  have hend0 : -(1 / 4 : ℝ) ≤ splittingEnd 0 (δ i) 1 := by
    simp only [splittingEnd, one_pow, mul_one, zero_sub]
    linarith only [hδ4]
  have hks : (X i).kernelStart ≤ -4 := (hrows.kernel_start i).trans hst0
  have hJ := hrows.regular i
  have hK : IsEvolvingHeatKernel (X i).data.S.base.metric (X i).kernelStart 0 (X i).kernel := by
    have hh := (X i).isKernel
    rwa [htime] at hh
  have ht : (z i).time ∈ Ioo ((0 : ℝ) - 2) (0 - 1) := (z i).time_mem
  have htIcc : (z i).time ∈ Icc (-2 : ℝ) (-1) :=
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have htJ : (z i).time ∈ (X i).domain.carrier :=
    (X i).domain.regular_subset (hJ ⟨by linarith only [hks, ht.1], by linarith only [ht.2]⟩)
  have hpot_le (x' : (X i).data.M) (hu : Real.exp (-F / 4) / 2 < Real.exp
      (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
        (X i).data.basepoint x' / 4)) :
      kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
        (X i).data.basepoint x' ≤ (m : ℝ) := by
    have hh := area_lt_add_three_of_half_exp_lt hu
    linarith only [hh, hmF]
  -- the fiber with its intrinsic metric
  let _ := regularLevelChartedSpace (z i).firstSmooth (z i).first (z i).firstRegular
  let _ := regularLevelIsManifold (z i).firstSmooth (z i).first (z i).firstRegular
  let gL := regularLevelMetric (g4 i (z i).time) (z i).firstSmooth (z i).first
    (z i).firstRegular
  let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      (fun x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} =>
        y i 1 (z i).time x.1) :=
    (z i).secondSmooth.comp
      (contMDiff_regularLevelInclusion (z i).firstSmooth (z i).first (z i).firstRegular)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
      {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
        y i 1 (z i).time x.1 = (z i).second} :=
    regularLevelChartedSpace hhL (z i).second (z i).secondRegular
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
        y i 1 (z i).time x.1 = (z i).second} :=
    regularLevelIsManifold hhL (z i).second (z i).secondRegular
  let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
        y i 1 (z i).time x.1 = (z i).second} :=
    regularLevelMetric gL hhL (z i).second (z i).secondRegular
  have : CompactSpace {x : (X i).data.M // y i 0 (z i).time x = (z i).first} :=
    isCompact_iff_compactSpace.mp
      (isClosed_eq (z i).firstSmooth.continuous continuous_const).isCompact
  have : CompactSpace {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
      y i 1 (z i).time x.1 = (z i).second} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hhL.continuous continuous_const).isCompact
  -- the quarter-power oscillation on the fiber (`Prop_Slicing_c` and the potential bound)
  have hosc : ∀ zz zz' : {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
        y i 1 (z i).time x.1 = (z i).second}, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
      h ≤ (curvatureRadius (X i).data.S zz.1.1 (z i).time).toReal →
      Real.exp (-F / 4) / 2 < Real.exp (-kernelPotential (X i).data.S.base.metric
        (X i).kernel (z i).time 0 (X i).data.basepoint zz.1.1 / 4) →
      riemannianEDistOf gFiber zz zz' < ENNReal.ofReal (h / 10) →
      |Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
          (X i).data.basepoint zz.1.1 / 4) -
        Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
          (X i).data.basepoint zz'.1.1 / 4)| ≤ Cosc * h ^ (1 / 4 : ℝ) := by
    intro zz zz' h hh hhr hu hd
    have hfm := hpot_le zz.1.1 hu
    by_cases hsmall : h ≤ hs
    · obtain ⟨B, hBdet, hBs, -⟩ := hAi (z i).time htIcc zz.1.1 hfm
        (hpi zz.1.1 zz.1.2 zz.2 hfm) h hh
      have hh20 : h ≤ 1 / 20 := hsmall.trans (min_le_left _ _)
      have hh2 : h ^ 2 ≤ ε / 10 := by
        have hsq : h ≤ Real.sqrt (ε / 10) := hsmall.trans (min_le_right _ _)
        exact (Real.le_sqrt hh.1.le (by linarith only [hε.1])).mp hsq
      have hage : ε⁻¹ * h ^ 2 ≤ 1 / 10 := by
        rw [inv_mul_le_iff₀ hε.1]
        linarith only [hh2]
      have hstart : -4 ≤ splittingStart (z i).time ε h := by
        simp only [splittingStart]
        linarith only [hage, ht.1]
      have hO := hOscf Y (X i) e (δ i) (y i) htime (by linarith only [hks]) hJ
        (hrows.split i) (z i) zz ε h B ⟨hε.1, hεη⟩ hh (hks.trans hstart)
        (hst0.trans hstart)
        (by nlinarith only [ht.2, hend0, hh.1, hh20])
        (ENNReal.ofReal_le_of_le_toReal hhr)
        (hYf (m : ℝ) X δ y hrows i (z i).time htIcc zz.1.1 hfm (ε⁻¹ * h ^ 2)
          ⟨by have := hε.1; have := hh.1; positivity, hage⟩)
        (by linarith only [hBdet]) hBs zz' hd
      rw [abs_sub_comm] at hO
      refine hO.trans ((area_slice_oscillation_quarter_le hK0 (ha Y).1
        (by have := hQ Y; positivity) hL' hBdet hh.1
        (by linarith only [hh.2])).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh.1.le _)
    · rw [not_le] at hsmall
      have hu1 : Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time
          0 (X i).data.basepoint zz.1.1 / 4) ≤ Bu := by
        apply Real.exp_le_exp.mpr
        linarith only [hB0 X δ y hrows i (z i).time htIcc zz.1.1]
      have hu2 : Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time
          0 (X i).data.basepoint zz'.1.1 / 4) ≤ Bu := by
        apply Real.exp_le_exp.mpr
        linarith only [hB0 X δ y hrows i (z i).time htIcc zz'.1.1]
      have hab : |Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time
            0 (X i).data.basepoint zz.1.1 / 4) -
          Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
            (X i).data.basepoint zz'.1.1 / 4)| ≤ Bu := by
        rw [abs_sub_le_iff]
        constructor
        · linarith only [hu1, Real.exp_pos (-kernelPotential (X i).data.S.base.metric
            (X i).kernel (z i).time 0 (X i).data.basepoint zz'.1.1 / 4)]
        · linarith only [hu2, Real.exp_pos (-kernelPotential (X i).data.S.base.metric
            (X i).kernel (z i).time 0 (X i).data.basepoint zz.1.1 / 4)]
      have hroot : 0 < hs ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hhs _
      have hmono : hs ^ (1 / 4 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hhs.le hsmall.le (by norm_num)
      have hBu : 0 < Bu := Real.exp_pos _
      have hkey : 2 * Bu ≤ 2 * Bu / hs ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hroot]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      have hmax : 2 * Bu / hs ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) ≤ Cosc * h ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh.1.le _)
      linarith only [hab, hkey, hmax, hBu]
  -- point picking (`Cl_r_pp_point_picking`)
  have hι : Continuous (fun p : {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
      y i 1 (z i).time x.1 = (z i).second} => p.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨q, huq, hqp, hqthr, hball⟩ := exists_actual_potential_radius_point_picking_of_compact
    (X i).data.S (X i).data.isSolution (X i).interval (X i).regular hK
    (by linarith only [hks, ht.1] : (X i).kernelStart ≤ (z i).time)
    (by linarith only [ht.2] : (z i).time < 0) le_rfl htJ (X i).data.basepoint
    gFiber (fun p => p.1.1) hι hCosc (hDf Y) hosc ⟨⟨x, hx1⟩, hx2⟩ hxF
    (hlt.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  -- the factor-ten improvement at the picked point (`Lem_improve_rrm_10`)
  have hqfin : curvatureRadius (X i).data.S q.1.1 (z i).time ≠ ⊤ := ne_top_of_lt hqthr
  let r := (curvatureRadius (X i).data.S q.1.1 (z i).time).toReal
  have hrpos : 0 < r :=
    ENNReal.toReal_pos (curvatureRadius_pos _ (X i).data.isSolution htJ _).ne' hqfin
  have hrρ : r < min thr hs := by
    have hh : curvatureRadius (X i).data.S q.1.1 (z i).time <
        ENNReal.ofReal (min thr hs) := hqp.trans_lt hlt
    have h2 := (ENNReal.toReal_lt_toReal hqfin ENNReal.ofReal_ne_top).mpr hh
    rwa [ENNReal.toReal_ofReal (lt_min hthr.1 hhs).le] at h2
  have hrs : r < hs := hrρ.trans_le (min_le_right _ _)
  have hr20 : r ≤ 1 / 20 := hrs.le.trans (min_le_left _ _)
  have hr2 : r ^ 2 ≤ ε / 10 := by
    have hsq : r ≤ Real.sqrt (ε / 10) := hrs.le.trans (min_le_right _ _)
    exact (Real.le_sqrt hrpos.le (by linarith only [hε.1])).mp hsq
  have hage : ε⁻¹ * r ^ 2 ≤ 1 / 10 := by
    rw [inv_mul_le_iff₀ hε.1]
    linarith only [hr2]
  have hstart : -4 ≤ splittingStart (z i).time ε r := by
    simp only [splittingStart]
    linarith only [hage, ht.1]
  have hr400 : r ^ 2 ≤ 1 / 400 := by nlinarith only [hr20, hrpos]
  have hfq := hpot_le q.1.1 huq
  obtain ⟨B, hBdet, hBs, hBst⟩ := hAi (z i).time htIcc q.1.1 hfq (hpi q.1.1 q.1.2 q.2 hfq) r
    ⟨hrpos, by linarith only [hr20]⟩
  have hband : Icc (splittingStart (z i).time ε r) ((z i).time + r ^ 2) ⊆
      Icc (splittingStart 0 (δ i) 1) (splittingEnd 0 (δ i) 1) :=
    Icc_subset_Icc (hst0.trans hstart) (by linarith only [ht.2, hend0, hr400])
  have hten := hTenf Y ε ⟨hε.1, hεf'⟩ (X i) e (y i) (w i) 0 _ (z i) q r B hrpos
    (by linarith only [hBdet] : (0 : ℝ) < B.det).ne'
    (fun s hs' => hJ ⟨hks.trans (hstart.trans hs'.1), by linarith only [hs'.2, ht.2, hr400]⟩)
    (hks.trans hstart) (by rw [htime]; linarith only [ht.2, hr400])
    (fun j => ((hrows.split i).smooth j).mono (prod_mono hband subset_rfl))
    (fun j s hs' x' => ((hrows.split i).heat j s (hband hs') x').mono hband)
    (hYf (m : ℝ) X δ y hrows i (z i).time htIcc q.1.1 hfq (ε⁻¹ * r ^ 2)
      ⟨by have := hε.1; positivity, hage⟩)
    (ENNReal.ofReal_toReal hqfin).le hBs hBst
    (fun p hp => (ENNReal.ofReal_le_ofReal (hball p hp)).trans ENNReal.ofReal_toReal_le)
  rw [← ENNReal.ofReal_toReal hqfin, ENNReal.ofReal_le_ofReal_iff hrpos.le] at hten
  linarith only [hten, hrpos]

/-! ## The cone link at an arbitrary energy bound -/

/-- `SelectedFiberConeLinkStatement` for fibers of energy bound `K + 2`. -/
def SelectedFiberConeLinkAtStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (K : ℝ≥0) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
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
    ∀ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
        ((K : ℝ≥0∞) + 2),
    (∀ F : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x : (X i).data.M,
      y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
        kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
          (X i).data.basepoint x ≤ F →
        ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S x (z i).time) →
    False

/-- `selectedFiberConeLink_of_children` at an arbitrary energy bound (the energy is
not used). -/
theorem selectedFiberConeLinkAt_of_children
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E)
    (hComplete : TwoSplitConeLinkCompletenessStatement.{u} E) :
    SelectedFiberConeLinkAtStatement.{u} E := by
  intro hdim K A X δ y hrows hrad e g4 w z hfloor
  have ht : ∀ i, (z i).time ∈ Icc (-2 : ℝ) (-1) := fun i => by
    have h := (z i).time_mem
    norm_num at h
    exact ⟨h.1.le, h.2.le⟩
  obtain ⟨C⟩ := hCharts hdim A X δ y hrows (fun i => (z i).time) ht
  have hlow := hComplete hdim A X δ y hrows (fun i => (z i).time) ht C
    (fun i => (z i).first) (fun i => (z i).second)
    (fun i => ⟨Ioo_subset_Icc_self (z i).first_mem, Ioo_subset_Icc_self (z i).second_mem⟩)
    hfloor
  have hup := C.length_le hrows ht
  obtain ⟨ε, hε, hgap⟩ := hrows.exists_entropy_gap hdim hrad
  have hW : C.entropy ≤ -ε := le_of_tendsto C.entropy_converges
    ((C.strictMono.tendsto_atTop.eventually hgap).mono fun _ hi => hi.le)
  have hexp : Real.exp C.entropy < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpi : 0 < 2 * Real.pi := by positivity
  nlinarith

/-! ## Assembly -/

/-- **Proposition 17.3 from the attained-area selector.** The transverse-disk child of
`prop173_of_children` is replaced by the open kernel-mass-to-area statement, fed by
the proved central mass; normalization is proved. The factor-ten floor and the cone
link are taken at an arbitrary energy bound, because the selected fibers have
energy bound `2(C+1)/κ + 2`. -/
theorem prop173_of_areaSelector
    (hArea : ClosedRowAttainedAreaOfKernelMassStatement.{u, uE})
    (hChart : SelectedFiberSliceChartStatement.{u, uE})
    (hTen : SelectedFiberFactorTenAtStatement.{u} E)
    (hCone : SelectedFiberConeLinkAtStatement.{u} E) :
    Prop173Statement.{u} E := by
  intro hdim A
  by_contra hfail
  obtain ⟨Z, -, hZlim⟩ := exists_twoSplitStaticSelfsimilar_counterexample_sequence hfail
  obtain ⟨X₀, δ₀, y₀, hrows₀, hbad₀⟩ := twoSplitInteriorPoleNormalization A Z hZlim
  -- the central kernel mass on a tail, then the attained area on a further tail
  obtain ⟨F₀, m₀, hm₀, N, hmass⟩ := hrows₀.exists_shift_square_sublevel_mass hdim
  have hrows₁ := hrows₀.shift N
  obtain ⟨κ, hκ, hκev⟩ := hArea E hdim (A + 1) (fun i => X₀ (i + N)) (fun i => δ₀ (i + N))
    (fun i => y₀ (i + N)) hrows₁.time_eq hrows₁.tolerance_pos hrows₁.tolerance_tendsto
    hrows₁.kernel_start hrows₁.regular hrows₁.entropy hrows₁.split hrows₁.static
    F₀ m₀ hm₀ hmass
  obtain ⟨N', hN'⟩ := eventually_atTop.mp hκev
  set X : ℕ → ClosedUnitRicciSource.{u} E := fun i => X₀ (i + N' + N) with hXdef
  set δ : ℕ → ℝ := fun i => δ₀ (i + N' + N) with hδdef
  set y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ := fun i => y₀ (i + N' + N) with hydef
  have hrows : NormalizedTwoSplitRows (A + 1) X δ y := hrows₁.shift N'
  have harea : ∀ i, (κ : ℝ≥0∞) ≤ (volume.prod (volume.prod volume))
      (closedRowAttainedSet (X i) (y i) F₀) := fun i => hN' (i + N') (Nat.le_add_left N' i)
  have hrad : Tendsto (fun i => (X i).radius) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i => ENNReal.ofReal (δ i)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrows.tolerance_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => bot_le) (fun i => (hbad₀ (i + N' + N)).le)
  -- the factor-ten ceiling at the selector's energy bound
  let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
  obtain ⟨σbar, hσbar, hfloor⟩ := hTen hdim (2 * (C + 1) / κ)
    (fun A' => selectedFiberOscillationBoundAt_of_slice_charts hChart hdim A' _) (A + 1)
  choose σ rmin hσs hσ hrmin hrow using
    fun m => exists_small_stopping_test_projected_bad_tendsto_zero hdim (A + 1) m
      (σbar m) (hσbar m)
  obtain ⟨e, z, -, hzP⟩ :=
    exists_common_actual_closed_row_regular_fibers_of_projected_bad_outer_of_area
    hdim X δ y hrows.time_eq hrows.tolerance_le hrows.kernel_start hrows.regular hrows.split
    hrows.selfsimilar hrows.static F₀ κ hκ harea
    (fun i m t x => noStrictStoppingFailure (X i) (y i) (σ m) (rmin m) t x)
    (fun m => hrow m X δ y hrows.time_eq hrows.tolerance_pos hrows.tolerance_tendsto
      (fun i => by rw [hrows.time_eq i]; exact hrows.kernel_start i)
      (fun i => by rw [hrows.time_eq i]; exact hrows.regular i) hrows.entropy hrows.static
      hrows.split)
  exact hCone hdim _ (A + 1) X δ y hrows hrad e z
    (hfloor σ rmin (fun m => ⟨hσs m, hrmin m⟩) X δ y hrows e z hzP)

/-- **Proposition 17.3 at the current frontier.** All proved reductions composed:
normalization, central mass, area selector, passing point (`Cl_rprime_A`), point
picking, cone link over its charts and completeness, completeness over fiber
points and chords. The open inputs are the kernel-mass-to-area statement, the slice
charts, `Lem_improve_rrm_10`, the cone-limit charts and the floor chords.

This is a conditional theorem: Proposition 17.3 is not proved until the five inputs are.
Unproved debt inside them: the cone-limit charts, `Lem_improve_rrm_10` and the
kernel-mass-to-area step rest on the §§9–16 limit theory (𝔽-compactness, smooth
convergence on the regular part, `ν(𝒮) = 0`, `Thm_limit_from_almost_cone`) and on
`Aspt_working_ass` at `Δ = 2`, i.e. `Prop_eps_reg_codim_2` (Proposition 16.1), none of
which is formalized here. -/
theorem prop173_frontier
    (hArea : ClosedRowAttainedAreaOfKernelMassStatement.{u, uE})
    (hChart : SelectedFiberSliceChartStatement.{u, uE})
    (hImp : FactorTenImprovementStatement.{u} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E)
    (hChords : TwoSplitConeFloorChordsStatement.{u} E) :
    Prop173Statement.{u} E :=
  prop173_of_areaSelector hArea hChart
    (selectedFiberFactorTenAt_of_children potentialSublevelEntropyFloor unitSlicePotentialLower
      passingPointSplittingStatic hImp)
    (selectedFiberConeLinkAt_of_children hCharts
      (twoSplitConeLinkCompleteness_of_children twoSplitConeFiberPoints hChords))

end RicciFlow.Bamler.Structure
