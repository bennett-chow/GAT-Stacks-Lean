/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FactorTen
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointProof
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointAssembly
import RicciFlow.Bamler.Structure.OriginalStoppingStartupTests
import RicciFlow.Bamler.Structure.ScalarStoppingStaticityGeneral
import RicciFlow.Bamler.Structure.ScaleNormalizedStaticScaling
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity
import RicciFlow.Bamler.Structure.OriginalRowUnitRescaling
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingCostWindows
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.JacobianParabolicScaling

/-! # Passing the stopping test: strong splitting and staticity at every scale

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rprime_A` (line 6774)
in the proof of Proposition 17.3. At a point passing the stopping test
`noStrictStoppingFailure σ rmin`, on late normalized rows:

* the startup tests pass strictly on `[rmin, 1/10]`
  (`exists_original_row_strict_stopping_startup_threshold`), so the test passes
  at every radius of `(0, 1/10]`;
* the radius continuation of `originalStoppingPairEndpoint_of_gram_improvement`
  with the proved strict Gram improvement `originalStoppingGramImprovement`
  then gives the strong normalized branch at every radius of `(0, 1/10]`;
* the lower triangular normalizer has diagonal `> 1 - η`, so `det ≥ 1/2`;
* the scalar term of the stopping cost gives scale-normalized staticity
  (`Cl_rprime_A_b`), by the unit staticity lemma
  `exists_unit_static_tolerance_of_two_coordinate_scalar_stopping_general` after
  parabolic rescaling at the pole.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-! ## The strong normalized branch at a passing point -/

/-- **Strong branch at a passing point.** If the stopping test passes
(non-strictly) at every radius of `(0, 1/10]`, then the normalized strong branch of
the shifted original pair exists at every radius of `(0, 1/10]`. Same continuation
as `originalStoppingPairEndpoint_of_gram_improvement`, now with no stop. -/
theorem originalPassingStrongBranch (A F : ℝ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 24 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ σ₀ : ℝ, σ₀ ∈ Ioc (0 : ℝ) (1 / 2) ∧
    ∀ σ ∈ Ioc (0 : ℝ) σ₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
    ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
    ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    X.kernelStart ≤ splittingStart X.time δ 1 →
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    -A ≤ X.entropy → X.almostStatic δ →
    ∀ (y : Fin 2 → ℝ → X.data.M → ℝ),
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M,
    Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) →
    let g := X.data.S.base.metric
    let z := poleShiftedCoordinates y t q
    let M1 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedGradientLength g (y 0) 0 v x ∂conjugateKernelMeasure g X.kernel t q v
    let M2 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedOrderedTwoJacobian g y 0 v x ∂conjugateKernelMeasure g X.kernel t q v
    (∀ r' ∈ Ioc (0 : ℝ) (1 / 10),
      twoCoordinateStoppingCost g X.kernel y t q (t - r' ^ 2) (t - σ * r' ^ 2) ≤
        (σ / r' ^ 2) * min (M1 r') (M2 r')) →
    ∀ r ∈ Ioc (0 : ℝ) (1 / 10), ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      IsStrongSplittingMap g X.kernel t η r q (splittingLinearAction B z) ∧
      (∀ i, 1 - η < B i i) := by
  obtain ⟨ηi, hηi, _hηicap, himp⟩ := originalStoppingGramImprovement.{u, uE} A F
  obtain ⟨ηt, hηt, -, htop⟩ :=
    exists_strict_normalizedSplittingGram_on_upper_range.{uE, uE, u} 4
  obtain ⟨ηc, hηc, -, hclosed⟩ :=
    exists_closed_strong_normalizedSplittingGram_at_endpoint.{uE, uE, u} 4
  let η₀ := min (min ηi ηt) (min ηc (1 / 24))
  have hη₀i : η₀ ≤ ηi := (min_le_left _ _).trans (min_le_left _ _)
  have hη₀t : η₀ ≤ ηt := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀c : η₀ ≤ ηc := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀24 : η₀ ≤ 1 / 24 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η₀, lt_min (lt_min hηi hηt) (lt_min hηc (by norm_num)), hη₀24, ?_⟩
  intro η hη
  have hη24 : η ≤ 1 / 24 := hη.2.trans hη₀24
  obtain ⟨σ₀, hσ₀, himp⟩ := himp η ⟨hη.1, hη.2.trans hη₀i⟩
  refine ⟨σ₀, hσ₀, ?_⟩
  intro σ hσ
  obtain ⟨rmin, hrmin, δi, hδi, hδicap, himp⟩ := himp σ hσ
  have hrmin1 : rmin < 1 := hrmin.2.trans_lt (by norm_num)
  have hL : 1 ≤ rmin⁻¹ := (one_le_inv₀ hrmin.1).mpr hrmin1.le
  obtain ⟨δt, hδt, hδtη, htop⟩ := htop η hη.1 (hη.2.trans hη₀t) rmin⁻¹ hL
  let γ := min (1 / 10 : ℝ) δt
  have hγ : γ ∈ Ioc (0 : ℝ) (1 / 10) := ⟨lt_min (by norm_num) hδt, min_le_left _ _⟩
  have hγt : γ ≤ δt := min_le_right _ _
  have hγη : γ ≤ η := hγt.trans (hδtη.trans (by linarith only [hη.1]))
  have hγinv : 0 < γ⁻¹ := inv_pos.mpr hγ.1
  have hMpos : 0 < 2 + γ⁻¹ := by linarith only [hγinv]
  obtain ⟨δs, hδs, -, hshift⟩ :=
    exists_original_row_shifted_strong_splitting_threshold.{u, uE} A F hγ
  let δ₀ := min (min δi δs) (2 + γ⁻¹)⁻¹
  refine ⟨δ₀, lt_min (lt_min hδi hδs) (inv_pos.mpr hMpos), ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic y hy t ht q hq g z M1 M2 hpass
  have hδi' : δ ∈ Ioc (0 : ℝ) δi :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδs' : δ ∈ Ioc (0 : ℝ) δs :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδM : δ ≤ (2 + γ⁻¹)⁻¹ := hδ.2.trans (min_le_right _ _)
  have hz := hshift E hdim X htime δ hδs' ha hJ hN hstatic 2 y hy t ht q hq
  have himp' := himp E hdim X htime δ hδi' ha hJ hN hstatic y hy t ht q hq
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart 0 :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hδinv : 2 + γ⁻¹ ≤ δ⁻¹ := by simpa only [inv_inv] using inv_anti₀ hδ.1 hδM
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have hs₀ : splittingStart t γ 1 = t - γ⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have has : X.kernelStart ≤ splittingStart t γ 1 := by
    rw [hs₀]
    linarith only [haδ, hδinv, ht.1]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hfull : Icc (splittingStart t γ 1) t ⊆
      Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    rw [hs₀] at hv
    have hδ1 : δ ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ δ⁻¹ := by linarith only [hδinv, hγinv]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
      rw [inv_inv] at this
      linarith only [this]
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hδinv, ht.1, ht.2, hδ1]
  have hzs (i : Fin 2) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (z i)) (Icc (splittingStart t γ 1) t ×ˢ univ) :=
    ((hy.smooth i).mono (prod_mono hfull Subset.rfl)).sub contMDiffOn_const
  have hzh (i : Fin 2) (v : ℝ) (hv : v ∈ Icc (splittingStart t γ 1) t) (x : X.data.M) :
      HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x)
        (Icc (splittingStart t γ 1) t) v := by
    have h := ((hy.heat i v (hfull hv) x).mono hfull).sub_const (y i t q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g v) (y i t q)
      (fun _ => (splitting_component_contMDiff (hy.smooth i) (hfull hv)).mdifferentiableAt
        (by simp)) x).symm
  have hreg : Ioo (splittingStart t γ 1) t ⊆ X.domain.regular := fun v hv =>
    hJ' ⟨has.trans hv.1.le, hv.2.le.trans ht0⟩
  have hcar : Icc (splittingStart t γ 1) t ⊆ X.domain.carrier := fun v hv =>
    X.domain.regular_subset (hJ' ⟨has.trans hv.1, hv.2.trans ht0⟩)
  have htop' := htop γ hγ.1 hγt E E X.data.M 𝓘(ℝ, E) hdim X.data.S X.data.isSolution
    X.kernel X.kernelStart 0 t 1 hK hg has ht0 one_pos hreg hcar q 2 z hzs hzh hz
  intro r hr
  have hr1 : r < 1 := hr.2.trans_lt (by norm_num)
  let ρ := min (r / 2) rmin
  have hρpos : 0 < ρ := lt_min (half_pos hr.1) hrmin.1
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr.1)
  have hρ1 : ρ < 1 := hρr.trans hr1
  have hclosed' := hclosed η hη.1 (hη.2.trans hη₀c) γ hγ.1 (hγt.trans hδtη) E E X.data.M
    𝓘(ℝ, E) hdim X.data.S X.data.isSolution X.kernel X.kernelStart 0 t ρ 1 hK hg has ht0
    hρpos hρ1.le hreg hcar q 2 z hzs hzh hz
  have hWρ := weak_branch_of_closed_endpoint_and_strict_improvement (ρ := ρ) (rmin := rmin)
    (W := fun r => ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η ≤ B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ ≤ 10 * Real.rpow (r / 1) (-η))
    (P := fun r => ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      IsStrongSplittingMap g X.kernel t η r q (splittingLinearAction B z) ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-η))
    (Q := fun r => ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j < η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ < 10 * Real.rpow (r / 1) (-η))
    (min_le_right _ _) ?top ?closed ?imp ?below
  case top =>
    intro r hr
    obtain ⟨B, hB, -, herr, hdiag, hnorm⟩ :=
      htop' r ⟨by rw [one_div, inv_inv]; exact hr.1.le, hr.2⟩
    exact ⟨B, hB, fun i j => (herr i j).le, fun i => (hdiag i).le, hnorm.le⟩
  case closed =>
    intro s hs hW r hr
    obtain ⟨-, As, -, -, -, -, -, -, hbr⟩ := hclosed' s ⟨hs.1, hs.2.trans_lt hrmin1⟩ hW
    obtain ⟨B, hB, hstr, herr, hdiag, hnorm, -⟩ := hbr r hr
    exact ⟨B, hB, hstr, herr, hdiag, by simpa only [div_one] using hnorm⟩
  case imp =>
    intro s hs hP
    have hspos : 0 < s := hρpos.trans hs.1
    obtain ⟨B, hB, herr, hdiag, hnorm⟩ := himp' s ⟨hspos, hs.2⟩
      (fun r' hr' => hpass r' ⟨hspos.trans_le hr'.1, hr'.2⟩) hP
    exact ⟨B, hB, herr, hdiag, by simpa only [div_one] using hnorm⟩
  case below =>
    intro s hs hQ
    obtain ⟨B, hB⟩ := hQ
    obtain ⟨σ', hσ', hbr⟩ := exists_strict_normalizedSplittingGram_below_scale g X.kernel
      X.kernelStart 0 t q γ η ρ 1 2 z hK hg hγ.1 hγη (by linarith only [hη24]) hρpos hρ1.le
      has ht0 hzs s ⟨hs.1, hs.2.trans hrmin1.le⟩ B hB
    refine ⟨σ', hσ', fun r hr => ?_⟩
    obtain ⟨C, h1, h2, h3, h4⟩ := hbr r hr
    exact ⟨C, h1, fun i j => (h2 i j).le, fun i => (h3 i).le, h4.le⟩
  obtain ⟨-, Ar, -, hAr, hstr, -, hdiag, -, -⟩ :=
    hclosed' r ⟨hρr.le, hr1⟩ (fun r' hr' => hWρ r' ⟨hρr.trans hr'.1, hr'.2⟩)
  exact ⟨Ar, hAr, hstr, hdiag⟩

/-! ## Staticity from the scalar stopping term -/

/-- **Child (`Cl_rprime_A_b`).** For a target tolerance `ε` there is a branch
tolerance `η₀` such that for `η ≤ η₀` and late original rows: at a retained pole
`(q, t)`, a passing stopping test at radius `r ≤ 1/10` with `σ ≤ ε²/4`, together
with a lower triangular transform `B` (positive diagonal) of the shifted pair that
is a strong `(2, η, r)`-splitting map, gives scale-normalized `(ε, r)`-staticity.
The scalar term of the stopping cost on `[t - ε r², t - ε r² / 2]` is the input of
`exists_unit_static_tolerance_of_two_coordinate_scalar_stopping_general` at unit
scale; the scalar floor is the row's almost staticity. -/
def PassingScaleStaticStatement : Prop :=
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ η₀ : ℝ, 0 < η₀ ∧
  ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = 4 →
    ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
    ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    X.kernelStart ≤ splittingStart X.time δ 1 →
    Icc X.kernelStart X.time ⊆ X.domain.regular → X.almostStatic δ →
    ∀ (y : Fin 2 → ℝ → X.data.M → ℝ),
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ q : X.data.M, ∀ r ∈ Ioc (0 : ℝ) (1 / 10),
    ∀ σ ∈ Ioc (0 : ℝ) (ε ^ 2 / 4),
    let g := X.data.S.base.metric
    twoCoordinateStoppingCost g X.kernel y t q (t - r ^ 2) (t - σ * r ^ 2) ≤
      (σ / r ^ 2) * min
        (∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
          regularizedGradientLength g (y 0) 0 v x ∂conjugateKernelMeasure g X.kernel t q v)
        (∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
          regularizedOrderedTwoJacobian g y 0 v x ∂conjugateKernelMeasure g X.kernel t q v) →
    ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsLowerTriangular → (∀ i, 0 < B i i) →
    IsStrongSplittingMap g X.kernel t η r q
      (splittingLinearAction B (poleShiftedCoordinates y t q)) →
    IsScaleNormalizedAlmostStatic X.data.S X.kernel t ε r q

theorem passingScaleStatic : PassingScaleStaticStatement.{u, uE} := by
  intro ε hε
  obtain ⟨δu, hδu, hunit⟩ :=
    exists_unit_static_tolerance_of_two_coordinate_scalar_stopping_general.{uE, uE, u} hε
  let η₀ := min δu (ε / 2)
  refine ⟨η₀, lt_min hδu (half_pos hε.1), ?_⟩
  intro η hη
  have hη0 : 0 < η := hη.1
  have hηu : η ≤ δu := hη.2.trans (min_le_left _ _)
  have hηε : η ≤ ε / 2 := hη.2.trans (min_le_right _ _)
  have hη1 : η < 1 := by linarith only [hηε, hε.2]
  have hηinv : ε⁻¹ ≤ η⁻¹ := inv_anti₀ hη0 (by linarith only [hηε, hη0])
  have hηinv1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη0).mpr hη1.le
  have hMpos : 0 < 2 + η⁻¹ := by linarith only [hηinv1]
  let δ₀ := min (min (1 / 512) ε) (2 + η⁻¹)⁻¹
  refine ⟨δ₀, lt_min (lt_min (by norm_num) hε.1) (inv_pos.mpr hMpos), ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hstatic y hy t ht q r hr σ hσ g hcost B hBl hBd hw
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hδ512 : δ ≤ 1 / 512 := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδε : δ ≤ ε := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδM : δ ≤ (2 + η⁻¹)⁻¹ := hδ.2.trans (min_le_right _ _)
  have hδinv : 2 + η⁻¹ ≤ δ⁻¹ := by simpa only [inv_inv] using inv_anti₀ hδ.1 hδM
  have hinv512 : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ512]
  have hr0 : 0 < r := hr.1
  have hr2 : 0 < r ^ 2 := pow_pos hr0 2
  have hr2le : r ^ 2 ≤ 1 / 100 := by nlinarith only [hr.1, hr.2]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  -- the original row
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := by simpa only [htime] using hJ
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart 0 :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hgX : MetricFamilyLocallySmoothOn g X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  let D := Icc (-4 : ℝ) (-1 / 2)
  have hDtime : D ⊆ Icc X.kernelStart 0 := fun v hv =>
    ⟨by linarith only [haδ, hinv512, hv.1], by linarith only [hv.2]⟩
  have hDsplit : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hinv512, hδ512]
  have hys (i : Fin 2) := (hy.smooth i).mono (prod_mono hDsplit Subset.rfl)
  have hheat := fun (i : Fin 2) (v : ℝ) (hv : v ∈ D) (x : X.data.M) =>
    (hy.heat i v (hDsplit hv) x).mono hDsplit
  have hJD := hDtime.trans hJ'
  -- the scalar term of the stopping cost on `[t - ε r², t - ε r² / 2]`
  have hσε2 : σ ≤ ε / 2 := by nlinarith only [hσ.2, hε.1, hε.2]
  have hσr : σ * r ^ 2 ≤ ε * r ^ 2 / 2 := by nlinarith only [hσε2, hr2]
  have hσr0 : 0 < σ * r ^ 2 := mul_pos hσ.1 hr2
  have hεr0 : 0 < ε * r ^ 2 := mul_pos hε.1 hr2
  have hεr1 : ε * r ^ 2 ≤ r ^ 2 := by nlinarith only [hε.2, hr2]
  have hs1 : X.kernelStart ≤ t - r ^ 2 := by
    linarith only [haδ, hinv512, ht.1, hr2le]
  have hsub : Icc (t - r ^ 2) (t - σ * r ^ 2) ⊆ D := by
    apply Icc_subset_Icc <;> linarith only [ht.1, ht.2, hr2le, hσr0]
  have hsub' : Icc (t - ε * r ^ 2) (t - ε * r ^ 2 / 2) ⊆ D :=
    (Icc_subset_Icc (by linarith only [hεr1]) (by linarith only [hσr])).trans hsub
  have hmono := X.data.isSolution.stopping_cost_mono_subwindow
    (v := t - ε * r ^ 2) (w := t - ε * r ^ 2 / 2) y hJD hys hheat hK hg hs1
    (by linarith only [hεr1] : t - r ^ 2 ≤ t - ε * r ^ 2)
    (by linarith only [hεr0]) (by linarith only [hσr]) (by linarith only [hσr0]) ht0
    hDtime hsub q
  have hscal := X.data.isSolution.scalar_stopping_integral_le_stopping_cost
    y hJD hys hheat hK hg (hs1.trans (by linarith only [hεr1])) (by linarith only [hεr0])
    (by linarith only [hεr0]) ht0 hDtime hsub' q
  let M2 := ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
    regularizedOrderedTwoJacobian g y 0 v x ∂conjugateKernelMeasure g X.kernel t q v
  have hM2 : 0 ≤ M2 := intervalIntegral.integral_nonneg (by linarith only [hr2])
    (fun v _ => integral_nonneg (fun x => Real.sqrt_nonneg _))
  have hphys : (∫ v in (t - ε * r ^ 2)..(t - ε * r ^ 2 / 2), ∫ x,
      |metricScalarAt (g v) x| * regularizedOrderedTwoJacobian g y 0 v x
        ∂conjugateKernelMeasure g X.kernel t q v) ≤ σ * (r ^ 2)⁻¹ * M2 := by
    refine hscal.trans (hmono.trans (hcost.trans ?_))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _)
      (mul_nonneg hσ.1.le (inv_nonneg.mpr hr2.le))
  -- unit scale at the pole
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (r ^ 2)⁻¹ := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hcr : c * r ^ 2 = 1 := by rw [hcdef]; exact inv_mul_cancel₀ hr2.ne'
  have hcinv : c⁻¹ = r ^ 2 := by rw [hcdef, inv_inv]
  have htcar : t ∈ X.domain.carrier :=
    X.domain.regular_subset (hJ' ⟨by linarith only [haδ, hinv512, ht.1], ht0⟩)
  have hstartη : X.kernelStart ≤ t - r ^ 2 / η := by
    have hh : r ^ 2 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hη0.le) (by linarith only [hr2le])
    linarith only [haδ, hδinv, ht.1, hh]
  have hregη : Icc (t - r ^ 2 / η) t ⊆ X.domain.regular := fun v hv =>
    hJ' ⟨hstartη.trans hv.1, hv.2.trans ht0⟩
  obtain ⟨hS', hK', hg', hflow', hcar'⟩ := X.unitRescaling_contract hη0 hr0 hc hcr htcar
    hstartη (by rw [htime]; exact ht0) hregη hgX
  let w := splittingLinearAction B (poleShiftedCoordinates y t q)
  have hwu := hw.unitRescaled hc hr0 hcr ⟨hη0, hη1⟩ hr0
  rw [div_self hr0.ne'] at hwu
  -- physical times of the unit windows
  have hphysJ (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) (-ε / 2)) :
      t + s / c ∈ Icc (splittingStart t η r) (splittingEnd t η r) ∧
      t + s / c ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    rw [div_eq_mul_inv, hcinv]
    have h1 : -r ^ 2 ≤ s * r ^ 2 := by nlinarith only [hs.1, hr2]
    have h2 : s * r ^ 2 ≤ -ε / 2 * r ^ 2 := mul_le_mul_of_nonneg_right hs.2 hr2.le
    have h3 : η⁻¹ * r ^ 2 ≥ r ^ 2 := by nlinarith only [hηinv1, hr2]
    have h4 : η * r ^ 2 ≤ ε / 2 * r ^ 2 := mul_le_mul_of_nonneg_right hηε hr2.le
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    refine ⟨⟨by linarith only [h1, h3], by linarith only [h2, h4]⟩,
      ⟨by linarith only [h1, hr2le, ht.1, hinv512], ?_⟩⟩
    have : 0 < ε / 2 * r ^ 2 := mul_pos (half_pos hε.1) hr2
    linarith only [h2, this, ht.2, hδ512]
  have hback (s : ℝ) : c * (t + s / c - t) = s := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
  have hμ (s : ℝ) : conjugateKernelMeasure (rescaledMetricFamily g c hc t)
      (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s =
      conjugateKernelMeasure g X.kernel t q (t + s / c) := by
    have h := conjugateKernelMeasure_rescaled g X.kernel hc t t (t + s / c) q
    rwa [hback, sub_self, mul_zero] at h
  have hJac (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) (-ε / 2)) (x : X.data.M) :
      regularizedOrderedTwoJacobian (rescaledMetricFamily g c hc t)
        (rescaledSplittingCoordinates c t w) 0 s x =
      |B.det| * regularizedOrderedTwoJacobian g y 0 (t + s / c) x := by
    obtain ⟨hsw, hsy⟩ := hphysJ s hs
    have h := (unregularized_prefix_jacobians_rescaled g w hc t (t + s / c) x
      (fun i => (splitting_component_contMDiff (hw.smooth i) hsw).mdifferentiableAt
        (by simp))).2
    rw [hback] at h
    rw [h]
    exact regularizedOrderedTwoJacobian_zero_centered_lowerTriangular g y B hBl
      (fun j => y j t q) (t + s / c) x
      (fun j => (splitting_component_contMDiff (hy.smooth j) hsy).mdifferentiableAt
        (by simp))
  have hscalar (s : ℝ) (x : X.data.M) :
      metricScalarAt (rescaledMetricFamily g c hc t s) x =
        c⁻¹ * metricScalarAt (g (t + s / c)) x :=
    DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric c hc _ x
  -- change of variables on a unit window
  have hcov (F G : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
      (h : ∀ s ∈ Icc a b, G s = F (t + s / c)) :
      (∫ s in a..b, G s) = c * ∫ u in (t + a / c)..(t + b / c), F u := by
    rw [intervalIntegral.integral_congr (g := fun s => F (t + s / c))
      (fun s hs => h s (by rwa [uIcc_of_le hab] at hs)),
      intervalIntegral.integral_comp_add_div (f := F) hc.ne' t, smul_eq_mul]
  have hend (a : ℝ) : t + a / c = t + a * r ^ 2 := by rw [div_eq_mul_inv, hcinv]
  -- the unit scalar floor
  have hlower : ∀ s ∈ Icc (splittingStart 0 ε 1) (splittingEnd 0 ε 1), ∀ x,
      -ε ≤ metricScalarAt ((parabolicSolution X.data.S t c hc htcar).base.metric s) x := by
    intro s hs x
    change -ε ≤ metricScalarAt (rescaledMetricFamily g c hc t s) x
    rw [hscalar, hcinv]
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc] at hs
    have hu : t + s / c ∈ Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      rw [htime, div_eq_mul_inv, hcinv]
      have h1 : -ε⁻¹ * r ^ 2 ≤ s * r ^ 2 := mul_le_mul_of_nonneg_right hs.1 hr2.le
      have h2 : s * r ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs.2, hε.1]) hr2.le
      have h3 : ε⁻¹ * r ^ 2 ≤ ε⁻¹ :=
        mul_le_of_le_one_right (inv_nonneg.mpr hε.1.le) (by linarith only [hr2le])
      simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
      constructor <;> linarith only [h1, h2, h3, hηinv, hδinv, ht.1, ht.2, hδ512]
    have hR := hstatic.scalar_lower _ hu x
    simp only [inv_one, one_pow, mul_one] at hR
    nlinarith only [hR, hr2, hr2le, hδε, hδ.1]
  -- the unit scalar stopping integral
  let I := ∫ v in (t - ε * r ^ 2)..(t - ε * r ^ 2 / 2), ∫ x,
    |metricScalarAt (g v) x| * regularizedOrderedTwoJacobian g y 0 v x
      ∂conjugateKernelMeasure g X.kernel t q v
  have hLHS : (∫ s in (-ε)..(-ε / 2), ∫ x,
      |metricScalarAt (rescaledMetricFamily g c hc t s) x| *
        regularizedOrderedTwoJacobian (rescaledMetricFamily g c hc t)
          (rescaledSplittingCoordinates c t w) 0 s x
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) = |B.det| * I := by
    refine (hcov (fun u => (c⁻¹ * |B.det|) * ∫ x,
      |metricScalarAt (g u) x| * regularizedOrderedTwoJacobian g y 0 u x
        ∂conjugateKernelMeasure g X.kernel t q u) _ (-ε) (-ε / 2)
        (by linarith only [hε.1]) ?_).trans ?_
    · intro s hs
      have hs' : s ∈ Icc (-1 : ℝ) (-ε / 2) := ⟨by linarith only [hs.1, hε.2], hs.2⟩
      rw [hμ s, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [hJac s hs' x, hscalar, abs_mul, abs_of_pos (inv_pos.mpr hc)]
      ring
    · rw [intervalIntegral.integral_const_mul, hend, hend,
        show t + -ε * r ^ 2 = t - ε * r ^ 2 by ring,
        show t + -ε / 2 * r ^ 2 = t - ε * r ^ 2 / 2 by ring, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hc.ne', one_mul]
  have hRHS : (∫ s in (-1 : ℝ)..(-1 / 2), ∫ x,
        regularizedOrderedTwoJacobian (rescaledMetricFamily g c hc t)
          (rescaledSplittingCoordinates c t w) 0 s x
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) =
      c * (|B.det| * M2) := by
    refine (hcov (fun u => |B.det| * ∫ x, regularizedOrderedTwoJacobian g y 0 u x
        ∂conjugateKernelMeasure g X.kernel t q u) _ (-1) (-1 / 2) (by norm_num) ?_).trans ?_
    · intro s hs
      have hs' : s ∈ Icc (-1 : ℝ) (-ε / 2) :=
        ⟨hs.1, hs.2.trans (by linarith only [hε.2])⟩
      rw [hμ s, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [hJac s hs' x]
    · rw [intervalIntegral.integral_const_mul, hend, hend,
        show t + -1 * r ^ 2 = t - r ^ 2 by ring,
        show t + -1 / 2 * r ^ 2 = t - r ^ 2 / 2 by ring]
  have hstop : (∫ s in (-ε)..(-ε / 2), ∫ x,
      |metricScalarAt (rescaledMetricFamily g c hc t s) x| *
        regularizedOrderedTwoJacobian (rescaledMetricFamily g c hc t)
          (rescaledSplittingCoordinates c t w) 0 s x
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) ≤
      (ε ^ 2 / 4) * (∫ s in (-1 : ℝ)..(-1 / 2), ∫ x,
        regularizedOrderedTwoJacobian (rescaledMetricFamily g c hc t)
          (rescaledSplittingCoordinates c t w) 0 s x
        ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
          (rescaledKernel (Module.finrank ℝ E) X.kernel c t) 0 q s) := by
    rw [hLHS, hRHS]
    have hI : I ≤ (ε ^ 2 / 4) * c * M2 := by
      refine hphys.trans ?_
      rw [← hcdef]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσ.2 hc.le) hM2
    have hd : 0 ≤ |B.det| := abs_nonneg _
    calc |B.det| * I ≤ |B.det| * ((ε ^ 2 / 4) * c * M2) := mul_le_mul_of_nonneg_left hI hd
      _ = (ε ^ 2 / 4) * (c * (|B.det| * M2)) := by ring
  -- unit staticity and transport back to scale `r`
  have hAS := hunit hdim (parabolicSolution X.data.S t c hc htcar) hS' hK' hg' hflow' hcar'
    le_rfl q ⟨hη0, hηu⟩ (by simp only [splittingStart, one_pow, mul_one, zero_sub]; rfl)
    (rescaledSplittingCoordinates c t w) hwu hlower hstop
  have h1 := (isScaleNormalizedAlmostStatic_one_iff _ _ _ _ _).mpr hAS
  have h2 := isScaleNormalizedAlmostStatic_rescaled_iff X.data.S X.kernel t ε r q hc t htcar
  rw [sub_self, mul_zero, sqrt_unitScale_mul hr0 hcr, div_self hr0.ne'] at h2
  exact h2.mp h1

/-! ## The passing-point statement -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **`Cl_rprime_A`.** A point passing the stopping test has, at every scale
`r ≤ 1/10`, a transform with `det ≥ 1/2` making the shifted pair a strong
`(2, ε, r)`-splitting map, and is scale-normalized `(ε, r)`-static. -/
theorem passingPointSplittingStatic : PassingPointSplittingStaticStatement.{u} E := by
  intro hdim A G ε hε
  have hε1 : ε < 1 := hε.2.trans_lt (by norm_num)
  obtain ⟨ηb, hηb, hηb24, hbranch⟩ := originalPassingStrongBranch.{u, uE} A G
  obtain ⟨ηs, hηs, hstatic⟩ := passingScaleStatic.{u, uE} ε ⟨hε.1, hε1⟩
  let η := min (min ηb ηs) ε
  have hη : 0 < η := lt_min (lt_min hηb hηs) hε.1
  have hηb' : η ≤ ηb := (min_le_left _ _).trans (min_le_left _ _)
  have hηs' : η ≤ ηs := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η ≤ ε := min_le_right _ _
  have hη4 : η ≤ 1 / 4 := hηb'.trans (hηb24.trans (by norm_num))
  obtain ⟨σ₀, hσ₀, hbranch⟩ := hbranch η ⟨hη, hηb'⟩
  obtain ⟨δs, hδs, hstatic⟩ := hstatic η ⟨hη, hηs'⟩
  refine ⟨min σ₀ (ε ^ 2 / 4), lt_min hσ₀.1 (by have := hε.1; positivity), ?_⟩
  intro σ hσ rmin hrmin X δ y hrows
  have hσσ₀ : σ ≤ σ₀ := hσ.2.trans (min_le_left _ _)
  have hσε : σ ≤ ε ^ 2 / 4 := hσ.2.trans (min_le_right _ _)
  obtain ⟨δb, hδb, hbranch⟩ := hbranch σ ⟨hσ.1, hσσ₀⟩
  obtain ⟨δp, hδp, -, hstart⟩ :=
    exists_original_row_strict_stopping_startup_threshold.{u, uE} A G
      ⟨hσ.1, hσσ₀.trans hσ₀.2⟩ hrmin
  let δ₀ := min (min δb δs) δp
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδb hδs) hδp
  have hev : ∀ᶠ i in atTop, δ i < δ₀ :=
    hrows.tolerance_tendsto.eventually (gt_mem_nhds hδ₀)
  filter_upwards [hev] with i hi t ht x hpot hpass r hr
  have hδ := hrows.tolerance_pos i
  have htime := hrows.time_eq i
  have hδb' : δ i ∈ Ioc (0 : ℝ) δb :=
    ⟨hδ, hi.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδs' : δ i ∈ Ioc (0 : ℝ) δs :=
    ⟨hδ, hi.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδp' : δ i ∈ Ioc (0 : ℝ) δp := ⟨hδ, hi.le.trans (min_le_right _ _)⟩
  have ha : (X i).kernelStart ≤ splittingStart (X i).time (δ i) 1 := by
    rw [htime]; exact hrows.kernel_start i
  have hJ : Icc (X i).kernelStart (X i).time ⊆ (X i).domain.regular := by
    rw [htime]; exact hrows.regular i
  have hq : Real.exp (-G / 4) / 2 ≤ Real.exp (-kernelPotential (X i).data.S.base.metric
      (X i).kernel t 0 (X i).data.basepoint x / 4) := by
    have h1 : Real.exp (-G / 4) ≤ Real.exp (-kernelPotential (X i).data.S.base.metric
        (X i).kernel t 0 (X i).data.basepoint x / 4) :=
      Real.exp_le_exp.mpr (by linarith only [hpot])
    linarith only [h1, Real.exp_pos (-G / 4)]
  have hpass' : ∀ r' ∈ Ioc (0 : ℝ) (1 / 10),
      twoCoordinateStoppingCost (X i).data.S.base.metric (X i).kernel (y i) t x
          (t - r' ^ 2) (t - σ * r' ^ 2) ≤
        (σ / r' ^ 2) * min
          (∫ v in (t - r' ^ 2)..(t - r' ^ 2 / 2), ∫ z,
            regularizedGradientLength (X i).data.S.base.metric (y i 0) 0 v z
              ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel t x v)
          (∫ v in (t - r' ^ 2)..(t - r' ^ 2 / 2), ∫ z,
            regularizedOrderedTwoJacobian (X i).data.S.base.metric (y i) 0 v z
              ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel t x v) := by
    intro r' hr'
    by_cases hlow : r' < rmin
    · have hh := hpass r' ⟨hr'.1, hlow⟩
      unfold twoCoordinateStoppingDefect at hh
      exact sub_nonpos.mp hh
    · exact (hstart E hdim (X i) htime (δ i) hδp' ha hJ (hrows.entropy i) (hrows.static i)
        (y i) (hrows.split i) t ht x hq r' ⟨not_lt.mp hlow, hr'.2⟩).2.2.le
  obtain ⟨B, hBn, hBs, hBd⟩ := hbranch E hdim (X i) htime (δ i) hδb' ha hJ
    (hrows.entropy i) (hrows.static i) (y i) (hrows.split i) t ht x hq hpass' r hr
  refine ⟨B, ?_, hBs.mono hη hηε, ?_⟩
  · rw [Matrix.det_of_isLowerTriangular B hBn.1, Fin.prod_univ_two]
    have h0 := hBd 0
    have h1 := hBd 1
    nlinarith only [h0, h1, hη4]
  · exact hstatic E hdim (X i) htime (δ i) hδs' ha hJ (hrows.static i) (y i)
      (hrows.split i) t ht x r hr σ ⟨hσ.1, hσε⟩ (hpass' r hr) B hBn.1 hBn.2.1 hBs

end RicciFlow.Bamler.Structure
