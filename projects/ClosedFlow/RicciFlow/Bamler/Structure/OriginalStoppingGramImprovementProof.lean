/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalRankOneGramImprovement
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointAssembly

/-! # The pair Gram improvement from the rank-one improvement

Bamler III, arXiv:2009.03243v2, `Prop_Transformation_Theorem`, induction step
`k = 2`. The rank-one improvement at a tolerance `κ ≪ η` is first run through the
radius continuation for the first shifted original coordinate, giving its
`κ`-strong normalized branch on `[r, 1]` at every passing radius `r`. The pair
improvement then rests on the named child
`OriginalPairGramImprovementOfStrongFirstStatement`, which receives this branch
as an extra hypothesis (calibration, mixed and last-diagonal estimates of
`Lem_transformation_estimates`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Matrix RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure

section First
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The first coordinate of a strong splitting pair is a strong rank-one map. -/
theorem IsStrongSplittingMap.firstCoordinate
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {T ε r : ℝ} {p : M}
    {y : Fin 2 → ℝ → M → ℝ} (hy : IsStrongSplittingMap g K T ε r p y) :
    IsStrongSplittingMap g K T ε r p (firstPoleCoordinate y) where
  smooth _ := hy.smooth 0
  heat _ := hy.heat 0
  gram i j := by
    have h : splittingGramError g K T ε r p (firstPoleCoordinate y) i j =
        splittingGramError g K T ε r p y 0 0 := by
      unfold splittingGramError
      simp only [firstPoleCoordinate, Subsingleton.elim i j, ite_true]
    rw [h]
    exact hy.gram 0 0
  mean _ := hy.mean 0

end First

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- **Rank-one branch (continuation output).** At every passing radius `r`, the
first shifted original coordinate has the `κ`-strong normalized branch on `[r, 1]`. -/
def OriginalRankOneStrongBranchStatement : Prop :=
  ∀ (A F : ℝ), ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 / 24 ∧
  ∀ κ ∈ Ioc (0 : ℝ) κ₀, ∃ σ₀ : ℝ, σ₀ ∈ Ioc (0 : ℝ) (1 / 2) ∧
  ∀ σ ∈ Ioc (0 : ℝ) σ₀, ∃ rmin : ℝ, rmin ∈ Ioc (0 : ℝ) (1 / 10) ∧
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 512 ∧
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
    let z := firstPoleCoordinate (poleShiftedCoordinates y t q)
    let M1 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedGradientLength g (y 0) 0 v x ∂conjugateKernelMeasure g X.kernel t q v
    let M2 := fun r : ℝ => ∫ v in (t - r ^ 2)..(t - r ^ 2 / 2), ∫ x,
      regularizedOrderedTwoJacobian g y 0 v x ∂conjugateKernelMeasure g X.kernel t q v
    ∀ r ∈ Ioc (0 : ℝ) rmin,
    (∀ r' ∈ Icc r (1 / 10 : ℝ),
      twoCoordinateStoppingCost g X.kernel y t q (t - r' ^ 2) (t - σ * r' ^ 2) ≤
        (σ / r' ^ 2) * min (M1 r') (M2 r')) →
    ∀ r' ∈ Icc r 1, ∃ B : Matrix (Fin 1) (Fin 1) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t κ r' q z) B ∧
      IsStrongSplittingMap g X.kernel t κ r' q (splittingLinearAction B z) ∧
      (∀ i j, transformedSplittingGramError g X.kernel t κ r' q z B i j ≤ κ) ∧
      (∀ i, 1 - κ < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) B‖ < 10 * Real.rpow r' (-κ)

/-- **Analytic child: the pair improvement given a strong first coordinate.**
The frozen pair improvement with the additional hypothesis that the first shifted
coordinate carries a `κ`-strong normalized branch on `[r, 1]`, where `κ` is chosen
after `η`. (Bamler III `Lem_transformation_estimates`, induction step `k = 2`:
calibration of the first row, mixed-gradient smallness, last-diagonal
interpolation.) It is implied by `OriginalStoppingGramImprovementStatement`. -/
def OriginalPairGramImprovementOfStrongFirstStatement : Prop :=
  ∀ (A F : ℝ), ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 20 ∧
  ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ κ₀ : ℝ, 0 < κ₀ ∧
  ∀ κ ∈ Ioc (0 : ℝ) κ₀, ∃ σ₀ : ℝ, σ₀ ∈ Ioc (0 : ℝ) (1 / 2) ∧
  ∀ σ ∈ Ioc (0 : ℝ) σ₀, ∃ rmin : ℝ, rmin ∈ Ioc (0 : ℝ) (1 / 10) ∧
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 512 ∧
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
    ∀ r ∈ Ioc (0 : ℝ) rmin,
    (∀ r' ∈ Icc r (1 / 10 : ℝ),
      twoCoordinateStoppingCost g X.kernel y t q (t - r' ^ 2) (t - σ * r' ^ 2) ≤
        (σ / r' ^ 2) * min (M1 r') (M2 r')) →
    (∀ r' ∈ Icc r 1, ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r' q z) B ∧
      IsStrongSplittingMap g X.kernel t η r' q (splittingLinearAction B z) ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r' q z B i j ≤ η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ < 10 * Real.rpow r' (-η)) →
    (∀ r' ∈ Icc r 1, ∃ B : Matrix (Fin 1) (Fin 1) ℝ,
      IsPositiveLowerGramNormalizer
        (averagedSplittingGram g X.kernel t κ r' q (firstPoleCoordinate z)) B ∧
      IsStrongSplittingMap g X.kernel t κ r' q
        (splittingLinearAction B (firstPoleCoordinate z)) ∧
      (∀ i j, transformedSplittingGramError g X.kernel t κ r' q
        (firstPoleCoordinate z) B i j ≤ κ) ∧
      (∀ i, 1 - κ < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) B‖ < 10 * Real.rpow r' (-κ)) →
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j < η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-η)

/-- **Rank-one continuation.** The strict rank-one improvement, the top reserve, the
closed endpoint and strict continuation below a scale give the `κ`-strong branch of
the first shifted coordinate on `[r, 1]` at every passing radius. -/
theorem originalRankOneStrongBranch_of_improvement
    (h1 : OriginalRankOneGramImprovementStatement.{u, uE}) :
    OriginalRankOneStrongBranchStatement.{u, uE} := by
  intro A F
  obtain ⟨κi, hκi, _hκicap, himp⟩ := h1 A F
  obtain ⟨κt, hκt, -, htop⟩ :=
    exists_strict_normalizedSplittingGram_on_upper_range.{uE, uE, u} 4
  obtain ⟨κc, hκc, -, hclosed⟩ :=
    exists_closed_strong_normalizedSplittingGram_at_endpoint.{uE, uE, u} 4
  let κ₀ := min (min κi κt) (min κc (1 / 24))
  have hκ₀i : κ₀ ≤ κi := (min_le_left _ _).trans (min_le_left _ _)
  have hκ₀t : κ₀ ≤ κt := (min_le_left _ _).trans (min_le_right _ _)
  have hκ₀c : κ₀ ≤ κc := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₀24 : κ₀ ≤ 1 / 24 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨κ₀, lt_min (lt_min hκi hκt) (lt_min hκc (by norm_num)), hκ₀24, ?_⟩
  intro η hη
  have hη24 : η ≤ 1 / 24 := hη.2.trans hκ₀24
  obtain ⟨σ₀, hσ₀, himp⟩ := himp η ⟨hη.1, hη.2.trans hκ₀i⟩
  refine ⟨σ₀, hσ₀, ?_⟩
  intro σ hσ
  obtain ⟨rmin, hrmin, δi, hδi, hδicap, himp⟩ := himp σ hσ
  refine ⟨rmin, hrmin, ?_⟩
  have hrmin1 : rmin < 1 := hrmin.2.trans_lt (by norm_num)
  have hL : 1 ≤ rmin⁻¹ := (one_le_inv₀ hrmin.1).mpr hrmin1.le
  obtain ⟨δt, hδt, hδtη, htop⟩ := htop η hη.1 (hη.2.trans hκ₀t) rmin⁻¹ hL
  let γ := min (1 / 10 : ℝ) δt
  have hγ : γ ∈ Ioc (0 : ℝ) (1 / 10) := ⟨lt_min (by norm_num) hδt, min_le_left _ _⟩
  have hγt : γ ≤ δt := min_le_right _ _
  have hγη : γ ≤ η := hγt.trans (hδtη.trans (by linarith only [hη.1]))
  have hγinv : 0 < γ⁻¹ := inv_pos.mpr hγ.1
  have hMpos : 0 < 2 + γ⁻¹ := by linarith only [hγinv]
  obtain ⟨δs, hδs, -, hshift⟩ :=
    exists_original_row_shifted_strong_splitting_threshold.{u, uE} A F hγ
  let δ₀ := min (min δi δs) (2 + γ⁻¹)⁻¹
  refine ⟨δ₀, lt_min (lt_min hδi hδs) (inv_pos.mpr hMpos),
    (min_le_left _ _).trans ((min_le_left _ _).trans hδicap), ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic y hy t ht q hq g z M1 M2 ρ hρ hpass
  have hδi' : δ ∈ Ioc (0 : ℝ) δi :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδs' : δ ∈ Ioc (0 : ℝ) δs :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδM : δ ≤ (2 + γ⁻¹)⁻¹ := hδ.2.trans (min_le_right _ _)
  have hδ512 : δ ≤ 1 / 512 := hδi'.2.trans hδicap
  have hz : IsStrongSplittingMap g X.kernel t γ 1 q z :=
    hshift E hdim X htime δ hδs' ha hJ hN hstatic 1 (firstPoleCoordinate y)
      hy.firstCoordinate t ht q hq
  have himp' := himp E hdim X htime δ hδi' ha hJ hN hstatic y hy t ht q hq
  have hρpos : 0 < ρ := hρ.1
  have hρ10 : ρ ≤ 1 / 10 := hρ.2.trans hrmin.2
  have hρ1 : ρ < 1 := hρ10.trans_lt (by norm_num)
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
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    constructor <;> linarith only [hv.1, hv.2, hδinv, ht.1, ht.2, hδ512]
  have hzs (i : Fin 1) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (z i)) (Icc (splittingStart t γ 1) t ×ˢ univ) :=
    ((hy.smooth 0).mono (prod_mono hfull Subset.rfl)).sub contMDiffOn_const
  have hzh (i : Fin 1) (v : ℝ) (hv : v ∈ Icc (splittingStart t γ 1) t) (x : X.data.M) :
      HasDerivWithinAt (fun s => z i s x) (sliceLaplacian g v (z i v) x)
        (Icc (splittingStart t γ 1) t) v := by
    have h := ((hy.heat 0 v (hfull hv) x).mono hfull).sub_const (y 0 t q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g v) (y 0 t q)
      (fun _ => (splitting_component_contMDiff (hy.smooth 0) (hfull hv)).mdifferentiableAt
        (by simp)) x).symm
  have hreg : Ioo (splittingStart t γ 1) t ⊆ X.domain.regular := fun v hv =>
    hJ' ⟨has.trans hv.1.le, hv.2.le.trans ht0⟩
  have hcar : Icc (splittingStart t γ 1) t ⊆ X.domain.carrier := fun v hv =>
    X.domain.regular_subset (hJ' ⟨has.trans hv.1, hv.2.trans ht0⟩)
  have htop' := htop γ hγ.1 hγt E E X.data.M 𝓘(ℝ, E) hdim X.data.S X.data.isSolution
    X.kernel X.kernelStart 0 t 1 hK hg has ht0 one_pos hreg hcar q 1 z hzs hzh hz
  have hclosed' := hclosed η hη.1 (hη.2.trans hκ₀c) γ hγ.1 (hγt.trans hδtη) E E X.data.M
    𝓘(ℝ, E) hdim X.data.S X.data.isSolution X.kernel X.kernelStart 0 t ρ 1 hK hg has ht0
    hρpos hρ1.le hreg hcar q 1 z hzs hzh hz
  have hWρ := weak_branch_of_closed_endpoint_and_strict_improvement
    (W := fun r => ∃ B : Matrix (Fin 1) (Fin 1) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η ≤ B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) B‖ ≤ 10 * Real.rpow (r / 1) (-η))
    (P := fun r => ∃ B : Matrix (Fin 1) (Fin 1) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      IsStrongSplittingMap g X.kernel t η r q (splittingLinearAction B z) ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j ≤ η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) B‖ < 10 * Real.rpow r (-η))
    (Q := fun r => ∃ B : Matrix (Fin 1) (Fin 1) ℝ,
      IsPositiveLowerGramNormalizer (averagedSplittingGram g X.kernel t η r q z) B ∧
      (∀ i j, transformedSplittingGramError g X.kernel t η r q z B i j < η) ∧
      (∀ i, 1 - η < B i i) ∧
      ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) B‖ < 10 * Real.rpow (r / 1) (-η))
    hρ.2 ?top ?closed ?imp ?below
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
      (fun r' hr' => hpass r' ⟨hs.1.le.trans hr'.1, hr'.2⟩) hP
    exact ⟨B, hB, herr, hdiag, by simpa only [div_one] using hnorm⟩
  case below =>
    intro s hs hQ
    obtain ⟨B, hB⟩ := hQ
    obtain ⟨σ', hσ', hbr⟩ := exists_strict_normalizedSplittingGram_below_scale g X.kernel
      X.kernelStart 0 t q γ η ρ 1 1 z hK hg hγ.1 hγη (by linarith only [hη24]) hρpos hρ1.le
      has ht0 hzs s ⟨hs.1, hs.2.trans hrmin1.le⟩ B hB
    refine ⟨σ', hσ', fun r hr => ?_⟩
    obtain ⟨C, h1, h2, h3, h4⟩ := hbr r hr
    exact ⟨C, h1, fun i j => (h2 i j).le, fun i => (h3 i).le, h4.le⟩
  obtain ⟨-, Aρ, -, -, -, -, -, -, hbrρ⟩ := hclosed' ρ ⟨le_rfl, hρ1⟩ hWρ
  intro r hr
  obtain ⟨B, h1, h2, h3, h4, h5, -⟩ := hbrρ r hr
  exact ⟨B, h1, h2, h3, h4, by simpa only [div_one] using h5⟩

/-- The pair improvement assembled from the rank-one improvement and the analytic
child. -/
theorem originalStoppingGramImprovement_of_rankOne_of_strongFirst
    (h1 : OriginalRankOneGramImprovementStatement.{u, uE})
    (h2 : OriginalPairGramImprovementOfStrongFirstStatement.{u, uE}) :
    OriginalStoppingGramImprovementStatement.{u, uE} := by
  intro A F
  obtain ⟨η₀, hη₀, hη₀cap, h2⟩ := h2 A F
  obtain ⟨κ₁, hκ₁, -, hb⟩ := originalRankOneStrongBranch_of_improvement h1 A F
  refine ⟨η₀, hη₀, hη₀cap, ?_⟩
  intro η hη
  obtain ⟨κ₂, hκ₂, h2⟩ := h2 η hη
  let κ := min κ₁ κ₂
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  obtain ⟨σ₁, hσ₁, hb⟩ := hb κ ⟨hκ, min_le_left _ _⟩
  obtain ⟨σ₂, hσ₂, h2⟩ := h2 κ ⟨hκ, min_le_right _ _⟩
  refine ⟨min σ₁ σ₂, ⟨lt_min hσ₁.1 hσ₂.1, (min_le_left _ _).trans hσ₁.2⟩, ?_⟩
  intro σ hσ
  obtain ⟨r₁, hr₁, δ₁, hδ₁, -, hb⟩ := hb σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩
  obtain ⟨r₂, hr₂, δ₂, hδ₂, hδ₂cap, h2⟩ := h2 σ ⟨hσ.1, hσ.2.trans (min_le_right _ _)⟩
  refine ⟨min r₁ r₂, ⟨lt_min hr₁.1 hr₂.1, (min_le_left _ _).trans hr₁.2⟩,
    min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_right _ _).trans hδ₂cap, ?_⟩
  intro E _ _ _ hdim X htime δ hδ ha hJ hN hstatic y hy t ht q hq g z M1 M2 r hr hpass hbr
  have hb' := hb E hdim X htime δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ ha hJ hN hstatic
    y hy t ht q hq r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ hpass
  exact h2 E hdim X htime δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩ ha hJ hN hstatic
    y hy t ht q hq r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩ hpass hbr hb'

/- The analytic child `OriginalPairGramImprovementOfStrongFirstStatement` is proved as
`originalPairGramImprovementOfStrongFirst` in `OriginalPairGramImprovementProof.lean`. -/

end RicciFlow.Bamler.Structure
