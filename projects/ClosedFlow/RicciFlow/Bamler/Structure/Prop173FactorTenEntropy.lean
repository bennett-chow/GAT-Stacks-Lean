/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitCentred
import RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo
import RicciFlow.Bamler.Structure.Prop173FloorChordsProof

/-! # The factor-ten entropy scale from the centred static entropy limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_improve_rrm_10`
(line 7078), last step of its proof (line 7150).

* `FactorTenEntropyScaleUnitStatement`: `FactorTenEntropyScaleStatement` at `r = 1`.
* `factorTenEntropyScaleUnit_of_centredLimit`: the unit statement, by contradiction,
  from `CentredSplitStaticEntropyLimitStatement` and `EpsRegCodimTwoDomainStatement`
  (through `workingAssumptionTwo_of_children`). Violating rows with `ε ≤ εbar i → 0`
  and `D i = i + 1` have a limit whose centred entropies at scale `Λ²` tend to `0`,
  while each of them is `< -η`.
* `FactorTenEntropyScaleScalingStatement`: the parabolic rescaling from `r = 1` to
  every `r > 0`; it is a named child here.
* The composites down to `Prop173Statement`.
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

/-- **`FactorTenEntropyScaleStatement` at `r = 1`.** Literally the frozen statement
with the binder `r` and `0 < r` removed and `r` replaced by `1`, normalized:
`100 * 1 ^ 2 = 100`, `1 ^ 2 = 1`, `D * 1 = D`, `(Λ * 1) ^ 2 = Λ ^ 2`. -/
def FactorTenEntropyScaleUnitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → ∀ Y η Λ : ℝ, 0 < η → 1 ≤ Λ →
  ∃ D εbar : ℝ, 0 < D ∧ 0 < εbar ∧ εbar ≤ 1 / 100 ∧ εbar * Λ ^ 2 ≤ 1 ∧
  ∀ ε ∈ Ioc (0 : ℝ) εbar,
  ∀ (X : ClosedUnitRicciSource.{u} E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : Fin 2 → ℝ → X.data.M → ℝ) (w : ℝ → X.data.M → ℝ≥0∞) (T₀ : ℝ) (L : ℝ≥0∞),
    let g := fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e
    ∀ z : RegularTimeTwoScalarFiber (n := 2) g (y 0) (y 1) w T₀ L,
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
    ∀ (q : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second})
      (B : Matrix (Fin 2) (Fin 2) ℝ),
    B.det ≠ 0 →
    Icc (splittingStart z.time ε 1) (z.time + 100) ⊆ X.domain.regular →
    X.kernelStart ≤ splittingStart z.time ε 1 → z.time + 100 ≤ X.time →
    (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
      (Icc (splittingStart z.time ε 1) (z.time + 1) ×ˢ univ)) →
    (∀ j, ∀ s ∈ Icc (splittingStart z.time ε 1) (z.time + 1), ∀ x,
      HasDerivWithinAt (fun s => y j s x) (sliceLaplacian X.data.S.base.metric s (y j s) x)
        (Icc (splittingStart z.time ε 1) (z.time + 1)) s) →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart z.time ε 1)
      z.time q.1.1 →
    ENNReal.ofReal 1 ≤ curvatureRadius X.data.S q.1.1 z.time →
    IsStrongSplittingMap X.data.S.base.metric X.kernel z.time ε 1 q.1.1
      (splittingLinearAction B (poleShiftedCoordinates y z.time q.1.1)) →
    IsScaleNormalizedAlmostStatic X.data.S X.kernel z.time ε 1 q.1.1 →
    (∀ p : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second},
      riemannianEDistOf gFiber q p < ENNReal.ofReal D →
      ENNReal.ofReal (1 / 2) ≤ curvatureRadius X.data.S p.1.1 z.time) →
    -η ≤ pointedNashEntropy X.data.S.base.metric X.kernel (z.time - Λ ^ 2)
      z.time q.1.1

/-- **Child (parabolic rescaling, `r = 1` to every `r > 0`).** The unit form of the
factor-ten entropy statement implies the form at every scale `r > 0`. In the source
this is the parabolic rescaling by `r⁻²` of the flow, the kernel, the splitting map
(with `B` absorbing the factor `r⁻¹`), the almost-static condition, the curvature
radius, and the regular fiber with its intrinsic distance. -/
def FactorTenEntropyScaleScalingStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  FactorTenEntropyScaleUnitStatement.{u} E → FactorTenEntropyScaleStatement.{u} E

/-- **`Lem_improve_rrm_10`, line 7150, at `r = 1`**, from the centred static entropy
limit: along violating rows the centred entropies at scale `Λ²` converge to `0`. -/
theorem factorTenEntropyScaleUnit_of_centredLimit
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} E) :
    FactorTenEntropyScaleUnitStatement.{u} E := by
  intro hdim Y η Λ hη hΛ
  by_contra hne
  simp only [not_exists, not_and, not_forall, not_le, exists_prop] at hne
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  set D : ℕ → ℝ := fun i => (i : ℝ) + 1 with hDdef
  set εb : ℕ → ℝ := fun i => 1 / (100 * Λ ^ 2) * (1 / ((i : ℝ) + 1)) with hεbdef
  have hεbpos : ∀ i, 0 < εb i := fun i => by positivity
  have hεbΛ : ∀ i, εb i * Λ ^ 2 ≤ 1 / 100 := by
    intro i
    have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    calc εb i * Λ ^ 2 = 1 / 100 * (1 / ((i : ℝ) + 1)) := by
          simp only [hεbdef]; field_simp
      _ ≤ 1 / 100 * 1 := by gcongr
      _ = 1 / 100 := mul_one _
  have hεb100 : ∀ i, εb i ≤ 1 / 100 := fun i =>
    (le_mul_of_one_le_right (hεbpos i).le hΛ2).trans (hεbΛ i)
  have key := fun i : ℕ => hne (D i) (εb i) (by positivity) (hεbpos i) (hεb100 i)
    ((hεbΛ i).trans (by norm_num))
  choose ε hε X e y w T₀ L z q B hB hreg hstart htime hsmooth hheat hN hrad hsplit
    hstatic hfloor hlt using key
  have hεb0 : Tendsto εb atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (100 * Λ ^ 2))
    rw [mul_zero] at h
    exact h
  have hδ0 : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun i => (hε i).1.le) (fun i => (hε i).2) hεb0
  have hD : Tendsto D atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨Lim⟩ := hLim hdim (workingAssumptionTwo_of_children hCodim2) Y X e y w T₀ L z
    (fun i => (q i).1.1) B ε D (fun i => (hε i).1) hδ0 (fun i => (hε i).2.trans (hεb100 i))
    hD hB hreg hstart htime hsmooth hheat hN hrad hsplit hstatic
    (fun i => ⟨q i, rfl, hfloor i⟩)
  have ht := Lim.entropy_converges Λ hΛ
  rw [Lim.entropy_zero Λ hΛ] at ht
  have h0 := le_of_tendsto' ht (fun i => (hlt (Lim.subsequence i)).le)
  linarith

/-- The factor-ten entropy scale over the rescaling child and the centred limit. -/
theorem factorTenEntropyScale_of_centredLimit
    (hScale : FactorTenEntropyScaleScalingStatement.{u} E)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} E) :
    FactorTenEntropyScaleStatement.{u} E :=
  hScale (factorTenEntropyScaleUnit_of_centredLimit hCodim2 hLim)

/-- **`Lem_improve_rrm_10`** over the rescaling child and the centred limit. -/
theorem factorTenImprovement_of_centredLimit
    (hScale : FactorTenEntropyScaleScalingStatement.{u} E)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} E) :
    FactorTenImprovementStatement.{u} E :=
  factorTenImprovement_of_children (factorTenEntropyScale_of_centredLimit hScale hCodim2 hLim)

/-- **Proposition 17.3** over the slice charts, the rescaling child, `Prop_eps_reg_codim_2`,
the centred static entropy limit and the cone-limit charts. -/
theorem prop173_frontier_centred
    (hChart : SelectedFiberSliceChartStatement.{u, uE})
    (hScale : FactorTenEntropyScaleScalingStatement.{u} E)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E) :
    Prop173Statement.{u} E :=
  prop173_frontier_three hChart (factorTenImprovement_of_centredLimit hScale hCodim2 hLim)
    hCharts

end RicciFlow.Bamler.Structure
