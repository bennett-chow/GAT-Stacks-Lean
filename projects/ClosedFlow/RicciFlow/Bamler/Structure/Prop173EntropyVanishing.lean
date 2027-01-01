/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FactorTenScaling
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegreeProof

/-! # Proposition 17.3 over the minimal centred entropy limit

Bamler III, arXiv:2009.03243v2, `Lem_improve_rrm_10` (TeX line 7078), last step of its
proof (line 7150). The factor-ten step uses from Chat C's centred static entropy limit
(`CentredSplitStaticEntropyLimitStatement`, E2″ with `entropy_zero`) only the
subsequence and the vanishing limit of the centred entropies; it uses none of the
metric, chart or kernel convergence fields. This file states exactly that content
(`CentredEntropyVanishingLimitStatement`, same hypotheses), projects it from the
existing statement (`centredEntropyVanishingLimit_of_centredLimit`), and reruns the
factor-ten step and the Proposition 17.3 frontier over it. The existing frontier
theorems are unchanged.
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

/-- A subsequence along which the centred entropies at every scale `Λ² ≥ 1` tend to
`0`. -/
structure CentredEntropyVanishingLimit (X : ℕ → ClosedUnitRicciSource.{u} E)
    (p : ∀ i, (X i).data.M) (s : ℕ → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The centred entropies at scale `Λ²` tend to `0`. -/
  entropy_tendsto_zero : ∀ Λ : ℝ, 1 ≤ Λ →
    Tendsto (fun i => pointedNashEntropy (X (subsequence i)).data.S.base.metric
      (X (subsequence i)).kernel (s (subsequence i) - Λ ^ 2) (s (subsequence i))
      (p (subsequence i))) atTop (𝓝 0)

/-- **Minimal centred entropy limit** (`Lem_improve_rrm_10`, line 7150). Same hypotheses
as `CentredSplitStaticEntropyLimitStatement`; the conclusion keeps only the subsequence
and the vanishing of the limit centred entropies. -/
def CentredEntropyVanishingLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
    Nonempty (CentredEntropyVanishingLimit X p (fun i => (z i).time))

/-- The existing centred static entropy limit gives the minimal one. -/
def CentredSplitStaticEntropyLimit.toEntropyVanishing {k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {p : ∀ i, (X i).data.M} {s : ℕ → ℝ} (Lim : CentredSplitStaticEntropyLimit k X y p s) :
    CentredEntropyVanishingLimit X p s where
  subsequence := Lim.subsequence
  strictMono := Lim.strictMono
  entropy_tendsto_zero Λ hΛ := Lim.entropy_zero Λ hΛ ▸ Lim.entropy_converges Λ hΛ

/-- **Projection from E2″ with `entropy_zero`.** -/
theorem centredEntropyVanishingLimit_of_centredLimit
    (h : CentredSplitStaticEntropyLimitStatement.{u} E) :
    CentredEntropyVanishingLimitStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  obtain ⟨Lim⟩ := h hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15
  exact ⟨Lim.toEntropyVanishing⟩

/-- **`Lem_improve_rrm_10`, line 7150, at `r = 1`**, from the minimal entropy limit. -/
theorem factorTenEntropyScaleUnit_of_entropyVanishing
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : CentredEntropyVanishingLimitStatement.{u} E) :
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
  have ht := Lim.entropy_tendsto_zero Λ hΛ
  have h0 := le_of_tendsto' ht (fun i => (hlt (Lim.subsequence i)).le)
  linarith

/-- **Proposition 17.3** over the slice charts, `Prop_eps_reg_codim_2`, the minimal
centred entropy limit and the cone-link charts. -/
theorem prop173_frontier_four'
    (hChart : SelectedFiberSliceChartStatement.{u, uE})
    (hCodim2 : EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : CentredEntropyVanishingLimitStatement.{u} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E) :
    Prop173Statement.{u} E :=
  prop173_frontier_three hChart (factorTenImprovement_of_children
    (factorTenEntropyScaleScaling (factorTenEntropyScaleUnit_of_entropyVanishing hCodim2 hLim)))
    hCharts

/-- **Proposition 17.3 in dimension four** with `Prop_eps_reg_codim_2` from the
good-region and cone-slice-limit children (the degree child is proved). -/
theorem prop173_frontier_goodCone (hdim : Module.finrank ℝ E = 4)
    (hChart : SelectedFiberSliceChartStatement.{u, uE})
    (hGood : CodimTwoGoodRegionStatementGen.{u} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E 4)
    (hLim : CentredEntropyVanishingLimitStatement.{u} E)
    (hCharts : TwoSplitConeLinkChartsStatement.{u} E) :
    Prop173Statement.{u} E :=
  prop173_frontier_four' hChart (epsRegCodimTwoDomain_frontierGoodCone hdim hGood hConeLimG)
    hLim hCharts

end RicciFlow.Bamler.Structure
