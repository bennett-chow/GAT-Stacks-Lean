/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitAlmostCone

/-! # The row-maximal static slice closed over four children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (line 5742), first paragraph: after passing to a
subsequence, the regular part `R_t` of the `𝔽`-limit at the slice time `-τ∞`
is presented by Bamler's diagonal charts (Bamler II, Theorems 9.31 and 9.58),
and the potentials, splitting maps and conjugate measures converge on it.

The frozen statement `RowMaximalStaticSliceStatement` is closed here over four
named children:

1. **presentation** (`RowSlicePresentationStatement`): a `RowSlicePresentation`
   of the slices, namely a smooth Riemannian four-manifold with charts into the
   rows, parabolic smooth convergence to a static metric, convergence of the
   potentials, compact-test convergence of the conjugate measures, and the
   uniform row-side covering: row points with `r_Rm ≥ ρ` and potential `≤ G`
   are eventually chart images of one compact set (Bamler II, Theorem 9.58);
2. **Ricci flatness** (`RowSliceRicciFlatStatement`): the static limit metric of
   every presentation is Ricci flat (`∂_σ g = -2 Ric` along the rows, and the
   limit is independent of `σ`);
3. **splitting** (`RowSliceSplittingStatement`): there is a presentation along
   which the splitting maps converge, and the limit coordinates split the limit
   locally and isometrically off `ℝ^k`;
4. **row tail** (`RowSliceTailStatement`): the conjugate measures of the slices
   give uniformly small mass to `{r_Rm < ρ} ∪ {f > G}` (Bamler III,
   quantitative stratification with `k = n - 2`, and the Gaussian bounds).

The mass-one half of `IsRowMaximal` is proved here from the covering, the
compact-test convergence and the row tail
(`one_le_measure_univ_of_tendsto_compact_tests`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## A generic lower mass bound from compact tests -/

/-- If measures of mass at most one converge to `μ` against compactly supported
`[0,1]`-valued tests, and for every `ε > 0` one compact set eventually carries
mass `1 - ε` of them, then `μ` has mass at least one. -/
theorem one_le_measure_univ_of_tendsto_compact_tests {U : Type*} [TopologicalSpace U]
    [T2Space U] [LocallyCompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (μ : Measure U) [IsLocallyFiniteMeasure μ]
    (ν : ℕ → Measure U) (hν : ∀ i, ν i Set.univ ≤ 1)
    (hconv : ∀ h : CompactlySupportedContinuousMap U ℝ, 0 ≤ h → (∀ x, h x ≤ 1) →
      Tendsto (fun i => ∫ x, h x ∂ν i) atTop (nhds (∫ x, h x ∂μ)))
    (hcover : ∀ ε : ℝ, 0 < ε → ∃ K : Set U, IsCompact K ∧
      ∀ᶠ i in atTop, ENNReal.ofReal (1 - ε) ≤ ν i K) :
    1 ≤ μ Set.univ := by
  by_contra hlt
  push Not at hlt
  have hfin : μ Set.univ ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
  set r := (μ Set.univ).toReal with hr
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
    simpa [hr] using this
  have hμ : μ Set.univ = ENNReal.ofReal r := (ENNReal.ofReal_toReal hfin).symm
  set ε := (1 - r) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨K, hKc, hK⟩ := hcover ε hεpos
  obtain ⟨f, hf1, -, hfc, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hKc isClosed_empty (disjoint_empty K)
  let h : CompactlySupportedContinuousMap U ℝ := ⟨f, hfc⟩
  have hh0 : 0 ≤ h := fun x => (hf01 x).1
  have hh1 : ∀ x, h x ≤ 1 := fun x => (hf01 x).2
  have hind : ∀ x, K.indicator 1 x ≤ ENNReal.ofReal (h x) := by
    intro x
    by_cases hx : x ∈ K
    · have : h x = 1 := hf1 hx
      simp [hx, this]
    · simp [hx]
  have hrow : ∀ᶠ i in atTop, 1 - ε ≤ ∫ x, h x ∂ν i := by
    filter_upwards [hK] with i hi
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh0)
      f.continuous.aestronglyMeasurable]
    have hle : ∫⁻ x, ENNReal.ofReal (h x) ∂ν i ≤ 1 := by
      calc ∫⁻ x, ENNReal.ofReal (h x) ∂ν i ≤ ∫⁻ _, 1 ∂ν i := by
            refine lintegral_mono fun x => ?_
            exact ENNReal.ofReal_le_one.mpr (hh1 x)
        _ = ν i Set.univ := by simp
        _ ≤ 1 := hν i
    have hge : ENNReal.ofReal (1 - ε) ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂ν i := by
      calc ENNReal.ofReal (1 - ε) ≤ ν i K := hi
        _ = ∫⁻ x, K.indicator 1 x ∂ν i :=
          (lintegral_indicator_one hKc.isClosed.measurableSet).symm
        _ ≤ _ := lintegral_mono hind
    have := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hle) hge
    rwa [ENNReal.toReal_ofReal (by rw [hε]; linarith)] at this
  have hμh : 1 - ε ≤ ∫ x, h x ∂μ := ge_of_tendsto (hconv h hh0 hh1) hrow
  have hint : Integrable h μ := f.continuous.integrable_of_hasCompactSupport hfc
  have hup : ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal r := by
    calc ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal (∫ x, h x ∂μ) := ENNReal.ofReal_le_ofReal hμh
      _ = ∫⁻ x, ENNReal.ofReal (h x) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hh0)
      _ ≤ ∫⁻ _, 1 ∂μ := by
          refine lintegral_mono fun x => ?_
          exact ENNReal.ofReal_le_one.mpr (hh1 x)
      _ = ENNReal.ofReal r := by simp [hμ]
  have := (ENNReal.ofReal_le_ofReal_iff hr0).mp hup
  rw [hε] at this
  linarith

/-! ## The presentation of the slices -/

/-- A diagonal presentation of the regular part of the limit slice: the fields of
`SplitStaticLimit` without the splitting coordinates, Ricci flatness and the
local splitting, together with the uniform row-side covering. -/
structure RowSlicePresentation (X : ℕ → ClosedUnitRicciSource.{u} E) (t : ℕ → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The limit `W∞` of the row entropies. -/
  entropy : ℝ
  /-- The limit is tied to the given rows. -/
  entropy_converges : Tendsto (fun i => (X (subsequence i)).entropy) atTop (𝓝 entropy)
  /-- The limit age of the slices. -/
  age : ℝ
  /-- The age is positive. -/
  age_pos : 0 < age
  /-- The slice ages converge. -/
  age_converges : Tendsto (fun i => (X (subsequence i)).time - t (subsequence i)) atTop
    (𝓝 age)
  /-- The regular part of the limit slice. -/
  Limit : Type u
  [topology : TopologicalSpace Limit]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
  [smooth : IsManifold (𝓡 4) ∞ Limit]
  [t2 : T2Space Limit]
  [sigmaCompact : SigmaCompactSpace Limit]
  /-- The static limit metric. -/
  metric : SmoothRiemannianMetric (𝓡 4) Limit
  /-- The limit potential `f∞` on the slice. -/
  potential : Limit → ℝ
  /-- The limit potential is smooth. -/
  potential_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ potential
  /-- The open chart domains. -/
  domain : ℕ → Set Limit
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the limit. -/
  exhausts : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows. -/
  chart : ∀ i, Limit → (X (subsequence i)).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- On its domain each chart is a measurable embedding. -/
  chart_embedding : ∀ i, letI : MeasurableSpace Limit := borel Limit
    MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Parabolic smooth convergence to the static limit metric. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (subsequence i)).data.S.base.metric
          (t (subsequence i)) (chart i) c)
        (limitMetricCoord metric c)
  /-- Smooth convergence of the potentials on the slice. -/
  potential_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => kernelPotential (X (subsequence i)).data.S.base.metric
        (X (subsequence i)).kernel (t (subsequence i)) (X (subsequence i)).time
        (X (subsequence i)).data.basepoint (chart i (c.symm z)))
      (fun z => potential (c.symm z))
  /-- Compact-test convergence of the actual row conjugate measures on the slice. -/
  tests : ∀ h : CompactlySupportedContinuousMap Limit ℝ, 0 ≤ h → (∀ x, h x ≤ 1) →
    letI : MeasurableSpace Limit := borel Limit
    Tendsto (fun i => ∫ x, h x ∂(Measure.map Subtype.val
      ((conjugateKernelMeasure (X (subsequence i)).data.S.base.metric
        (X (subsequence i)).kernel (X (subsequence i)).time
        (X (subsequence i)).data.basepoint (t (subsequence i))).comap
          ((domain i).domRestrict (chart i))))) atTop
      (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure (𝓡 4) Limit metric).withDensity
        fun x => ENNReal.ofReal ((4 * Real.pi * age)⁻¹ ^ 2 * Real.exp (-potential x)))))
  /-- Uniform row-side covering: row points at the slices with curvature radius at
  least `ρ` and potential at most `G` are eventually chart images of one compact set. -/
  covers : ∀ ρ : ℝ, 0 < ρ → ∀ G : ℝ, ∃ K : Set Limit, IsCompact K ∧
    ∀ᶠ i in atTop, ∀ x : (X (subsequence i)).data.M,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (subsequence i)).data.S x (t (subsequence i)) →
      kernelPotential (X (subsequence i)).data.S.base.metric (X (subsequence i)).kernel
        (t (subsequence i)) (X (subsequence i)).time (X (subsequence i)).data.basepoint x ≤ G →
      ∃ z ∈ K, z ∈ domain i ∧ chart i z = x

attribute [instance] RowSlicePresentation.topology RowSlicePresentation.charts
  RowSlicePresentation.smooth RowSlicePresentation.t2 RowSlicePresentation.sigmaCompact

namespace RowSlicePresentation
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}

/-- Limit coordinates on a presentation: smooth, limits of the row splitting maps
on the slices, and splitting the limit metric locally and isometrically off `ℝ^k`
(the last three fields of `SplitStaticLimit`). -/
def IsSplitBy {k : ℕ} (P : RowSlicePresentation X t) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (coordinate : Fin k → P.Limit → ℝ) : Prop :=
  (∀ a, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (coordinate a)) ∧
  (∀ a : Fin k, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) P.Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => y (P.subsequence i) a (t (P.subsequence i)) (P.chart i (c.symm z)))
      (fun z => coordinate a (c.symm z))) ∧
  ∀ x : P.Limit, ∃ V : Set (EuclideanSpace ℝ (Fin (4 - k)) ×
      EuclideanSpace ℝ (Fin k)), IsOpen V ∧
    ∃ ψ : EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k) → P.Limit,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4) ∞
        ψ V ∧ InjOn ψ V ∧ IsOpen (ψ '' V) ∧ x ∈ ψ '' V ∧
      (∀ z ∈ V, Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4) ψ z)) ∧
      (∀ z ∈ V, ∀ a, coordinate a (ψ z) = z.2 a) ∧
      (∀ z ∈ V, ∀ v w : EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k),
        P.metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (0, v.2))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        P.metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (v.1, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (0, w.2)) = 0) ∧
      (∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 →
        ∀ v w : EuclideanSpace ℝ (Fin (4 - k)),
        P.metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (w, 0)) =
          P.metric.inner (ψ z')
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z' (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z' (w, 0)))

/-- The static split limit of a presentation with split coordinates and a Ricci
flat metric. -/
def toSplitStaticLimit {k : ℕ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    (P : RowSlicePresentation X t) (coordinate : Fin k → P.Limit → ℝ)
    (hsplit : P.IsSplitBy y coordinate) (hric : ∀ x : P.Limit, metricRicciAt P.metric x = 0) :
    SplitStaticLimit k X y t where
  subsequence := P.subsequence
  strictMono := P.strictMono
  entropy := P.entropy
  entropy_converges := P.entropy_converges
  age := P.age
  age_pos := P.age_pos
  age_converges := P.age_converges
  Limit := P.Limit
  metric := P.metric
  potential := P.potential
  coordinate := coordinate
  potential_smooth := P.potential_smooth
  coordinate_smooth := hsplit.1
  domain := P.domain
  domain_open := P.domain_open
  exhausts := P.exhausts
  chart := P.chart
  chart_smooth := P.chart_smooth
  chart_embedding := P.chart_embedding
  metric_converges := P.metric_converges
  potential_converges := P.potential_converges
  coordinate_converges := hsplit.2.1
  tests := P.tests
  ricci_flat := hric
  local_split := hsplit.2.2

end RowSlicePresentation

/-! ## The four children -/

/-- **Child 1 (diagonal presentation, Bamler II Theorems 9.31 and 9.58).** The
slices of the almost-cone rows have a presentation with the uniform row-side
covering. -/
def RowSlicePresentationStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  KernelSlabPairLimit X hrows.hasRegularKernelSlab →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    Nonempty (RowSlicePresentation X t)

/-- **Child 2 (Ricci flatness).** The static limit metric of every presentation of
the slices of split static rows is Ricci flat. -/
def RowSliceRicciFlatStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ P : RowSlicePresentation X t, ∀ x : P.Limit, metricRicciAt P.metric x = 0

/-- **Child 3 (splitting).** Given a presentation of the slices of split static
rows, some presentation carries limit coordinates of the splitting maps that split
the limit locally isometrically off `ℝ^k` (pass to a further subsequence). -/
def RowSliceSplittingStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  RowSlicePresentation X t →
    ∃ P : RowSlicePresentation X t, ∃ coordinate : Fin k → P.Limit → ℝ,
      P.IsSplitBy y coordinate

/-- **Child 4 (row tail), REVISE: circular as stated.** The conjugate measures of
the slices of split static rows give eventually uniformly small mass to the points
with small curvature radius or large potential. Without the working assumption this
is only available through Prop 17.1 itself; use `RowSliceTailWAStatement`. Kept
unchanged because it is frozen. -/
def RowSliceTailStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℝ, ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ ∨
        G < kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
          (X i).data.basepoint x} ≤ ENNReal.ofReal ε

/-- **Child 4′ (row tail under the working assumption).** As
`RowSliceTailStatement`, assuming in addition `WorkingAssumptionStatement E Δ`
with `3 ≤ Δ`. Source: Bamler III, `Thm_SS_dimension_bound_limit`(b) together with
`Prop_Quantitative_Strat_preliminary` (arXiv:2009.03243v2). -/
def RowSliceTailWAStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k Δ : ℕ) : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E Δ → 3 ≤ Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℝ, ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ ∨
        G < kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
          (X i).data.basepoint x} ≤ ENNReal.ofReal ε

/-! ## Assembly -/

/-- The slices of split static rows with ages in `[1, 2]` lie in the kernel slabs. -/
theorem SplitStaticRows.slice_mem_slab {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) :
    (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time := by
  have hδ := hrows.tolerance_pos i
  have h4 : 4 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith [hrows.tolerance_le i]
  have hks := hrows.kernel_start i
  simp only [splittingStart, one_pow, mul_one] at hks
  have ha := hage i
  constructor
  · linarith [ha.2]
  · linarith [ha.1]

namespace RowSlicePresentation
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}

/-- Mass one and the row-side maximality of the static split limit of a
presentation, given the row tail bound. -/
theorem isRowMaximal_toSplitStaticLimit {k : ℕ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    (P : RowSlicePresentation X t) (coordinate : Fin k → P.Limit → ℝ)
    (hsplit : P.IsSplitBy y coordinate) (hric : ∀ x : P.Limit, metricRicciAt P.metric x = 0)
    (hslice : ∀ i, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℝ, ∀ᶠ i in atTop,
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)
        {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ ∨
          G < kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
            (X i).data.basepoint x} ≤ ENNReal.ofReal ε) :
    (P.toSplitStaticLimit coordinate hsplit hric).IsRowMaximal := by
  let L := P.toSplitStaticLimit coordinate hsplit hric
  unfold SplitStaticLimit.IsRowMaximal
  refine ⟨le_antisymm (L.gaussianMeasure_univ_le_one hslice) ?_, ?_⟩
  · let : MeasurableSpace L.Limit := borel L.Limit
    have : BorelSpace L.Limit := ⟨rfl⟩
    have : SecondCountableTopology L.Limit :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) L.Limit
    have : TopologicalSpace.MetrizableSpace L.Limit := Manifold.metrizableSpace (𝓡 4) L.Limit
    have : LocallyCompactSpace L.Limit := Manifold.locallyCompact_of_finiteDimensional (𝓡 4)
    have := riemannianVolumeMeasure_isLocallyFiniteMeasure (I := 𝓡 4) (M := L.Limit) L.metric
    have hcont : Continuous fun x => (4 * Real.pi * L.age)⁻¹ ^ 2 * Real.exp (-L.potential x) :=
      continuous_const.mul (Real.continuous_exp.comp L.potential_smooth.continuous.neg)
    have : IsLocallyFiniteMeasure L.gaussianMeasure :=
      IsLocallyFiniteMeasure.withDensity_ofReal hcont
    refine one_le_measure_univ_of_tendsto_compact_tests L.gaussianMeasure _ (fun i => ?_)
      L.tests ?_
    · have hP := (X (L.subsequence i)).isKernel.isProbabilityMeasure_conjugate
        (hslice (L.subsequence i)).1 (hslice (L.subsequence i)).2 le_rfl
        (X (L.subsequence i)).data.basepoint
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
        (L.chart_embedding i).comap_apply]
      exact prob_le_one
    · intro ε hε
      obtain ⟨ρ, hρ, G, hev⟩ := htail ε hε
      obtain ⟨K, hK, hcov⟩ := P.covers ρ hρ G
      have hKL : IsCompact (K : Set L.Limit) := hK
      refine ⟨K, hKL, ?_⟩
      filter_upwards [P.strictMono.tendsto_atTop.eventually hev, hcov] with i hi hci
      have hP := (X (P.subsequence i)).isKernel.isProbabilityMeasure_conjugate
        (hslice (P.subsequence i)).1 (hslice (P.subsequence i)).2 le_rfl
        (X (P.subsequence i)).data.basepoint
      let : MeasurableSpace P.Limit := borel P.Limit
      have : BorelSpace P.Limit := ⟨rfl⟩
      change ENNReal.ofReal (1 - ε) ≤ (Measure.map Subtype.val
        ((conjugateKernelMeasure (X (P.subsequence i)).data.S.base.metric
          (X (P.subsequence i)).kernel (X (P.subsequence i)).time
          (X (P.subsequence i)).data.basepoint (t (P.subsequence i))).comap
            ((P.domain i).domRestrict (P.chart i)))) K
      rw [Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet,
        (P.chart_embedding i).comap_apply]
      set ν := conjugateKernelMeasure (X (P.subsequence i)).data.S.base.metric
        (X (P.subsequence i)).kernel (X (P.subsequence i)).time
        (X (P.subsequence i)).data.basepoint (t (P.subsequence i)) with hν
      set r := fun x => curvatureRadius (X (P.subsequence i)).data.S x (t (P.subsequence i))
        with hr
      set f := fun x => kernelPotential (X (P.subsequence i)).data.S.base.metric
        (X (P.subsequence i)).kernel (t (P.subsequence i)) (X (P.subsequence i)).time
        (X (P.subsequence i)).data.basepoint x with hf
      have hsub : {x | ENNReal.ofReal ρ ≤ r x ∧ f x ≤ G} ⊆
          (P.domain i).domRestrict (P.chart i) '' (Subtype.val ⁻¹' K) := by
        rintro x ⟨h1, h2⟩
        obtain ⟨z, hzK, hzd, hzx⟩ := hci x h1 h2
        exact ⟨⟨z, hzd⟩, hzK, hzx⟩
      have hunion : (univ : Set (X (P.subsequence i)).data.M) ⊆
          {x | ENNReal.ofReal ρ ≤ r x ∧ f x ≤ G} ∪
            {x | r x < ENNReal.ofReal ρ ∨ G < f x} := by
        intro x _
        by_cases h1 : ENNReal.ofReal ρ ≤ r x
        · by_cases h2 : f x ≤ G
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inr (not_le.mp h2))
        · exact Or.inr (Or.inl (not_le.mp h1))
      calc ENNReal.ofReal (1 - ε) ≤ 1 - ENNReal.ofReal ε := by
            rw [ENNReal.ofReal_sub _ hε.le, ENNReal.ofReal_one]
        _ ≤ ν {x | ENNReal.ofReal ρ ≤ r x ∧ f x ≤ G} := by
            rw [tsub_le_iff_right]
            calc (1 : ℝ≥0∞) = ν univ := measure_univ.symm
              _ ≤ ν ({x | ENNReal.ofReal ρ ≤ r x ∧ f x ≤ G} ∪
                  {x | r x < ENNReal.ofReal ρ ∨ G < f x}) := measure_mono hunion
              _ ≤ _ := measure_union_le _ _
              _ ≤ _ := add_le_add_right hi _
        _ ≤ _ := measure_mono hsub
  · intro ρ hρ G x hx hG
    obtain ⟨K, hK, hcov⟩ := P.covers ρ hρ G
    exact ⟨K, hK, hcov.mono fun i hi => hi (x i) (hx i) (hG i)⟩

end RowSlicePresentation

/-- **The row-maximal static slice closed over its four children.** -/
theorem rowMaximalStaticSlice_of_children {k Δ : ℕ}
    (hpres : RowSlicePresentationStatement.{u} E k Δ)
    (hric : RowSliceRicciFlatStatement.{u} E k)
    (hsplit : RowSliceSplittingStatement.{u} E k)
    (htail : RowSliceTailStatement.{u} E k) :
    RowMaximalStaticSliceStatement.{u} E k Δ := by
  intro hdim hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨P₀⟩ := hpres hdim hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨P, coordinate, hP⟩ := hsplit hdim A X δ y hrows htime t hage P₀
  have hR := hric hdim A X δ y hrows htime t hage P
  exact ⟨P.toSplitStaticLimit coordinate hP hR,
    P.isRowMaximal_toSplitStaticLimit coordinate hP hR (hrows.slice_mem_slab hage)
      (htail hdim A X δ y hrows htime t hage)⟩

/-- The row-maximal slice closed over the non-circular tail child
`RowSliceTailWAStatement` (REVISE of `rowMaximalStaticSlice_of_children`). -/
theorem rowMaximalStaticSlice_of_childrenWA {k Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hpres : RowSlicePresentationStatement.{u} E k Δ)
    (hric : RowSliceRicciFlatStatement.{u} E k)
    (hsplit : RowSliceSplittingStatement.{u} E k)
    (htail : RowSliceTailWAStatement.{u} E k Δ) :
    RowMaximalStaticSliceStatement.{u} E k Δ := by
  intro hdim hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨P₀⟩ := hpres hdim hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨P, coordinate, hP⟩ := hsplit hdim A X δ y hrows htime t hage P₀
  have hR := hric hdim A X δ y hrows htime t hage P
  exact ⟨P.toSplitStaticLimit coordinate hP hR,
    P.isRowMaximal_toSplitStaticLimit coordinate hP hR (hrows.slice_mem_slab hage)
      (htail hdim hWA hΔ A X δ y hrows htime t hage)⟩

end RicciFlow.Bamler.Structure
