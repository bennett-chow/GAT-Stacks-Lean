/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenAlmostCone
import RicciFlow.Bamler.Structure.ConeLimitRowSliceTail

/-! # The row-maximal static slice in dimension `n`, over four children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(Theorem 15.80, lines 5742–5856), first paragraph, and the Claim (lines 5806–5830). The
dimension-`n` mirror of `ConeLimitRowMaximalSlice` (`rowMaximalStaticSlice_of_children`) and
of `ConeLimitRowMaximalSliceLevelTwo`, for the frozen `RowMaximalStaticSliceStatementGen`
(`ConeLimitGenAlmostCone`).

`RowSlicePresentationGen n X t` is `RowSlicePresentation` with model `𝓡 n` and Gaussian
density `(4πa)^{-n/2} e^{-f}` (`heatNormalizationGen n a`). The frozen statement is closed
over four named dimension-`n` children:

1. `RowSlicePresentationStatementGen'` (Bamler II, Theorems 9.31 and 9.58);
2. `RowSliceRicciFlatStatementGen'`;
3. `RowSliceSplittingStatementGen'`;
4. `RowSliceRadiusTailStatementGen'` (the curvature-radius tail on `k + Δ = n`).

The potential tail is proved in dimension `n` (`SplitStaticRows.slice_potential_tail_le_gen`,
bound `e^{(n + 2)/2 - G/2}`), and the mass-one half of `IsRowMaximal` is proved here
(`RowSlicePresentationGen.isRowMaximal_toSplitStaticLimitGen`).

The radius tail has two sources:

* `Δ = 2`, `k = n - 2`: the Claim, A's `RowSliceRadiusTailLevelTwoStatementGen'`
  (`RowSliceGenRadiusTail`), whose body is that of `RowSliceRadiusTailStatementGen' E n k 2`.
  That module is **not imported here**: its import closure contains
  `ConeChartsBootstrapFourProof`, `Cor172Chain` and `ConeLimitCentred` (through
  `RowSliceSmallRadialTailAveragedProof → RowSliceRadialTestLevelTwoProof →
  RowSliceRadiusTailChildrenProof → RowSliceRadiusTailLevelTwoProof →
  ConeLimitRowMaximalSliceLevelTwo`), which the 15.80 Gen layer must not import.
* `Δ ≥ 3`: the stratification bound, `RowSliceRadiusTailWAStatementGen'`, the dimension-`n`
  sibling of `RowSliceRadiusTailWAStatement` (`ConeLimitRowSliceTail`); draft, Lane C.

Reused from the four-dimensional files by term: `one_le_measure_univ_of_tendsto_compact_tests`,
`measure_univ_le_of_tendsto_compact_tests`, `SplitStaticRows.slice_mem_slab`,
`SplitStaticRows.kernelStart_le_sub_four`.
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

/-! ## The presentation in dimension `n` -/

/-- A diagonal presentation of the regular part of the limit slice in dimension `n`: the
fields of `SplitStaticLimitGen` without the coordinates, Ricci flatness and the local
splitting, together with the uniform row-side covering. Field for field
`RowSlicePresentation`, with model `𝓡 n` and density `(4πa)^{-n/2} e^{-f}`. -/
structure RowSlicePresentationGen (n : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (t : ℕ → ℝ) where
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
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
  [smooth : IsManifold (𝓡 n) ∞ Limit]
  [t2 : T2Space Limit]
  [sigmaCompact : SigmaCompactSpace Limit]
  /-- The static limit metric. -/
  metric : SmoothRiemannianMetric (𝓡 n) Limit
  /-- The limit potential `f∞` on the slice. -/
  potential : Limit → ℝ
  /-- The limit potential is smooth. -/
  potential_smooth : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ potential
  /-- The open chart domains. -/
  domain : ℕ → Set Limit
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the limit. -/
  exhausts : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows. -/
  chart : ∀ i, Limit → (X (subsequence i)).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- On its domain each chart is a measurable embedding. -/
  chart_embedding : ∀ i, letI : MeasurableSpace Limit := borel Limit
    MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Parabolic smooth convergence to the static limit metric. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (subsequence i)).data.S.base.metric
          (t (subsequence i)) (chart i) c)
        (limitMetricCoord metric c)
  /-- Smooth convergence of the potentials on the slice. -/
  potential_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit,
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
      (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure (𝓡 n) Limit metric).withDensity
        fun x => ENNReal.ofReal (heatNormalizationGen n age * Real.exp (-potential x)))))
  /-- Uniform row-side covering: row points at the slices with curvature radius at
  least `ρ` and potential at most `G` are eventually chart images of one compact set. -/
  covers : ∀ ρ : ℝ, 0 < ρ → ∀ G : ℝ, ∃ K : Set Limit, IsCompact K ∧
    ∀ᶠ i in atTop, ∀ x : (X (subsequence i)).data.M,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (subsequence i)).data.S x (t (subsequence i)) →
      kernelPotential (X (subsequence i)).data.S.base.metric (X (subsequence i)).kernel
        (t (subsequence i)) (X (subsequence i)).time (X (subsequence i)).data.basepoint x ≤ G →
      ∃ z ∈ K, z ∈ domain i ∧ chart i z = x

attribute [instance] RowSlicePresentationGen.topology RowSlicePresentationGen.charts
  RowSlicePresentationGen.smooth RowSlicePresentationGen.t2 RowSlicePresentationGen.sigmaCompact

namespace RowSlicePresentationGen
variable {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}

/-- Limit coordinates on a presentation: smooth, limits of the row splitting maps on the
slices, and splitting the limit metric locally and isometrically off `ℝ^k` (the last three
fields of `SplitStaticLimitGen`). -/
def IsSplitBy {k : ℕ} (P : RowSlicePresentationGen n X t)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (coordinate : Fin k → P.Limit → ℝ) : Prop :=
  (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a)) ∧
  (∀ a : Fin k, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) P.Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => y (P.subsequence i) a (t (P.subsequence i)) (P.chart i (c.symm z)))
      (fun z => coordinate a (c.symm z))) ∧
  ∀ x : P.Limit, ∃ V : Set (EuclideanSpace ℝ (Fin (n - k)) ×
      EuclideanSpace ℝ (Fin k)), IsOpen V ∧
    ∃ ψ : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k) → P.Limit,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ∞
        ψ V ∧ InjOn ψ V ∧ IsOpen (ψ '' V) ∧ x ∈ ψ '' V ∧
      (∀ z ∈ V, Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ψ z)) ∧
      (∀ z ∈ V, ∀ a, coordinate a (ψ z) = z.2 a) ∧
      (∀ z ∈ V, ∀ v w : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k),
        P.metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, v.2))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        P.metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (v.1, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, w.2)) = 0) ∧
      (∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 →
        ∀ v w : EuclideanSpace ℝ (Fin (n - k)),
        P.metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (w, 0)) =
          P.metric.inner (ψ z')
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z' (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z' (w, 0)))

/-- The static split limit of a presentation with split coordinates and a Ricci flat
metric. -/
def toSplitStaticLimitGen {k : ℕ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    (P : RowSlicePresentationGen n X t) (coordinate : Fin k → P.Limit → ℝ)
    (hsplit : P.IsSplitBy y coordinate) (hric : ∀ x : P.Limit, metricRicciAt P.metric x = 0) :
    SplitStaticLimitGen n k X y t where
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

end RowSlicePresentationGen

/-! ## Mass at most one -/

namespace SplitStaticLimitGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The limit Gaussian measure has total mass at most one when the slices lie in the
kernel slabs (dimension-`n` form of `SplitStaticLimit.gaussianMeasure_univ_le_one`). -/
theorem gaussianMeasure_univ_le_one_of_slab (L : SplitStaticLimitGen n k X y t)
    (hslice : ∀ i, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time) :
    L.gaussianMeasure univ ≤ 1 := by
  let : MeasurableSpace L.Limit := borel L.Limit
  have : BorelSpace L.Limit := ⟨rfl⟩
  have : SecondCountableTopology L.Limit :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) L.Limit
  have : TopologicalSpace.MetrizableSpace L.Limit := Manifold.metrizableSpace (𝓡 n) L.Limit
  have : LocallyCompactSpace L.Limit := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  have := riemannianVolumeMeasure_isLocallyFiniteMeasure (I := 𝓡 n) (M := L.Limit) L.metric
  have hcont : Continuous fun x => heatNormalizationGen n L.age * Real.exp (-L.potential x) :=
    continuous_const.mul (Real.continuous_exp.comp L.potential_smooth.continuous.neg)
  have : IsLocallyFiniteMeasure L.gaussianMeasure :=
    IsLocallyFiniteMeasure.withDensity_ofReal hcont
  have : L.gaussianMeasure.Regular := inferInstance
  refine measure_univ_le_of_tendsto_compact_tests _ _ 1 (fun i => ?_) L.tests
  have hP := (X (L.subsequence i)).isKernel.isProbabilityMeasure_conjugate
    (hslice (L.subsequence i)).1 (hslice (L.subsequence i)).2 le_rfl
    (X (L.subsequence i)).data.basepoint
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    (L.chart_embedding i).comap_apply]
  exact prob_le_one

end SplitStaticLimitGen

namespace RowSlicePresentationGen
variable {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}

/-- Mass one and the row-side maximality of the static split limit of a presentation in
dimension `n`, given the row tail bound. -/
theorem isRowMaximal_toSplitStaticLimitGen {k : ℕ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    (P : RowSlicePresentationGen n X t) (coordinate : Fin k → P.Limit → ℝ)
    (hsplit : P.IsSplitBy y coordinate) (hric : ∀ x : P.Limit, metricRicciAt P.metric x = 0)
    (hslice : ∀ i, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℝ, ∀ᶠ i in atTop,
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)
        {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ ∨
          G < kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
            (X i).data.basepoint x} ≤ ENNReal.ofReal ε) :
    (P.toSplitStaticLimitGen coordinate hsplit hric).IsRowMaximal := by
  let L := P.toSplitStaticLimitGen coordinate hsplit hric
  unfold SplitStaticLimitGen.IsRowMaximal
  refine ⟨le_antisymm (L.gaussianMeasure_univ_le_one_of_slab hslice) ?_, ?_⟩
  · let : MeasurableSpace L.Limit := borel L.Limit
    have : BorelSpace L.Limit := ⟨rfl⟩
    have : SecondCountableTopology L.Limit :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) L.Limit
    have : TopologicalSpace.MetrizableSpace L.Limit := Manifold.metrizableSpace (𝓡 n) L.Limit
    have : LocallyCompactSpace L.Limit := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
    have := riemannianVolumeMeasure_isLocallyFiniteMeasure (I := 𝓡 n) (M := L.Limit) L.metric
    have hcont : Continuous fun x =>
        heatNormalizationGen n L.age * Real.exp (-L.potential x) :=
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

end RowSlicePresentationGen

/-! ## The potential tail in dimension `n` -/

/-- Along split static rows in dimension `n`, the conjugate mass of the slice points with
potential above `G` is at most `e^{(n + 2)/2 - G/2}` (`Prop_int_ealphaf` at `α = 1/2` with
`R ≥ -1` and age `≤ 2`, then Chebyshev). At `n = 4` this is
`SplitStaticRows.slice_potential_tail_le`. -/
theorem SplitStaticRows.slice_potential_tail_le_gen {n k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (hdim : Module.finrank ℝ E = n) (hn : 0 < n)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) (G : ℝ) :
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | G < kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
          (X i).data.basepoint x} ≤
        ENNReal.ofReal (Real.exp (((n : ℝ) + 2) / 2 - G / 2)) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have h4 : 4 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  have hks := hrows.kernel_start i
  simp only [splittingStart, one_pow, mul_one] at hks
  have ha := hage i
  have hJ := hrows.regular i
  have hK := (X i).isKernel
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have has : (X i).kernelStart ≤ t i := by linarith [ha.2]
  have hsT : t i < (X i).time := by linarith [ha.1]
  have hflow : Ioo (X i).kernelStart (X i).time ⊆ (X i).domain.regular :=
    Ioo_subset_Icc_self.trans hJ
  have hR : ∀ x, (-1 : ℝ) ≤ metricScalarAt ((X i).data.S.base.metric (t i)) x := by
    intro x
    have hband : t i ∈ Icc (splittingStart (X i).time (δ i) 1)
        (splittingEnd (X i).time (δ i) 1) := by
      simp only [splittingStart, splittingEnd, one_pow, mul_one]
      constructor <;> linarith [ha.1, ha.2]
    have hh := (hrows.static i).scalar_lower (t i) hband x
    simp only [inv_one, one_pow, mul_one] at hh
    linarith
  let ν := conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
    (X i).data.basepoint (t i)
  let f := kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
    (X i).data.basepoint
  have : IsProbabilityMeasure ν :=
    hK.isProbabilityMeasure_conjugate has hsT.le le_rfl (X i).data.basepoint
  have hc : Continuous f :=
    (kernelPotential_contMDiff hK has hsT le_rfl (X i).data.basepoint).continuous
  have hi : Integrable (fun x => Real.exp ((1 / 2 : ℝ) * f x)) ν :=
    (Real.continuous_exp.comp (continuous_const.mul hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb := ProbabilityTheory.measure_ge_le_exp_mul_mgf G (by norm_num : (0 : ℝ) ≤ 1 / 2) hi
  have he := integral_exp_kernelPotential_le (X i).data.S (X i).data.isSolution hflow hg hK
    has hsT le_rfl (X i).data.basepoint (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2)) hR
  change _ ≤ Real.exp (-(1 / 2 : ℝ) * G) * (∫ x, Real.exp ((1 / 2 : ℝ) * f x) ∂ν) at hb
  rw [hdim] at he
  have hreal : ν.real {x | G ≤ f x} ≤ Real.exp (((n : ℝ) + 2) / 2 - G / 2) := by
    refine (hb.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [ha.2]
  calc ν {x | G < f x} ≤ ν {x | G ≤ f x} :=
      measure_mono fun _ hx => by rw [mem_ofPred_eq] at hx ⊢; exact hx.le
    _ = ENNReal.ofReal (ν.real {x | G ≤ f x}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (((n : ℝ) + 2) / 2 - G / 2)) := ENNReal.ofReal_le_ofReal hreal

/-- The full row tail (small curvature radius or large potential) from the radius tail, in
dimension `n`. -/
theorem SplitStaticRows.slice_tail_gen {n k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    (hdim : Module.finrank ℝ E = n) (hn : 0 < n) {t : ℕ → ℝ}
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (hrad : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)
        {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ} ≤ ENNReal.ofReal ε)
    (ε : ℝ) (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℝ, ∀ᶠ i in atTop,
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
          (X i).data.basepoint (t i)
        {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ ∨
          G < kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
            (X i).data.basepoint x} ≤ ENNReal.ofReal ε := by
  obtain ⟨ρ, hρ, hR⟩ := hrad (ε / 2) (half_pos hε)
  set G : ℝ := ((n : ℝ) + 2) - 2 * Real.log (ε / 2) with hG
  refine ⟨ρ, hρ, G, hR.mono fun i hQ => ?_⟩
  have hP := hrows.slice_potential_tail_le_gen hdim hn hage i G
  have hexp : Real.exp (((n : ℝ) + 2) / 2 - G / 2) = ε / 2 := by
    rw [show ((n : ℝ) + 2) / 2 - G / 2 = Real.log (ε / 2) by rw [hG]; ring,
      Real.exp_log (half_pos hε)]
  rw [hexp] at hP
  rw [ofPred_or]
  calc _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hQ hP
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-! ## The four children in dimension `n` -/

/-- **Child 1 in dimension `n` (diagonal presentation, Bamler II Theorems 9.31 and 9.58).**
Draft, Lane C. Dimension-`n` sibling of `RowSlicePresentationStatement`; `0 < n` gives the
instance the pair limit needs. -/
def RowSlicePresentationStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  KernelSlabPairLimit X hrows.hasRegularKernelSlab →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    Nonempty (RowSlicePresentationGen n X t)

/-- **Child 2 in dimension `n` (Ricci flatness).** Draft, Lane C. The static limit metric
of every presentation of the slices of split static rows is Ricci flat (`0 < n`, which
the use sites have, lets the proof pick a unit vector of `ℝⁿ`). -/
def RowSliceRicciFlatStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → 0 < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ P : RowSlicePresentationGen n X t, ∀ x : P.Limit, metricRicciAt P.metric x = 0

/-- **Child 3 in dimension `n` (splitting).** Draft, Lane C. Given a presentation of the
slices of split static rows, some presentation carries limit coordinates of the splitting
maps that split the limit locally isometrically off `ℝ^k`. -/
def RowSliceSplittingStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → 0 < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  RowSlicePresentationGen n X t →
    ∃ P : RowSlicePresentationGen n X t, ∃ coordinate : Fin k → P.Limit → ℝ,
      P.IsSplitBy y coordinate

/-- **Child 4 in dimension `n` (curvature-radius row tail on the diagonal `k + Δ = n`).**
Draft, Lane C. Under the working assumption at `Δ`, along split static selfsimilar rows,
for every `ε > 0` there is `ρ > 0` with the slices of age in `[1, 2]` eventually giving
conjugate mass at most `ε` to `{r_Rm < ρ}`. At `Δ = 2` its body is that of A's
`RowSliceRadiusTailLevelTwoStatementGen' E n k` (the Claim, lines 5806–5830); for `Δ ≥ 3`
it follows from `RowSliceRadiusTailWAStatementGen'` (`rowSliceRadiusTailGen'_of_WA`). -/
def RowSliceRadiusTailStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k Δ : ℕ) : Prop :=
  Module.finrank ℝ E = n → k + Δ = n → WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ} ≤ ENNReal.ofReal ε

/-- **Curvature-radius tail under the working assumption at `Δ ≥ 3`, dimension `n`.**
Draft, Lane C. The dimension-`n` sibling of `RowSliceRadiusTailWAStatement`
(`ConeLimitRowSliceTail`), with `Module.finrank ℝ E = n` in place of `= 4`; nothing else in
it depends on the dimension. Source: Bamler III, `Prop_Quantitative_Strat_preliminary`
(line 3405), `Prop_cover_sublevel_tdrrm` (line 4931) and `Lem_nu_Pstar_bound`: the slice mass
of `{r_Rm < ρ}` is `≤ C ρ^{Δ-2-ε'}`, which tends to zero for `Δ ≥ 3`. -/
def RowSliceRadiusTailWAStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n Δ : ℕ) : Prop :=
  Module.finrank ℝ E = n → WorkingAssumptionStatement.{u} E Δ → 3 ≤ Δ →
  ∀ (A ε : ℝ), 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ),
    X.kernelStart ≤ X.time - 4 → Icc X.kernelStart X.time ⊆ X.domain.regular →
    -A ≤ X.entropy → X.time - s ∈ Icc (1 : ℝ) 2 →
    conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s
      {x | curvatureRadius X.data.S x s < ENNReal.ofReal ρ} ≤ ENNReal.ofReal ε

/-- At `n = 4` the dimension-`n` WA radius tail is the frozen four-dimensional one. -/
theorem rowSliceRadiusTailWAStatementGen'_four {Δ : ℕ} :
    RowSliceRadiusTailWAStatementGen'.{u} E 4 Δ ↔ RowSliceRadiusTailWAStatement.{u} E Δ :=
  Iff.rfl

/-- **The diagonal radius tail for `Δ ≥ 3` from the WA radius tail.** -/
theorem rowSliceRadiusTailGen'_of_WA {n k Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hWAt : RowSliceRadiusTailWAStatementGen'.{u} E n Δ) :
    RowSliceRadiusTailStatementGen'.{u} E n k Δ := by
  intro hdim _ hWA A X δ y hrows _ _ t hage ε hε
  obtain ⟨ρ, hρ, hR⟩ := hWAt hdim hWA hΔ A ε hε
  exact ⟨ρ, hρ, Eventually.of_forall fun i => hR (X i) (t i)
    (hrows.kernelStart_le_sub_four i) (hrows.regular i) (hrows.entropy i) (hage i)⟩

/-! ## Assembly -/

/-- **The dimension-`n` row-maximal static slice over its four children.** -/
theorem rowMaximalStaticSliceGen_of_children {n k Δ : ℕ}
    (hpres : RowSlicePresentationStatementGen'.{u} E n k Δ)
    (hric : RowSliceRicciFlatStatementGen'.{u} E n k)
    (hsplit : RowSliceSplittingStatementGen'.{u} E n k)
    (htail : RowSliceRadiusTailStatementGen'.{u} E n k Δ) :
    RowMaximalStaticSliceStatementGen.{u} E n k Δ := by
  intro hdim hkΔ hk hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨P₀⟩ := hpres hdim (by omega) hWA A X δ y hrows htime hself hpair t hage
  obtain ⟨P, coordinate, hP⟩ := hsplit hdim (by omega) A X δ y hrows htime t hage P₀
  have hR := hric hdim (by omega) A X δ y hrows htime t hage P
  exact ⟨P.toSplitStaticLimitGen coordinate hP hR,
    P.isRowMaximal_toSplitStaticLimitGen coordinate hP hR (hrows.slice_mem_slab hage)
      (hrows.slice_tail_gen hdim (by omega) hage
        (htail hdim hkΔ hWA A X δ y hrows htime hself t hage))⟩

end RicciFlow.Bamler.Structure
