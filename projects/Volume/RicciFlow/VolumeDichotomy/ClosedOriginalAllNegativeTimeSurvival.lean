/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalBackwardSurvivalFromRadiusCutoffs
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleImageOfCoveredFullMeasureSet
import RicciFlow.VolumeDichotomy.ClosedReverseCharacteristicSurvivalByProbability
import RicciFlow.VolumeDichotomy.Closing.OriginalCanonicalSurvivorNativeLaws

/-! # The common all-negative-time domain for every ordinary pole -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow MeasureTheory MeasureTheory.ProbabilityMeasure
open Topology RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


/-- With the two local inputs for the original cutoff argument, the same actual
trajectory reaches every negative time almost surely. Its embedded domain is dense
and has full ordinary mass for every later pole on that slice. -/
abbrev OriginalAllNegativeCutoffPartialContract
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (σ : ℕ → ℕ) {ι : Type}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) (modelDim : ℕ) : Prop :=
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let S := P.originalOpenPairs none
    let n := modelDim
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let data := P.original_strict_past_setting full cc
    let hC := data.hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
    let F := coveredDistinguishedPotential S (data.ordConnected_times none) A n W
    ∃ (ρ : S.flow.SpaceTime → ℝ≥0∞) (G : SmoothRiemannianMetric J X),
      let Z := CoveredSpacetime.characteristic G F
      let R (x : X) := ρ (CoveredRegularSpacetime.nativePoint x).val
      (∀ j (y : (K j).lim.Carrier) t, ρ ((K j).lim.toSpaceTime (y, t)) =
        P.originalAncientChartRadius σ (K j) t y) ∧ CoveredSpacetime.HasTimeProductMetric G ∧
      ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)) ∧
      (∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1) ∧
      let time (t : Iio (0 : ℝ)) : S.times := ⟨t, t.2, full.ge (mem_Iic.mpr t.2.le)⟩
      let V (t : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K t n
      let native (t : Iio (0 : ℝ)) (x : V t) := SliceManifold.toSlice (F := S.flow) (time t).2 x.val
      ∀ (e : (t : Iio (0 : ℝ)) → V t → X) (m : Iio (0 : ℝ) → Measure X),
        (∀ t, IsClosedEmbedding (e t)) →
        (∀ t x, CoveredRegularSpacetime.nativePoint (e t x) = (x.val : S.flow.regularPart)) →
        (∀ t, IsProbabilityMeasure (m t)) →
        (∀ t, ((S.conjugate.probability (time t) : Measure _).comap (native t)).map (e t) = m t) →
        (∀ (s t : Iio (0 : ℝ)), s ≤ t → ((m t).restrict
          {x | (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x}).map
          (fun x => maximalIntegralCurve Z x ((s : ℝ) - t)) ≤ m s) →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ∃ χ : X → ℝ,
          ContMDiff J 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
          (∀ x, R x ≤ ENNReal.ofReal r → χ x = 0) ∧
          (∀ x, ENNReal.ofReal (2 * r) ≤ R x → χ x = 1) ∧
          ∀ x, |mvfderiv J χ x (Z x)| ≤ (D / r ^ 2) * Real.sqrt (G.inner x (Z x) (Z x))) →
        (∀ s t : Iio (0 : ℝ),
          (m t).map (fun x => maximalIntegralCurve Z x ((s : ℝ) - t)) = m s) ∧
        ∀ t : Iio (0 : ℝ),
          let good := {x : X | ∀ s : Iio (0 : ℝ), (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x}
          let domain := native t '' ((e t) ⁻¹' good)
          (∀ᵐ x ∂m t, x ∈ good) ∧ Dense domain ∧
            (∀ᵐ x ∂(S.conjugate.probability (time t) : Measure _), x ∈ domain) ∧
            ∀ (u : S.times) (lt : time t < u) (p : S.flow.Slice u),
              ∀ᵐ x ∂S.flow.kernel (time t) u lt.le p, x ∈ domain

theorem original_all_negative_characteristics_of_cutoffs_and_partial_transport
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
      (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) (σ ∘ κ) =
          P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ)
      {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ,
        ∃ j, ∃ y : (K j).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
    :
    P.OriginalAllNegativeCutoffPartialContract hdim full conc σ K W (Module.finrank ℝ E) := by
  unfold OriginalAllNegativeCutoffPartialContract
  intro cc S n A X J data hC F
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  let : BorelSpace X := borelSpace_borelOf _
  obtain ⟨ρ, G, idρ, prod, smooth, unit, backward⟩ :=
    P.original_backward_survival_of_joint_cutoffs_and_partial_transport hdim full pole conc h17
      hthree hε good W anchor polePoint σ mono stable K cover
  let Z := CoveredSpacetime.characteristic G F
  refine ⟨ρ, G, idρ, prod, smooth, unit, ?_⟩
  intro time V native e m emb point prob law dom cut
  let ν (u : ℝ) : Measure X := if neg : u < 0 then m ⟨u, neg⟩ else 0
  have negVal (t : Iio (0 : ℝ)) : ν t = m t := dite_eq_left t.property
  have two (s t : Iio (0 : ℝ)) (st : s ≤ t) :
      ∀ᵐ x ∂m t, (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x := by
    have sourceProbability : IsProbabilityMeasure (ν t) := (negVal t).symm ▸ prob t
    have yes := backward st t.property ν (by
      intro q hq
      let b : Iio (0 : ℝ) := ⟨q, hq.2.trans_lt t.2⟩
      exact ⟨(time b).property, e b, emb b, point b, (law b).trans (negVal b).symm⟩) (by
      intro q hq
      let b : Iio (0 : ℝ) := ⟨q, hq.2.trans_lt t.2⟩
      rw [negVal t, show ν q = m b from negVal b]
      exact dom b t hq.2) cut
    rw [negVal t] at yes
    exact yes
  have familyProbability : ∀ t : Iio (0 : ℝ), IsProbabilityMeasure (m t) := prob
  obtain ⟨transport, alive⟩ := maximal_characteristics_all_negative_times_of_backward_survival
    Z smooth m two dom
  refine ⟨transport, ?_⟩
  intro t D domain
  let : SigmaCompactSpace (SliceManifold S.flow t n) := SliceManifold.sigmaCompactSpace
    (data.ordConnected_times none) (P.originalOpenPairs_nontrivial full none)
  let : BorelSpace (SliceManifold S.flow t n) := borelSpace_borelOf _
  have ni : MeasurableEmbedding (native t) :=
    (SliceManifold.measurableEmbedding_toSlice (F := S.flow) (n := n) (data.ordConnected_times none)
      (P.originalOpenPairs_nontrivial full none) (time t).2).comp
      (V t).isOpenEmbedding'.measurableEmbedding
  exact ⟨alive t, closedSlice_dense_and_all_kernel_ae_of_embedded_full_measure S (time t)
    (native t) (e t) ni (emb t).measurableEmbedding (m t) (law t) D (alive t)⟩


/-- The cutoff estimate alone suffices on the given native probability slices:
canonical partial transport is proved for the same metric and characteristic.
One conull domain on each slice reaches every negative time in both directions
and has full mass for every later ordinary pole. -/
abbrev OriginalAllNegativeCutoffContract
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (σ : ℕ → ℕ) {ι : Type}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) (modelDim : ℕ) : Prop :=
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let S := P.originalOpenPairs none
    let n := modelDim
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let data := P.original_strict_past_setting full cc
    let hC := data.hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
    let F := coveredDistinguishedPotential S (data.ordConnected_times none) A n W
    ∃ (ρ : S.flow.SpaceTime → ℝ≥0∞) (G : SmoothRiemannianMetric J X),
      let Z := CoveredSpacetime.characteristic G F
      let R (x : X) := ρ (CoveredRegularSpacetime.nativePoint x).val
      (∀ j (y : (K j).lim.Carrier) t, ρ ((K j).lim.toSpaceTime (y, t)) =
        P.originalAncientChartRadius σ (K j) t y) ∧ CoveredSpacetime.HasTimeProductMetric G ∧
      ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)) ∧
      (∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1) ∧
      let time (t : Iio (0 : ℝ)) : S.times := ⟨t, t.2, full.ge (mem_Iic.mpr t.2.le)⟩
      let V (t : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K t n
      let native (t : Iio (0 : ℝ)) (x : V t) := SliceManifold.toSlice (F := S.flow) (time t).2 x.val
      ∀ (e : (t : Iio (0 : ℝ)) → V t → X) (m : Iio (0 : ℝ) → Measure X),
        (∀ t, IsClosedEmbedding (e t)) →
        (∀ t x, CoveredRegularSpacetime.nativePoint (e t x) = (x.val : S.flow.regularPart)) →
        (∀ t, IsProbabilityMeasure (m t)) →
        (∀ t, ((S.conjugate.probability (time t) : Measure _).comap (native t)).map (e t) = m t) →
        (∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ∃ χ : X → ℝ,
          ContMDiff J 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
          (∀ x, R x ≤ ENNReal.ofReal r → χ x = 0) ∧
          (∀ x, ENNReal.ofReal (2 * r) ≤ R x → χ x = 1) ∧
          ∀ x, |mvfderiv J χ x (Z x)| ≤ (D / r ^ 2) * Real.sqrt (G.inner x (Z x) (Z x))) →
        (∀ s t : Iio (0 : ℝ),
          (m t).map (fun x => maximalIntegralCurve Z x ((s : ℝ) - t)) = m s) ∧
        ∀ t : Iio (0 : ℝ),
          let good := {x : X | ∀ s : Iio (0 : ℝ), (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x}
          let domain := native t '' ((e t) ⁻¹' good)
          (∀ᵐ x ∂m t, x ∈ good) ∧ Dense domain ∧
            (∀ᵐ x ∂(S.conjugate.probability (time t) : Measure _), x ∈ domain) ∧
            ∀ (u : S.times) (lt : time t < u) (p : S.flow.Slice u),
              ∀ᵐ x ∂S.flow.kernel (time t) u lt.le p, x ∈ domain

theorem original_all_negative_characteristics_of_cutoffs
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
      (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) (σ ∘ κ) =
          P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ)
      {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ,
        ∃ j, ∃ y : (K j).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
    :
    P.OriginalAllNegativeCutoffContract hdim full conc σ K W (Module.finrank ℝ E) := by
  unfold OriginalAllNegativeCutoffContract
  intro cc S n A X J data hC F
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  let : BorelSpace X := borelSpace_borelOf _
  obtain ⟨ρ, G, idρ, prod, smooth, unit, backward⟩ :=
    P.original_backward_survival_of_joint_cutoffs_and_partial_transport hdim full pole conc h17
      hthree hε good W anchor polePoint σ mono stable K cover
  let Z := CoveredSpacetime.characteristic G F
  refine ⟨ρ, G, idρ, prod, smooth, unit, ?_⟩
  intro time V native e m emb point prob law cut
  let past (s : S.times) : Iio (0 : ℝ) :=
    ⟨s, (P.originalOpenPairs_times full none).le s.property⟩
  let ee (s : S.times) : P.originalAtlasSliceDomain σ K s n → X := e (past s)
  let mm (s : S.times) : Measure X := m (past s)
  have dom (s t : Iio (0 : ℝ)) (_st : s ≤ t) :
      ((m t).restrict {x | (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x}).map
        (fun x => maximalIntegralCurve Z x ((s : ℝ) - t)) ≤ m s := by
    exact P.original_canonical_survivor_measure_le_of_native_laws full cc hε good σ mono K W
      ee (fun s => point (past s)) (fun s => emb (past s)) G prod smooth unit mm
      (fun s => prob (past s)) (fun s => by
        change @Measure.map _ X (borel _) _ (ee s)
          (@Measure.comap _ _ (borel _) _
            (fun x : P.originalAtlasSliceDomain σ K s n =>
              SliceManifold.toSlice (F := S.flow) s.2 x.val)
            (S.conjugate.probability s : Measure _)) = mm s
        rw [borel_comap]
        exact law (past s)) (time t) (time s)
  let ν (u : ℝ) : Measure X := if neg : u < 0 then m ⟨u, neg⟩ else 0
  have negVal (t : Iio (0 : ℝ)) : ν t = m t := dite_eq_left t.property
  have two (s t : Iio (0 : ℝ)) (st : s ≤ t) :
      ∀ᵐ x ∂m t, (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x := by
    have sourceProbability : IsProbabilityMeasure (ν t) := (negVal t).symm ▸ prob t
    have yes := backward st t.property ν (by
      intro q hq
      let b : Iio (0 : ℝ) := ⟨q, hq.2.trans_lt t.2⟩
      exact ⟨(time b).property, e b, emb b, point b, (law b).trans (negVal b).symm⟩) (by
      intro q hq
      let b : Iio (0 : ℝ) := ⟨q, hq.2.trans_lt t.2⟩
      rw [negVal t, show ν q = m b from negVal b]
      exact dom b t hq.2) cut
    rw [negVal t] at yes
    exact yes
  have familyProbability : ∀ t : Iio (0 : ℝ), IsProbabilityMeasure (m t) := prob
  obtain ⟨transport, alive⟩ := maximal_characteristics_all_negative_times_of_backward_survival
    Z smooth m two dom
  refine ⟨transport, ?_⟩
  intro t D domain
  let : SigmaCompactSpace (SliceManifold S.flow t n) := SliceManifold.sigmaCompactSpace
    (data.ordConnected_times none) (P.originalOpenPairs_nontrivial full none)
  let : BorelSpace (SliceManifold S.flow t n) := borelSpace_borelOf _
  have ni : MeasurableEmbedding (native t) :=
    (SliceManifold.measurableEmbedding_toSlice (F := S.flow) (n := n) (data.ordConnected_times none)
      (P.originalOpenPairs_nontrivial full none) (time t).2).comp
      (V t).isOpenEmbedding'.measurableEmbedding
  exact ⟨alive t, closedSlice_dense_and_all_kernel_ae_of_embedded_full_measure S (time t)
    (native t) (e t) ni (emb t).measurableEmbedding (m t) (law t) D (alive t)⟩

theorem original_all_negative_characteristics_of_cutoffs_four
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
      (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) (σ ∘ κ) =
          P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ)
      {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ,
        ∃ j, ∃ y : (K j).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
    :
    P.OriginalAllNegativeCutoffContract hdim full conc σ K W 4 := by
  have original := P.original_all_negative_characteristics_of_cutoffs hdim full pole conc h17
    hthree hε good W anchor polePoint σ mono stable K cover
  exact (congrArg (P.OriginalAllNegativeCutoffContract hdim full conc σ K W) hdim).mp original

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
