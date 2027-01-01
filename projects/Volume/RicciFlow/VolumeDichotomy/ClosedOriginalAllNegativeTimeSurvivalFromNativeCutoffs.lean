/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAllNegativeTimeSurvival
import RicciFlow.VolumeDichotomy.ClosedOriginalUniformJointRadiusCutoffs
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


abbrev OriginalAllNegativeNativeCutoffsContract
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
        (∀ s t : Iio (0 : ℝ),
          (m t).map (fun x => maximalIntegralCurve Z x ((s : ℝ) - t)) = m s) ∧
        ∀ t : Iio (0 : ℝ),
          let good := {x : X | ∀ s : Iio (0 : ℝ), (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x}
          let domain := native t '' ((e t) ⁻¹' good)
          (∀ᵐ x ∂m t, x ∈ good) ∧ Dense domain ∧
            (∀ᵐ x ∂(S.conjugate.probability (time t) : Measure _), x ∈ domain) ∧
            ∀ (u : S.times) (lt : time t < u) (p : S.flow.Slice u),
              ∀ᵐ x ∂S.flow.kernel (time t) u lt.le p, x ∈ domain

theorem original_all_negative_characteristics_of_native_cutoffs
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
    P.OriginalAllNegativeNativeCutoffsContract hdim full conc σ K W (Module.finrank ℝ E) := by
  unfold OriginalAllNegativeNativeCutoffsContract
  intro cc S n A X J data hC F
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  let : BorelSpace X := borelSpace_borelOf _
  obtain ⟨ρ, G, identify, product, smooth, unit, previous⟩ :=
    P.original_all_negative_characteristics_of_cutoffs hdim full pole conc h17
      hthree hε good W anchor polePoint σ mono stable K cover
  let Z := CoveredSpacetime.characteristic G F
  let R (x : X) := ρ (CoveredRegularSpacetime.nativePoint x).val
  obtain ⟨D, nonnegative, family⟩ :=
    P.original_uniform_joint_radius_cutoffs hdim full cc σ mono K ρ G identify product
  have cut :
      (∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ∃ χ : X → ℝ,
          ContMDiff J 𝓘(ℝ) ∞ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
          (∀ x, R x ≤ ENNReal.ofReal r → χ x = 0) ∧
          (∀ x, ENNReal.ofReal (2 * r) ≤ R x → χ x = 1) ∧
          ∀ x, |mvfderiv J χ x (Z x)| ≤ (D / r ^ 2) * Real.sqrt (G.inner x (Z x) (Z x))) := by
    refine ⟨D, nonnegative, ?_⟩
    intro r hr
    obtain ⟨χ, sm, range, zero, one, vector⟩ := family r hr
    exact ⟨χ, sm, range, zero, one, fun x => vector x (Z x)⟩
  refine ⟨ρ, G, identify, product, smooth, unit, ?_⟩
  intro time V native e m closed point prob law
  exact previous e m closed point prob law cut

theorem original_all_negative_characteristics_of_native_cutoffs_four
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
    P.OriginalAllNegativeNativeCutoffsContract hdim full conc σ K W 4 := by
  have original := P.original_all_negative_characteristics_of_native_cutoffs hdim full pole conc h17
    hthree hε good W anchor polePoint σ mono stable K cover
  exact (congrArg (P.OriginalAllNegativeNativeCutoffsContract hdim full conc σ K W)
    hdim).mp original

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
