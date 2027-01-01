/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSurvivingSliceDiffeomorph
import RicciFlow.VolumeDichotomy.ClosedOriginalProbabilityOnCoveredClockFiber
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffMass

/-! # Both native distinguished laws on one actual surviving characteristic domain -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Topology RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Given survival almost surely and transport of the actual distinguished clock-fiber
probability, the open survivor domain itself carries a single measure realizing both
native probabilities. Every point in this domain follows its specified maximal path. -/
theorem original_common_distinguished_law_on_surviving_native_domain
    (full : Q.times = Iic h) (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H)
    (n : ℕ) (s t : (P.originalOpenPairs none).times) :
    let S := P.originalOpenPairs none
    let F := S.flow
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime F A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let V (a : S.times) := P.originalAtlasSliceDomain σ K a n
    let i (a : S.times) (x : V a) := SliceManifold.toSlice (F := F) a.2 x.val
    let m (a : S.times) : Measure (F.Slice a) := S.conjugate.probability a
    ∀ (e : (a : S.times) → V a → X),
      (∀ a, IsClosedEmbedding (e a)) →
      (∀ a x, CoveredRegularSpacetime.nativePoint (e a x) = (x.val : F.regularPart)) →
      (∀ a, range (e a) = {z | CoveredSpacetime.clock z = a}) →
      (∀ a, m a (range (i a)) = 1) →
      ∀ (Z : (x : X) → TangentSpace J x),
      ContMDiff J J.tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle J X)) →
      (∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1) →
      let src := (m s).comap (i s)
      let dst := (m t).comap (i t)
      let flow (x : X) := maximalIntegralCurve Z x ((t : ℝ)-s)
      (∀ᵐ x ∂src.map (e s), (t : ℝ)-s ∈ maximalIntegralCurveInterval Z x) →
      (src.map (e s)).map flow = dst.map (e t) →
      ∃ (U : Opens (V s)) (y : U → V t) (law : Measure U),
        ContMDiff (𝓡 n) (𝓡 n) ∞ y ∧
        (∀ x, x ∈ U ↔ (t : ℝ)-s ∈ maximalIntegralCurveInterval Z (e s x)) ∧
        (∀ x : U, e t (y x) = flow (e s x.val)) ∧
        law.map (fun x : U => i s x.val) = m s ∧ law.map (fun x => i t (y x)) = m t := by
  intro S F A X J V i m e emb native fiber fullMass Z smooth unit src dst flow alive move
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  let : BorelSpace X := borelSpace_borelOf _
  have ord : S.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
  have non := P.originalOpenPairs_nontrivial full none
  let (a : S.times) : SigmaCompactSpace (SliceManifold F a n) := SliceManifold.sigmaCompactSpace
    ord non
  let (a : S.times) : BorelSpace (SliceManifold F a n) := borelSpace_borelOf _
  have im (a : S.times) : MeasurableEmbedding (i a) :=
    (SliceManifold.measurableEmbedding_toSlice (F := F) (n := n) ord non a.2).comp
      (V a).isOpenEmbedding'.measurableEmbedding
  have whole (a : S.times) : ((m a).comap (i a)).map (i a) = m a := by
    let : IsProbabilityMeasure (m a) := (S.conjugate.probability a).property
    have conull : range (i a) ∈ ae (m a) :=
      (mem_ae_iff_prob_eq_one (im a).measurableSet_range).mpr (fullMass a)
    exact ((im a).map_comap _).trans (Measure.restrict_eq_self_of_ae_mem (s := range (i a)) conull)
  obtain ⟨U,W,D,domain,_,hit,_⟩ := P.original_surviving_slice_diffeomorph σ K conc n S.times
    e native fiber Z smooth unit s t
  let inc := (Subtype.val : U → V s)
  let y (x : U) := (D x).val
  let law := src.comap inc
  have mi : MeasurableEmbedding inc := U.isOpenEmbedding'.measurableEmbedding
  have ey : MeasurableEmbedding (e t) := (emb t).measurableEmbedding
  have sy : ContMDiff (𝓡 n) (𝓡 n) ∞ y := contMDiff_subtype_val.comp D.contMDiff
  have my : Measurable y := sy.continuous.measurable
  have mf : Measurable flow :=
    (measurable_maximal_characteristic Z smooth).comp (measurable_id.prodMk measurable_const)
  have srcConull : ∀ᵐ x ∂src, x ∈ U :=
    ((emb s).measurableEmbedding.ae_map_iff.mp alive).mono fun x hx => (domain x).mpr hx
  have all : law.map inc = src := by
    rw [mi.map_comap]
    have ran : range inc = (U : Set (V s)) := Subtype.range_coe
    rw [ran,Measure.restrict_eq_self_of_ae_mem (s := (U : Set (V s))) srcConull]
  have dest : law.map y = dst := by
    apply ey.map_injective
    rw [← move,← all,Measure.map_map ey.measurable my,
      Measure.map_map (emb s).measurableEmbedding.measurable mi.measurable,
      Measure.map_map mf ((emb s).measurableEmbedding.measurable.comp mi.measurable)]
    exact congrArg (fun f => law.map f) (funext hit)
  refine ⟨U,y,law,sy,domain,hit,?_,?_⟩
  · exact (Measure.map_map (im s).measurable mi.measurable).symm.trans
      ((congrArg (Measure.map (i s)) all).trans (whole s))
  · exact (Measure.map_map (im t).measurable my).symm.trans
      ((congrArg (Measure.map (i t)) dest).trans (whole t))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
