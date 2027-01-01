/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPrescribedNativeMaximalCommonLaw

/-! # The actual all-pairs survivor-law input before pointwise continuation -/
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
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Conull simultaneous survival and transport of the actual distinguished law supply the
heat comparison at every pair of sampling times. This uses partial trajectories on their
open domains before the regular action is extended to all points or completed slices. -/
theorem original_prescribed_native_common_laws_before_continuation
    (full : Q.times = Iic 0) (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H) (n : ℕ) :
    let S := P.originalOpenPairs none
    let V (s : S.times) := P.originalAtlasSliceDomain σ K s n
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let native (s : S.times) (x : V s) := SliceManifold.toSlice (F := S.flow) s.2 x.val
    ∀ (emb : (s : S.times) → V s → X) (μ : S.times → Measure X),
      (∀ s, IsClosedEmbedding (emb s)) →
      (∀ s x, CoveredRegularSpacetime.nativePoint (emb s x) = (x.val : S.flow.regularPart)) →
      (∀ s, IsProbabilityMeasure (μ s)) →
      (∀ s, ((S.conjugate.probability s : Measure _).comap (native s)).map (emb s) = μ s) →
      ∀ (Z : (x : X) → TangentSpace J x),
      ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)) →
      (∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1) →
      (∀ s a : S.times, (μ s).map (fun x => maximalIntegralCurve Z x ((a : ℝ) - s)) = μ a) →
      (∀ s : S.times, ∀ᵐ x ∂μ s, ∀ a : S.times,
        (a : ℝ) - s ∈ maximalIntegralCurveInterval Z x) →
      ∀ s t : S.times, HasPrescribedNativeMaximalCommonLaw S n V emb Z s t := by
  intro S V A X J native emb μ closed point prob push Z smooth unit move live
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  let : BorelSpace X := borelSpace_borelOf _
  have ord : S.times.OrdConnected := (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
  have non := P.originalOpenPairs_nontrivial full none
  let : ∀ s : S.times, SigmaCompactSpace (SliceManifold S.flow s n) :=
    fun _ => SliceManifold.sigmaCompactSpace ord non
  let : ∀ s : S.times, BorelSpace (SliceManifold S.flow s n) := fun _ => borelSpace_borelOf _
  have ni (s : S.times) : MeasurableEmbedding (native s) :=
    (SliceManifold.measurableEmbedding_toSlice (F := S.flow) (n := n) ord non s.2).comp
      (V s).isOpenEmbedding'.measurableEmbedding
  have mass (s : S.times) : (S.conjugate.probability s : Measure _) (range (native s)) = 1 := by
    let : IsProbabilityMeasure (μ s) := prob s
    have total := congrArg (fun ν : Measure X => ν univ) (push s)
    rw [(closed s).measurableEmbedding.map_apply, preimage_univ,
      (ni s).comap_apply, image_univ, measure_univ] at total
    exact total
  have fiber (s : S.times) : range (emb s) = {x | CoveredSpacetime.clock x = s} := by
    obtain ⟨f, _, fn, fr⟩ := P.original_atlas_slice_is_closed_clock_fiber σ K conc s n
    have same : emb s = f := funext fun x => Subtype.ext ((point s x).trans (fn x).symm)
    rw [same, fr]
  intro s t
  exact P.original_common_distinguished_law_on_surviving_native_domain full σ K conc n s t emb
    closed point fiber mass Z smooth unit (by
      rw [push s]
      exact (live s).mono fun x hx => hx t) (by
      rw [push s,push t]
      exact move s t)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
