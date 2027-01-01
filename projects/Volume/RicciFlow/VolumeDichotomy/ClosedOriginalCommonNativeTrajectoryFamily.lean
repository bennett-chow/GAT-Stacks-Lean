/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCommonNativeTrajectoryLaw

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
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Both distinguished laws on the exact original negative-time index are
realized on one native open survivor domain. The evaluations are measurable,
follow the given partial characteristic, and almost every source trajectory
simultaneously reaches every negative time. -/
theorem original_common_native_trajectory_family
    (full : Q.times = Iic 0) (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H) (n : ℕ) :
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let o (s : T) : S.times := ⟨s, s.2.2, s.2.1⟩
    let V (s : S.times) := P.originalAtlasSliceDomain σ K s n
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let native (s : S.times) (x : V s) := SliceManifold.toSlice (F := S.flow) s.2 x.val
    let i (s : T) := SliceManifold.toSlice (F := S.flow) (n := n) (o s).2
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
      ∃ (U : (s a : T) → Opens (V (o s)))
        (y : (s a : T) → U s a → V (o a)) (law : (s a : T) → Measure (U s a)),
        (∀ s a, Measurable (fun z : U s a => z.val.val)) ∧
        (∀ s a, Measurable (fun z : U s a => (y s a z).val)) ∧
        (∀ s a, (law s a).map (i s ∘ fun z : U s a => z.val.val) =
          (S.conjugate.probability (o s) : Measure _)) ∧
        (∀ s a, (law s a).map (i a ∘ fun z : U s a => (y s a z).val) =
          (S.conjugate.probability (o a) : Measure _)) ∧
        (∀ s a (z : U s a),
          (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val) ∧
          emb (o a) (y s a z) = maximalIntegralCurve Z (emb (o s) z.val) ((a : ℝ) - s)) ∧
        (∀ s a, ∀ᵐ z ∂law s a, ∀ b : T,
          (b : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val)) := by
  intro T S o V A X J native i emb μ closed point prob push Z smooth unit move live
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
  have pair (s a : T) :=
    P.original_common_distinguished_law_on_surviving_native_domain full σ K conc n
      (o s) (o a) emb closed point fiber mass Z smooth unit (by
        rw [push (o s)]
        exact (live (o s)).mono fun x hx => hx (o a)) (by
        rw [push (o s), push (o a)]
        exact move (o s) (o a))
  choose U y law sy domain hit source target using pair
  have whole (s : S.times) :
      ((S.conjugate.probability s : Measure _).comap (native s)).map (native s) =
        (S.conjugate.probability s : Measure _) := by
    let νs : Measure (S.flow.Slice s) := S.conjugate.probability s
    let : IsProbabilityMeasure νs := (S.conjugate.probability s).property
    have conull : range (native s) ∈ ae (S.conjugate.probability s : Measure _) :=
      (mem_ae_iff_prob_eq_one (ni s).measurableSet_range).mpr (mass s)
    exact ((ni s).map_comap _).trans (Measure.restrict_eq_self_of_ae_mem conull)
  have sourceV (s a : T) : (law s a).map (fun z : U s a => z.val) =
      (S.conjugate.probability (o s) : Measure _).comap (native (o s)) := by
    apply (ni (o s)).map_injective
    rw [Measure.map_map (ni (o s)).measurable
      (U s a).isOpenEmbedding'.measurableEmbedding.measurable, whole]
    exact source s a
  have initialLaw (s a : T) :
      (law s a).map (fun z : U s a => emb (o s) z.val) = μ (o s) := by
    calc
      _ = ((law s a).map (fun z : U s a => z.val)).map (emb (o s)) :=
        (Measure.map_map (closed (o s)).measurableEmbedding.measurable
          (U s a).isOpenEmbedding'.measurableEmbedding.measurable).symm
      _ = ((S.conjugate.probability (o s) : Measure _).comap (native (o s))).map
          (emb (o s)) := congrArg (Measure.map (emb (o s))) (sourceV s a)
      _ = μ (o s) := push (o s)
  refine ⟨U, y, law, ?_, ?_, source, target, ?_, ?_⟩
  · intro s a
    exact (continuous_subtype_val.comp continuous_subtype_val).measurable
  · intro s a
    exact (continuous_subtype_val.comp (sy s a).continuous).measurable
  · intro s a z
    exact ⟨(domain s a z.val).mp z.property, hit s a z⟩
  · intro s a
    have all := live (o s)
    rw [← initialLaw s a] at all
    have ini : MeasurableEmbedding (fun z : U s a => emb (o s) z.val) :=
      (closed (o s)).measurableEmbedding.comp (U s a).isOpenEmbedding'.measurableEmbedding
    exact (ini.ae_map_iff.mp all).mono fun z hz b => hz (o b)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
