/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalCanonicalSurvivorDomination
import RicciFlow.VolumeDichotomy.ClosedOriginalProbabilityOnCoveredClockFiber

/-! # Canonical partial-flow domination on the original covered clock fibers -/
noncomputable section
open MeasureTheory RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open Set Function Filter Topology TopologicalSpace RicciFlow.Geometry DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


attribute [local instance] borelOf
private local instance {B : Type*} [TopologicalSpace B] (V : Opens B) :
    MeasurableSpace V := borel V
private local instance {B : Type*} [TopologicalSpace B] (V : Opens B) :
    BorelSpace V := ⟨rfl⟩

/-- The literal totalized maximal flow maps only the surviving part of the
actual source fiber measure below the actual target fiber measure. The whole
source measure has not been asserted to survive. -/
theorem original_canonical_survivor_measure_le_of_native_laws
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W0 : ℝ) :
    let R := P.originalOpenPairs none
    let ord := (P.original_strict_past_setting full conc).ordConnected_times none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c := (P.original_strict_past_setting full conc).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let potential := coveredDistinguishedPotential R ord A n W0
    let V (s : R.times) := P.originalAtlasSliceDomain σ K s n
    ∀ (e : (s : R.times) → V s → X)
      (_ : ∀ s x, CoveredRegularSpacetime.nativePoint (e s x) = (x.val : R.flow.regularPart))
      (_ : ∀ s, IsClosedEmbedding (e s))
        (G : SmoothRiemannianMetric J X) (_ : CoveredSpacetime.HasTimeProductMetric G),
        let Z := CoveredSpacetime.characteristic G potential
        ∀         (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)))
        (_ : ∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1)
        (μ : R.times → Measure X) (_ : ∀ s, IsProbabilityMeasure (μ s))
        (_ : ∀ s, ((R.conjugate.probability s : Measure _).comap
          (fun x : V s => SliceManifold.toSlice (F := R.flow) s.2 x.val)).map (e s) = μ s)
        (s t : R.times),
        ((μ s).restrict {x | (t : ℝ) - s ∈ maximalIntegralCurveInterval Z x}).map
          (fun x => maximalIntegralCurve Z x ((t : ℝ) - s)) ≤ μ t := by
  intro R ord n A X J c potential V e native closed G product Z smooth unit μ prob law s t
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let : BorelSpace X := borelSpace_borelOf _
  have fiber (s : R.times) : range (e s) = {x | CoveredSpacetime.clock x = s} := by
    obtain ⟨f, _, fn, fr⟩ := P.original_atlas_slice_is_closed_clock_fiber σ K c s n
    have same : e s = f := funext fun x => Subtype.ext ((native s x).trans (fn x).symm)
    rw [same, fr]
  have pull (s : R.times) : (μ s).comap (e s) = (R.conjugate.probability s : Measure _).comap
      (fun x : V s => SliceManifold.toSlice (F := R.flow) s.2 x.val) := by
    rw [← law s]
    exact (closed s).measurableEmbedding.comap_map _
  have support (s : R.times) : μ s {x | CoveredSpacetime.clock x = s} = 1 := by
    let : IsProbabilityMeasure (μ s) := prob s
    rw [← fiber s, ← law s]
    rw [(closed s).measurableEmbedding.map_apply, preimage_range]
    have total := congrArg (fun ν : Measure X => ν univ) (law s)
    simpa only [(closed s).measurableEmbedding.map_apply, preimage_univ, measure_univ] using total
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ, _, rfl⟩ _ ⟨η, _, rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      c.transitionsTimeIndependent η
  have sf := covered_distinguished_potential_joint_smooth R ord A n c inter_subset_left W0
  exact P.original_canonical_survivor_measure_le full conc vanish good σ hσ K W0 e native
    fiber closed G product Z smooth unit (fun φ hφ hn p =>
      SpacetimeChart.clockGradientSuspension_eq_spatial_pushforward compat G product
        φ.toRegularPartChart (mem_image_of_mem _ hφ) hn sf p) μ prob support pull s t

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
