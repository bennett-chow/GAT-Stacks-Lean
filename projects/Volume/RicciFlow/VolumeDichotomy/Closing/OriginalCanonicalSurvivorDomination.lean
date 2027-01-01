/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalCanonicalSurvivorTransport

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

set_option maxHeartbeats 1700000 in
-- The original flow and both dependent native fiber models expand in this comparison.
/-- The literal totalized maximal flow maps only the surviving part of the
actual source fiber measure below the actual target fiber measure. The whole
source measure has not been asserted to survive. -/
theorem original_canonical_survivor_measure_le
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
      (_ : ∀ s, range (e s) = {x | CoveredSpacetime.clock x = s})
      (_ : ∀ s, IsClosedEmbedding (e s))
        (G : SmoothRiemannianMetric J X) (_ : CoveredSpacetime.HasTimeProductMetric G)
        (Z : (x : X) → TangentSpace J x)
        (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle J X)))
        (_ : ∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1)
        (_ : ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
          (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
          let q := φ.toCoveredRegularSpacetime hφ hn
          Z (q p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J q p
            (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => potential (q (p.1,y))) p.2))
        (μ : R.times → Measure X) (_ : ∀ s, IsProbabilityMeasure (μ s))
        (_ : ∀ s, μ s {x | CoveredSpacetime.clock x = s} = 1)
        (_ : ∀ s, (μ s).comap (e s) = (R.conjugate.probability s : Measure _).comap
          (fun x : V s => SliceManifold.toSlice (F := R.flow) s.2 x.val)) (s t : R.times),
        ((μ s).restrict {x | (t : ℝ)-s ∈ maximalIntegralCurveInterval Z x}).map
          (fun x => maximalIntegralCurve Z x ((t : ℝ)-s)) ≤ μ t := by
  intro R ord n A X J c potential V e native fiber closed G product Z smooth unit field
    μ prob support pull s t
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  let : BorelSpace X := borelSpace_borelOf _
  let : IsProbabilityMeasure (μ s) := prob s
  obtain ⟨U,W,D,alive,back,endpoint,inverse⟩ :=
    P.original_surviving_slice_diffeomorph σ K c n R.times e native fiber Z smooth unit s t
  have transport := P.original_canonical_survivor_restricted_measure_transport
    full conc vanish good σ hσ K W0 s t (e s) (e t) (native s) (native t)
    (closed s) (closed t) G product Z smooth unit field U W D
    (fun x => (alive x.val).mp x.property) endpoint (μ s) (μ t) (pull s) (pull t)
  have mass : μ s (range (e s)) = 1 := by rw [fiber]; exact support s
  have fullRange : ∀ᵐ x ∂μ s, x ∈ range (e s) :=
    (mem_ae_iff_prob_eq_one (closed s).isClosed_range.measurableSet).mpr mass
  have same (x : X) (hx : x ∈ range (e s)) :
      (t : ℝ)-s ∈ maximalIntegralCurveInterval Z x ↔
        x ∈ range (e s ∘ (Subtype.val : U → V s)) := by
    obtain ⟨z,rfl⟩ := hx
    constructor
    · intro live
      exact ⟨⟨z,(alive z).mpr live⟩,rfl⟩
    · rintro ⟨w,hw⟩
      have live := (alive w.val).mp w.property
      change e s w.val = e s z at hw
      simpa only [hw] using live
  have sets : {x | (t : ℝ)-s ∈ maximalIntegralCurveInterval Z x} =ᵐ[μ s]
      range (e s ∘ (Subtype.val : U → V s)) :=
    fullRange.mono fun x hx => propext (same x hx)
  rw [Measure.restrict_congr_set sets,transport.2]
  exact Measure.restrict_le_self

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
