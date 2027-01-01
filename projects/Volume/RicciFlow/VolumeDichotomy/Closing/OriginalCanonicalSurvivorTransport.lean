/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalSurvivorMeasureTransport
import RicciFlow.VolumeDichotomy.ClosedOriginalMaximalCharacteristicSpatialHomothety
import RicciFlow.VolumeDichotomy.ClosedOriginalMaximalCharacteristicConservation

/-! # Actual canonical homothety and distinguished measure transport on survivors -/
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
/-- The canonical physical characteristic transports the actual distinguished
measures on its open survivor domains, using the proved metric and density laws. -/
theorem original_canonical_survivor_restricted_measure_transport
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
    ∀ (s t : R.times),
      let V := P.originalAtlasSliceDomain σ K s n
      let V' := P.originalAtlasSliceDomain σ K t n
      ∀ (e : V → X) (j : V' → X)
        (_ : ∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : R.flow.regularPart))
        (_ : ∀ x, CoveredRegularSpacetime.nativePoint (j x) = (x.val : R.flow.regularPart))
        (_ : IsClosedEmbedding e) (_ : IsClosedEmbedding j)
        (G : SmoothRiemannianMetric J X) (_ : CoveredSpacetime.HasTimeProductMetric G)
        (Z : (x : X) → TangentSpace J x)
        (_ : ContMDiff J J.tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle J X)))
        (_ : ∀ p, mvfderiv J CoveredSpacetime.clock p (Z p) = 1)
        (_ : ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
          (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
          let q := φ.toCoveredRegularSpacetime hφ hn
          Z (q p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J q p
            (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => potential (q (p.1,y))) p.2))
        (U : Opens V) (W : Opens V') (D : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ W)
        (_ : ∀ x : U, (t : ℝ)-s ∈ maximalIntegralCurveInterval Z (e x.val))
        (_ : ∀ x : U, j (D x).val = maximalIntegralCurve Z (e x.val) ((t : ℝ)-s)),
        ∀ (μ ν : Measure X),
          μ.comap e = (R.conjugate.probability s : Measure _).comap
            (fun x : V => SliceManifold.toSlice (F := R.flow) s.2 x.val) →
          ν.comap j = (R.conjugate.probability t : Measure _).comap
            (fun x : V' => SliceManifold.toSlice (F := R.flow) t.2 x.val) →
          let gs := ((SliceManifold.metric R.flow (s : ℝ) n).restrictOpen V).restrictOpen U
          let gt := ((SliceManifold.metric R.flow (t : ℝ) n).restrictOpen V').restrictOpen W
          let positive : 0 < (-(t : ℝ))/(-(s : ℝ)) := div_pos
            (neg_pos.mpr ((P.originalOpenPairs_times full none).le t.property))
            (neg_pos.mpr ((P.originalOpenPairs_times full none).le s.property))
          Diffeomorph.pullbackMetricCross gt D = scaleMetric
            ((-(t : ℝ))/(-(s : ℝ))) positive gs ∧
          (μ.restrict (range (e ∘ (Subtype.val : U → V)))).map
            (fun x => maximalIntegralCurve Z x ((t : ℝ)-s)) =
              ν.restrict (range (j ∘ (Subtype.val : W → V'))) := by
  intro R ord n A X J c potential s t V V' e j native native' closed closed' G product Z smooth
    unit field U W D alive endpoint μ ν source target gs gt positive
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  have metric := P.original_maximal_characteristic_scales_vertical_metric
    full conc vanish good σ hσ K W0 G product Z smooth unit field
  have density := P.original_maximal_characteristic_conserves_potential_and_scales_density
    full conc vanish good σ hσ K W0 Z smooth field
  refine ⟨P.original_survivor_slice_pullback_metric σ K c n s t
    ((P.originalOpenPairs_times full none).le s.property)
    ((P.originalOpenPairs_times full none).le t.property) e native j native'
    G product Z smooth U W D alive endpoint metric, ?_⟩
  exact P.original_survivor_restricted_measure_transport full σ K c n s t e j native native'
    closed closed' G product Z smooth U W D alive endpoint metric
    (fun x r hr => (density x r hr).2) μ ν source target

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
