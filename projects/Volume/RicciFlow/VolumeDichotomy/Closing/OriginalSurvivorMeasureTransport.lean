/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalSurvivorSliceHomothety
import RicciFlow.VolumeDichotomy.ClosedCharacteristicCutoffMass
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedDistinguishedTransportOnEmbeddedSurvivingSlices

/-! # Restricted measure transport on the actual native survivor domains -/
noncomputable section
open MeasureTheory RicciFlow.Analysis.Heat.SmoothKernel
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
/-- On the actual two open survivor domains, vertical metric scaling and the
actual calibrated density law transport the prescribed embedded slice measures.
No full survival or full-mass survivor assertion is included. -/
theorem original_survivor_restricted_measure_transport
    (full : Q.times = Iic 0) (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    {H : ℝ≥0} (conc : (P.originalOpenPairs none).flow.IsHConcentrated H) (n : ℕ) :
    let R := P.originalOpenPairs none
    let ord : R.times.OrdConnected :=
      (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
    let A := range fun i => (K i).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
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
        (U : Opens V) (W : Opens V') (D : U ≃ₘ⟮𝓡 n, 𝓡 n⟯ W)
        (_ : ∀ x : U, (t : ℝ)-s ∈ maximalIntegralCurveInterval Z (e x.val))
        (_ : ∀ x : U, j (D x).val = maximalIntegralCurve Z (e x.val) ((t : ℝ)-s)),
        (∀ (x : X) (v w : TangentSpace J x),
          mvfderiv J CoveredSpacetime.clock x v = 0 →
          mvfderiv J CoveredSpacetime.clock x w = 0 →
          ∀ r ∈ maximalIntegralCurveInterval Z x,
            let Ψ (y : X) := maximalIntegralCurve Z y r
            G.inner (Ψ x) (mfderiv J J Ψ x v) (mfderiv J J Ψ x w) =
              (-CoveredSpacetime.clock (Ψ x))/(-CoveredSpacetime.clock x) * G.inner x v w) →
        (∀ (x : X) (r : ℝ) (_ : r ∈ maximalIntegralCurveInterval Z x),
          let y := maximalIntegralCurve Z x r
          nonterminalDensity ord R.conjugate (CoveredRegularSpacetime.nativePoint x).val =
            (Real.sqrt ((0-CoveredSpacetime.clock y)/(0-CoveredSpacetime.clock x)))^n *
              nonterminalDensity ord R.conjugate (CoveredRegularSpacetime.nativePoint y).val) →
        ∀ (μ ν : Measure X),
          μ.comap e = (R.conjugate.probability s : Measure _).comap
            (fun x : V => SliceManifold.toSlice (F := R.flow) s.2 x.val) →
          ν.comap j = (R.conjugate.probability t : Measure _).comap
            (fun x : V' => SliceManifold.toSlice (F := R.flow) t.2 x.val) →
          (μ.restrict (range (e ∘ (Subtype.val : U → V)))).map
            (fun x => maximalIntegralCurve Z x ((t : ℝ)-s)) =
              ν.restrict (range (j ∘ (Subtype.val : W → V'))) := by
  intro R ord A X J s t V V' e j native native' closed closed' G product Z smooth
    U W D alive endpoint scaling density μ ν source target
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  let : BorelSpace X := borelSpace_borelOf _
  have non := P.originalOpenPairs_nontrivial full none
  let : SecondCountableTopology (SliceManifold R.flow (s : ℝ) n) :=
    SliceManifold.secondCountableTopology ord non
  let : SecondCountableTopology (SliceManifold R.flow (t : ℝ) n) :=
    SliceManifold.secondCountableTopology ord non
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 n) V.isOpen)
  let : SigmaCompactSpace V' := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 n) V'.isOpen)
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 n) U.isOpen)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 n) W.isOpen)
  have hs : (s : ℝ) < 0 := (P.originalOpenPairs_times full none).le s.property
  have ht : (t : ℝ) < 0 := (P.originalOpenPairs_times full none).le t.property
  have openR : IsOpen R.times := (P.originalOpenPairs_times full none).symm ▸ isOpen_Iio
  have interiorS : (s : ℝ) ∈ interior R.times :=
    mem_interior_iff_mem_nhds.mpr (openR.mem_nhds s.property)
  have interiorT : (t : ℝ) ∈ interior R.times :=
    mem_interior_iff_mem_nhds.mpr (openR.mem_nhds t.property)
  let c := Real.sqrt ((-(t : ℝ))/(-(s : ℝ)))
  have ratio : 0 < (-(t : ℝ))/(-(s : ℝ)) := div_pos (neg_pos.mpr ht) (neg_pos.mpr hs)
  have cp : 0 < c := Real.sqrt_pos.mpr ratio
  have square : c^2 = (-(t : ℝ))/(-(s : ℝ)) := Real.sq_sqrt ratio.le
  let gs := ((SliceManifold.metric R.flow (s : ℝ) n).restrictOpen V).restrictOpen U
  let gt := ((SliceManifold.metric R.flow (t : ℝ) n).restrictOpen V').restrictOpen W
  have metric : Diffeomorph.pullbackMetricCross gt D =
      scaleMetric (c^2) (sq_pos_of_pos cp) gs := by
    have nativeMetric := P.original_survivor_slice_pullback_metric σ K conc n s t hs ht
      e native j native' G product Z smooth U W D alive endpoint scaling
    apply nativeMetric.trans
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner,square]
    rfl
  let Ψ (x : X) := maximalIntegralCurve Z x ((t : ℝ)-s)
  have meas : Measurable Ψ :=
    (measurable_maximal_characteristic Z smooth).comp (measurable_id.prodMk measurable_const)
  have calibrated (x : U) :
      nonterminalDensity ord R.conjugate (x.val.val : R.flow.regularPart) =
        c^n * nonterminalDensity ord R.conjugate ((D x).val.val : R.flow.regularPart) := by
    have law := density (e x.val) ((t : ℝ)-s) (alive x)
    dsimp only at law
    rw [← endpoint x,native,native'] at law
    have cs : CoveredSpacetime.clock (e x.val) = s :=
      (congrArg (fun p : R.flow.regularPart => (p.val.time : ℝ)) (native x.val)).trans
        x.val.val.time_val
    have ct : CoveredSpacetime.clock (j (D x).val) = t :=
      (congrArg (fun p : R.flow.regularPart => (p.val.time : ℝ)) (native' (D x).val)).trans
        (D x).val.val.time_val
    simpa only [cs,ct,zero_sub,c] using law
  exact embedded_survivor_transport_of_calibrated_homothety R ord non s t interiorS interiorT n
    V V' U W D μ ν e j closed.measurableEmbedding closed'.measurableEmbedding source target
    Ψ meas (fun x => (endpoint x).symm) cp metric calibrated

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
