/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupWindowEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupOrbifoldCore
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedStationaryPast
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AllPoleRoundSlab

/-! # The cylindrical Nash floor tested on the actual stationary orbifold -/
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.SphericalEnd
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {X : Type u} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X]
  [WeaklyLocallyCompactSpace X] {A : BryantOrbifold.Atlas X} (g : BryantOrbifold.RiemannianMetric A)
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

set_option maxHeartbeats 1600000 in
-- The chart carrier is supported twice and has its induced measurable structures.
/-- The raw stationary presentation with a round seed gives the localized entropy
inequality in its own backward transition measure and canonical orbifold volume.
The pole may be singular, and the terminal gaps may approach zero. -/
theorem ae_round_floor_le_orbifold_window
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} {S : ClosedFlowSource.{u}}
    (hB : IsFiniteTimeBlowupPair S.flow P) (hdom : Iio (0 : ℝ) ⊆ P.times)
    {e : SliceCoordinates X (P.flow.restrict hdom)} {sm : (X → ℝ) → Prop}
    {Lop : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => g.lengthEDist) sm (fun _ => Lop))
    (hcut : ∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    {t : ℕ → Ico 0 S.endTime} {pole : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]
    (hconv : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (pole n) (l n)) P)
    {t₀ : P.times} {p₀ : P.flow.Slice t₀} {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (h₀ : P.IsTangentFlowAtInfinity t₀ p₀ Q₀) (hround : HasRoundThreeCylinderSlices Q₀)
    (b : Iio (0 : ℝ)) (x : X) {u v : ℝ} (huv : u ≤ v) (hv : v < b) :
    ∀ᵐ s : ℝ, ∀ hs : s ∈ Icc u v,
      let Ω := (backwardProbabilityIn e b x ⟨s,hs.2.trans_lt hv⟩ : Measure X)
      ∀ T : Set X, MeasurableSet T → ∀ h : X → ℝ, Measurable h → 0 < Ω.real T →
        (∀ y ∈ T, 0 ≤ h y) → IntegrableOn h T Ω →
        IntegrableOn (fun y => Real.exp (-h y)) T g.volume → ∀ Z > (0 : ℝ),
        perelmanDensityPrefactor 4 ((b : ℝ)-s) * (∫ y in T, Real.exp (-h y) ∂g.volume) ≤ Z →
        (Real.log 2 + Real.log Real.pi / 2 - 3 / 2) + 2 ≤
          (∫ y in T, h y ∂Ω) / Ω.real T + Real.log (Z / Ω.real T) +
            Real.sqrt ((1 - Ω.real T) / Ω.real T * (4 + 4 * ((b : ℝ) - s))) := by
  let a := u - 2
  let pt : P.times := ⟨b,hdom b.2⟩
  let q : P.flow.Slice pt := e b x
  have ha : a < (pt : ℝ) := by change u-2 < b; linarith
  let W₀ := Real.log 2 + Real.log Real.pi / 2 - 3 / 2
  obtain ⟨B,hB'⟩ := exists_round_entropy_radiusAtlas_at_every_pole hB hdom he hcut hconv h₀
    hround pt q ha
  let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt b.2)
  let ν := P.closedPointedPastMeasure pt q hW B.greatest
  obtain ⟨_,⟨y,⟨D⟩⟩,hN⟩ := hB'
  have hH := S.isHConcentrated_of_stationary_presentation hB hdom he hcut
  have hH' := (hH.restrict P.flow hW).restrictSupport ν
  have hf (s : ℝ) (hs : s ∈ Icc u v) (ε : ℝ) (hε : 0 < ε) := hN ((b : ℝ)-s)
    (sub_pos.mpr (hs.2.trans_lt hv)) (show a ≤ (b : ℝ) - ((b : ℝ)-s) by dsimp [a]; linarith [hs.1])
    ε hε
  have h := D.ae_marked_window_entropy hH'
    (P.closedPointedPast_hasSingletonSlice pt q hW B.greatest)
    (show a+1 < u by dsimp [a]; linarith) huv hv W₀
    (fun s hs ε hε => by simpa only [pt,W₀,sub_sub_cancel] using hf s hs ε hε) g.volume
  filter_upwards [h] with s hw
  intro hs Ω T hT h hm
  have hsb := hs.2.trans_lt hv
  have hst : s ∈ Ioc a (b : ℝ) := ⟨by dsimp [a]; linarith [hs.1],hsb.le⟩
  let st : Ioc a (b : ℝ) := ⟨s,hst⟩
  let J := markedPastCoordinates hdom e b x hW B.greatest st hsb
  have hvol (i : D.2.2.chartIndex) (ht : s ∈ interior (D.2.2.chart i).lim.times)
      (L : Set (D.2.2.chart i).lim.Carrier) (hL : IsCompact L) :
      g.volume (J '' ((D.2.2.chart i).lim.slice ⟨s,interior_subset ht⟩ '' L)) =
        riemannianVolumeMeasure (𝓡 (D.2.2.chart i).lim.dim) (D.2.2.chart i).lim.Carrier
          ((D.2.2.chart i).lim.metric s) L := by
    refine (congrArg (fun U : Set X => g.volume U) (Set.image_image J
      ((D.2.2.chart i).lim.slice ⟨s,interior_subset ht⟩) L)).trans ?_
    exact tendsto_nhds_unique (D.tendsto_physicalCore_orbifoldVolume g hdom hW he i
      ⟨s,interior_subset ht⟩ hsb hL) (D.tendsto_physicalCore_volume i (interior_subset ht) hsb hL)
  have hresult := hw hst hs J hvol T hT h hm
  have hmap := map_markedPastCoordinates hdom e b x hW B.greatest st hsb
  change ((ofConjugateHeatFlowSupport ν).conjugate.probability st).toMeasure.map J = Ω at hmap
  dsimp only at hresult
  rw [hmap] at hresult
  exact hresult

end BryantBlueprint.SphericalEnd
