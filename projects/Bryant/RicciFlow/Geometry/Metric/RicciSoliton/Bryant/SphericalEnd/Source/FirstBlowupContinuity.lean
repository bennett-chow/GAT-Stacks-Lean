/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryTimeContinuity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryEntropyFlat
import RicciFlow.Bamler.MetricFlow.ClosedPointedPast

/-! # Time continuity of the stationary first limit and its recentered support pairs -/

noncomputable section
open Set Filter MeasureTheory Bamler TopologicalSpace
open scoped Topology NNReal ENNReal
universe u
namespace BryantBlueprint
open MetricFlow MetricFlowPair SmoothFlow SphericalEnd

/-- Every actual time of the measured stationary finite-time blowup is time continuous. -/
theorem ClosedFlowSource.isTimeContinuous_of_stationary_presentation
    {X : Type u} [TopologicalSpace X] [WeaklyLocallyCompactSpace X] (S : ClosedFlowSource.{u})
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) {e : SliceCoordinates X (P.flow.restrict hdom)}
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ Function.support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1) : P.flow.IsTimeContinuous := by
  let t₁ : Iio (0 : ℝ) := ⟨-1,by norm_num⟩
  let : MetrizableSpace X := (e t₁).isEmbedding.metrizableSpace
  let : SecondCountableTopology X := (e t₁).isEmbedding.secondCountableTopology
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have hF := S.isHConcentrated_of_stationary_presentation hB hdom he hcut
  let G := P.flow.restrict hdom
  obtain ⟨x⟩ := P.nonempty_slice ⟨t₁,hdom t₁.2⟩
  have hsup (t : Iio (0 : ℝ)) : G.sliceSupport t = univ := by
    obtain ⟨b,htb,hb⟩ := exists_between (show (t : ℝ) < 0 from t.2)
    let B : Iio (0 : ℝ) := ⟨b,hb⟩
    let y := e B ((e t₁).symm x)
    rw [G.sliceSupport_eq_kernel_support t B htb y]
    exact (P.flow.sliceSupport_eq_kernel_support ⟨t,hdom t.2⟩ ⟨B,hdom hb⟩ htb y).symm.trans
      (P.sliceSupport_eq_univ _)
  have htime := isTimeContinuous_of_stationary_rows he hcut
    (hF.restrict P.flow hdom) hsup ((e t₁).symm x)
  intro t
  apply IsTimeContinuousAt.of_restrict_of_mem_nhds P.flow hdom t (P.subset t.2) _ (htime _)
  exact Filter.univ_mem' fun v => P.subset v.2

end BryantBlueprint
namespace Bamler.MetricFlowPair
variable {I W : Set ℝ} (P : MetricFlowPair.{u} I) (s : P.times) (x : P.flow.Slice s)
  (hW : W ⊆ P.times) (hT : IsGreatest W (s : ℝ))

theorem closedPointedPast_isTimeContinuous (hc : P.flow.IsTimeContinuous) :
    (P.closedPointedPast s x hW hT).flow.IsTimeContinuous := by
  intro t
  let μ := P.closedPointedPastMeasure s x hW hT
  exact MetricFlow.IsTimeContinuousAt.restrictCarriedSlices (P.flow.restrict hW) _
    (fun _ => Measure.isClosed_support) (fun u v huv z => μ.ae_mem_support_of_lt u v huv z.val) t
    ((hc ⟨t,hW t.2⟩).restrict P.flow hW t)

end Bamler.MetricFlowPair
