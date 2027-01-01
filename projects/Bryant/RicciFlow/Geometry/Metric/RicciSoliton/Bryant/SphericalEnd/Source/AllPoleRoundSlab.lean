/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashAnchoredSlabKernel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AllPoleRoundEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupContinuity

/-! # Every marked stationary pole carries an original radius atlas with sharp round entropy -/
noncomputable section
open Set Function Filter MeasureTheory Topology TopologicalSpace Bamler
open Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal Topology Manifold
universe u
namespace BryantBlueprint
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    {b : P.times} {q : P.flow.Slice b} {t : ℕ → Ico 0 S.endTime}
    {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {W : ℝ}

/-- The sharp source entropy floor survives construction of the native first-blowup
curvature radius atlas. The heat kernel in the estimate is exactly the one in the
original-source canonical flow of this atlas. -/
theorem FirstScaleNashProfile.exists_radiusAtlas_with_entropy_floor
    (A : FirstScaleNashProfile S P b q t p l W)
    (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (hH : P.flow.IsHConcentrated (bamlerHn 4)) (ht : P.flow.IsTimeContinuous)
    (hdom : Iio (0 : ℝ) ⊆ P.times) {a : ℝ} (ha : a < b) :
    ∃ B : FirstBlowupSlab S t p l a b,
      let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset b.2))
      let ν := P.closedPointedPastMeasure b q hW B.greatest
      let Q := ofConjugateHeatFlowSupport ν
      Tendsto (fun n => fDistance (B.pair n) Q ∅) atTop (𝓝 0) ∧
      (∃ y : Q.flow.Slice ⟨b,B.greatest.1⟩, Nonempty (B.RadiusAtlas ν y)) ∧
      ∀ r > (0 : ℝ), a ≤ (b : ℝ) - r → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
        W - ε < pointedNashEntropy (B.metric n) (B.normalizedKernel n (B.kernel n))
          ((b : ℝ) - r) b (B.physicalPole n) := by
  obtain ⟨B,κ,hκ,hi,hb,hx,hh,hlim⟩ := A.exists_anchored_firstBlowupSlab hc hdom ha
  refine ⟨B,?_⟩
  intro hW ν Q
  obtain ⟨D,_,_,hD⟩ := exists_convergesWithin B.pair Q ∅
    (fun _ => empty_subset _) (empty_subset _) hlim
  have hcon : Q.flow.IsHConcentrated (bamlerHn 4) := (hH.restrict P.flow hW).restrictSupport ν
  have hf := P.closedPointedPast_isTimeContinuous b q hW B.greatest ht
  obtain ⟨y⟩ := Q.nonempty_slice ⟨b,B.greatest.1⟩
  exact ⟨hlim,⟨y,B.nonempty_radiusAtlas ν hcon (Q.flow.isTimeContinuous_iff_past_future.mp hf).2
    (P.closedPointedPast_hasSingletonSlice b q hW B.greatest) y hD.2⟩,
    fun _ hr ha _ hε => A.eventually_slab_nash_lower B κ hκ hi hb hx hh hr ha hε⟩

namespace SphericalEnd

/-- At any prescribed pole and finite backward slab, the actual smooth closed-source
flows admitting the curvature atlas satisfy the sharp cylindrical entropy floor. -/
theorem exists_round_entropy_radiusAtlas_at_every_pole
    {X : Type u} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    (hB : IsFiniteTimeBlowupPair S.flow P) (hdom : Iio (0 : ℝ) ⊆ P.times)
    {e : SliceCoordinates X (P.flow.restrict hdom)}
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    {s : P.times} {p₀ : P.flow.Slice s} {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (h₀ : P.IsTangentFlowAtInfinity s p₀ Q₀) (hround : HasRoundThreeCylinderSlices Q₀)
    (b : P.times) (q : P.flow.Slice b) {a : ℝ} (ha : a < b) :
    ∃ B : FirstBlowupSlab S t p l a b,
      let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset b.2))
      let ν := P.closedPointedPastMeasure b q hW B.greatest
      let Q := ofConjugateHeatFlowSupport ν
      Tendsto (fun n => fDistance (B.pair n) Q ∅) atTop (𝓝 0) ∧
      (∃ y : Q.flow.Slice ⟨b,B.greatest.1⟩, Nonempty (B.RadiusAtlas ν y)) ∧
      ∀ r > (0 : ℝ), a ≤ (b : ℝ) - r → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
        (Real.log 2 + Real.log Real.pi / 2 - 3 / 2) - ε <
          pointedNashEntropy (B.metric n) (B.normalizedKernel n (B.kernel n))
            ((b : ℝ) - r) b (B.physicalPole n) := by
  have hH := S.isHConcentrated_of_stationary_presentation hB hdom he hcut
  obtain ⟨⟨A⟩,_⟩ := round_nash_profile_at_all_poles hdom he hcut hc hH h₀ hround b q
  exact A.exists_radiusAtlas_with_entropy_floor hc hH
    (S.isTimeContinuous_of_stationary_presentation hB hdom he hcut) hdom ha

end SphericalEnd
end BryantBlueprint
