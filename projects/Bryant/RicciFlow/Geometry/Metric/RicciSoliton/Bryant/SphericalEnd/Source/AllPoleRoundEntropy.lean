/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryPoleEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundSeedPhysicalEntropy

/-! # The round three-cylinder Nash entropy at every pole of the physical source -/
noncomputable section
open Set Function Filter MeasureTheory Topology TopologicalSpace Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped ENNReal NNReal Topology
universe u
namespace BryantBlueprint.SphericalEnd

/-- For every spacetime pole, the original first-scale Ricci metrics attain the sharp
round lower floor at every fixed positive lag, in the limiting sense encoded by the
profile. Every measured blowdown at this pole realizes that exact Nash constant. -/
theorem round_nash_profile_at_all_poles
    {X : Type u} [TopologicalSpace X] {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times) {e : SliceCoordinates X (P.flow.restrict hdom)}
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    {S : ClosedFlowSource.{u}} {t₀ : ℕ → Ico 0 S.endTime}
    {p₀ : ∀ n, S.flow.Slice (t₀ n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]
    (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t₀ n) (p₀ n) (l n)) P)
    (hP : P.flow.IsHConcentrated (bamlerHn 4)) {s : P.times} {p : P.flow.Slice s}
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (h₀ : P.IsTangentFlowAtInfinity s p Q₀)
    (hround : HasRoundThreeCylinderSlices Q₀) (t : P.times) (q : P.flow.Slice t) :
    let W := Real.log 2 + Real.log Real.pi / 2 - 3 / 2
    Nonempty (FirstScaleNashProfile S P t q t₀ p₀ l W) ∧
      ∀ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), P.IsTangentFlowAtInfinity t q Q →
        ∃ E : EntropyFlatTangent S Q, E.entropy = W := by
  obtain ⟨E,hF,hE⟩ := exists_seed_entropy_profile_at_every_spacetime_point hdom he hcut hc hP h₀ t q
  simpa only [E.entropy_eq_round_three hround] using And.intro hF hE

end BryantBlueprint.SphericalEnd
