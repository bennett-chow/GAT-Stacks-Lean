/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairWindowKernelVariance
import RicciFlow.Bamler.MetricFlow.PairSeparableWindow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryVariance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PointedLimits

/-! # H-concentration at every time of a stationary geometric limit

Compact-window convergence may discard every prescribed individual time.
After extracting nested retained time sets, common time translation in the
geometric presentation restores the variance inequality at every pair of times.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Bamler Function
open scoped Topology ENNReal
noncomputable section
namespace BryantBlueprint
universe u
variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SigmaCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- H-concentration passes from a weakly convergent sequence to a fully defined
stationary limit, even though the convergence retains no prescribed time. -/
theorem FConvergesOnCompactIntervals.isHConcentrated_of_stationary
    {I : ℕ → Set ℝ} {R : ∀ n, MetricFlowPair.{u} (I n)}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hc : FConvergesOnCompactIntervals R P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) {e : SliceCoordinates X (P.flow.restrict hdom)}
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    {H : NNReal} (hH : ∀ n, (R n).flow.IsHConcentrated H) : P.flow.IsHConcentrated H := by
  obtain ⟨A, C, hconv⟩ := hc
  obtain ⟨D, _, hsep, hD⟩ := hconv.exists_separable
  have hI : (limitFamilyTimes I (Iio 0) none).OrdConnected := ordConnected_Iio
  obtain ⟨κ, _, E, hE, _, _, hnull, _, hK, _⟩ := hD.exists_subsequence_timewise hI
  let (t : A) : SeparableSpace ((D.reindex (Option.map κ)).Space t) := hsep t
  have hpart : (P.flow.restrict hdom).IsHConcentrated H := by
    apply SphericalEnd.isHConcentrated_of_stationary_retained he hcut hE hnull
    intro k a b ha hb hab x y
    exact MetricFlowPair.ConvergesWithinOnCompacts.kernel_variance_le_of_retained_window
      (P := fun o => limitFamily R P (o.map κ)) (C := D.reindex (Option.map κ))
      (J := Iio 0 \ E k) hI (hK k) (fun n => hH (κ n))
      ⟨a, hdom a.2⟩ ⟨b, hdom b.2⟩ (show (a : ℝ) ∈ Iio 0 \ E k from ⟨a.2, ha⟩)
      (show (b : ℝ) ∈ Iio 0 \ E k from ⟨b.2, hb⟩) hab x y
  intro a b hab x y
  exact hpart ⟨a, P.subset a.2⟩ ⟨b, P.subset b.2⟩ hab x y

end BryantBlueprint
