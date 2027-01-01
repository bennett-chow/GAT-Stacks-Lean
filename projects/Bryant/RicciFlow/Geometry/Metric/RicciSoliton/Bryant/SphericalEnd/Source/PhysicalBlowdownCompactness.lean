/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AncientBlowdownCompactness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryEntropyFlat
import RicciFlow.Bamler.MetricFlow.TangentFlowFullWindow

/-! # Every blowdown scale sequence has a tangent realized by the original closed flows -/

noncomputable section
open Set Filter MeasureTheory Bamler Function
open scoped Topology NNReal ENNReal
namespace BryantBlueprint
universe u
open MetricFlow MetricFlowPair Bamler.SmoothFlow

/-- At every original pole and every sequence of scales tending to zero, a
subsequence converges on the entire ancient interval. Its limiting pair has
an entropy-flat approximation on the same prescribed closed Ricci flow. -/
theorem ClosedFlowSource.exists_physical_blowdown_subsequence
    {X : Type u} [TopologicalSpace X] [WeaklyLocallyCompactSpace X] (S : ClosedFlowSource.{u})
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) {e : SliceCoordinates X (P.flow.restrict hdom)}
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    (s : P.times) (q : P.flow.Slice s) (l : ℕ → ℝ≥0) [hl : ∀ i, NeZero (l i)]
    (hzero : Tendsto (fun i => (l i : ℝ)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Q : MetricFlowPair.{u} (Iic (0 : ℝ)),
      Q.flow.IsHConcentrated (bamlerHn 4) ∧
      (∀ v, Q.conjugate.variance v ≤ ENNReal.ofReal ((bamlerHn 4 : ℝ≥0) * -(v : ℝ))) ∧
      @MetricFlowPair.IsTangentFlowAlong _ P s q Q (l ∘ σ) (fun i => hl (σ i)) ∧
      Nonempty (EntropyFlatTangent S Q) := by
  have hP := S.isHConcentrated_of_stationary_presentation hB hdom he hcut
  have hs : Iic (s : ℝ) ⊆ P.times :=
    fun _ h => hdom (mem_Iio.mpr ((mem_Iic.mp h).trans_lt (P.subset s.2)))
  obtain ⟨σ, hσ, Q, hH, hv, ha⟩ :=
    SphericalEnd.exists_concentrated_tangent_subsequence P.flow s hs hP q l
  let : ∀ i, NeZero ((l ∘ σ) i) := fun i => hl (σ i)
  have htan : P.IsTangentFlowAlong s q Q (l ∘ σ) := isTangentFlowAlong_iff.mpr ha
  exact ⟨σ, hσ, Q, hH, hv, htan, exists_entropyFlatTangent S hB hP s q
    (htan.isTangentFlowAtInfinity (hzero.comp hσ.tendsto_atTop))⟩

end BryantBlueprint
