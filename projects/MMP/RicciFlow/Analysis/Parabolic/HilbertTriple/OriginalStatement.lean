/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
/-! Full V-H-V* trace producer, beyond the already-timeH1 continuous-image lemma. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.MovingHodge
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
/-- This is the original H pairing into V*, not an assumed identification V=H. -/
def referenceMassDual (ι : V →L[ℝ] W) (f : W) : V →L[ℝ] ℝ :=
  (innerSL ℝ f).comp ι
/-- The sharp trace/energy theorem is an explicit new proof obligation, not a field of
    the geometric data and not supplied by the pinned weak LionsMagenes wrapper. -/
def FixedTripleTraceContract (ι : V →L[ℝ] W) : Prop :=
  Function.Injective ι → DenseRange ι → ∀ T : ℝ, 0 < T →
  ∀ (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T) (f₀ : W),
    (fun t => referenceMassDual V W ι (ι (u t))) =ᵐ[timeMeasure T] w.toFun →
    w.initial = referenceMassDual V W ι f₀ →
    ∃ U : ℝ → W, ContinuousOn U (Icc (0 : ℝ) T) ∧
      U =ᵐ[timeMeasure T] (fun t => ι (u t)) ∧ U 0 = f₀ ∧
      (∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
        IntervalIntegrable (fun t => (w.deriv t) (u t)) volume a b ∧
        ‖U b‖ ^ 2 - ‖U a‖ ^ 2 = ∫ t in a..b, 2 * (w.deriv t) (u t))
omit [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Once produced, continuity gives the genuine strong one-sided endpoint trace. -/
theorem endpoint_strong_trace (T : ℝ) (hT : 0 ≤ T) (U : ℝ → W)
    (hU : ContinuousOn U (Icc (0 : ℝ) T)) :
    Tendsto U (𝓝[Icc (0 : ℝ) T] 0) (𝓝 (U 0)) ∧
    Tendsto U (𝓝[Icc (0 : ℝ) T] T) (𝓝 (U T)) := by
  exact ⟨hU 0 ⟨le_rfl, hT⟩, hU T ⟨hT, le_rfl⟩⟩
end Pro.MovingHodge
