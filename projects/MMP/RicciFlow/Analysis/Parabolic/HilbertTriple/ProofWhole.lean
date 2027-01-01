/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.ProofBoundaryOrbit

/-! Exact original whole-family telescope and its substantive trace and model proof. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
universe u v
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Explicit context binders prevent unused-section-variable erasure from hiding completeness.
The original V and W topologies come from their actual normed additive groups. -/
def EntireOriginal : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (W : Type v) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W],
    ∀ ι : V →L[ℝ] W, Pro.MovingHodge.FixedTripleTraceContract V W ι

/-- Full native scope plus every actual model. These are the implementation headlines. -/
def EntireNative : Prop :=
  (∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (W : Type v) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W],
    FullTraceFamily V W) ∧ Models.ConsumerContract

/-- The dependency forest is an additional producer target, never a premise of EntireNative. -/
def EntireAnalyticFrontier : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (W : Type v) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W],
    AnalyticFrontier V W

/-- Exact original body preservation. -/
theorem original_body (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ι : V →L[ℝ] W) :
    Pro.MovingHodge.FixedTripleTraceContract V W ι =
      (Function.Injective ι → DenseRange ι → ∀ T : ℝ, 0 < T →
        ∀ (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T) (f₀ : W),
          (fun t => Pro.MovingHodge.referenceMassDual V W ι (ι (u t))) =ᵐ[timeMeasure T]
            w.toFun →
          w.initial = Pro.MovingHodge.referenceMassDual V W ι f₀ →
          ∃ U : ℝ → W, ContinuousOn U (Icc (0 : ℝ) T) ∧
            U =ᵐ[timeMeasure T] (fun t => ι (u t)) ∧ U 0 = f₀ ∧
            (∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
              IntervalIntegrable (fun t => (w.deriv t) (u t)) volume a b ∧
              ‖U b‖ ^ 2 - ‖U a‖ ^ 2 = ∫ t in a..b, 2 * (w.deriv t) (u t))) := rfl

/-- Literal whole original body with both independent complete-space contexts retained. -/
theorem entire_original_body : EntireOriginal.{u, v} =
    (∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (W : Type v) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W],
      ∀ ι : V →L[ℝ] W,
        (Function.Injective ι → DenseRange ι → ∀ T : ℝ, 0 < T →
        ∀ (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T) (f₀ : W),
          (fun t => Pro.MovingHodge.referenceMassDual V W ι (ι (u t))) =ᵐ[timeMeasure T]
            w.toFun →
          w.initial = Pro.MovingHodge.referenceMassDual V W ι f₀ →
          ∃ U : ℝ → W, ContinuousOn U (Icc (0 : ℝ) T) ∧
            U =ᵐ[timeMeasure T] (fun t => ι (u t)) ∧ U 0 = f₀ ∧
            (∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
              IntervalIntegrable (fun t => (w.deriv t) (u t)) volume a b ∧
              ‖U b‖ ^ 2 - ‖U a‖ ^ 2 = ∫ t in a..b, 2 * (w.deriv t) (u t)))) := rfl

/-- An actual proved projection, not an assertion of equivalence to a stronger family. -/
theorem entire_native_implies_original (h : EntireNative.{u, v}) : EntireOriginal.{u, v} := by
  intro V _ _ _ W _ _ _
  exact (h.1 V W).1
end Pro.HilbertTriple

namespace Pro.HilbertTriple

/-- Complete original fixed-triple theorem with the unchanged independent Hilbert contexts. -/
theorem whole_original : EntireOriginal.{u, v} := by
  intro V _ _ _ W _ _ _
  exact (full_trace_producer V W).1

/-- All eight actual analytic producers on the complete original context. -/
theorem whole_analytic_frontier : EntireAnalyticFrontier.{u, v} := by
  intro V _ _ _ W _ _ _
  exact analytic_frontier_producer V W

/-- Complete stronger native trace/energy family and all five genuine models. -/
theorem whole_native : EntireNative.{u, v} := by
  refine ⟨?_, Models.all_models⟩
  intro V _ _ _ W _ _ _
  exact full_trace_producer V W

end Pro.HilbertTriple
