/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.OriginalStatement
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Energy
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Multiplication
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Proposed native trace family; SOURCE only, not elaborated or proved. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The original middle-space pairing, bundled continuously in its first argument. -/
def massEmbedding (ι : V →L[ℝ] W) : W →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V W ℝ).flip ι).comp (innerSL ℝ)

/-- The mass map on V. This is not a Riesz identification of V with W. -/
def massOnV (ι : V →L[ℝ] W) : V →L[ℝ] V →L[ℝ] ℝ :=
  (massEmbedding V W ι).comp ι

/-- Genuine native dual time derivative compatibility, with no trace conclusion. -/
def Compatible (ι : V →L[ℝ] W) (T : ℝ)
    (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T) : Prop :=
  (fun t => massOnV V W ι (u t)) =ᵐ[timeMeasure T] w.toFun

/-- All oriented intervals, including a=b and reversed endpoints. -/
def IntervalEnergy (T : ℝ) (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T)
    (U : ℝ → W) : Prop :=
  ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
    IntervalIntegrable (fun t => (w.deriv t) (u t)) volume a b ∧
    ‖U b‖ ^ 2 - ‖U a‖ ^ 2 = ∫ t in a..b, 2 * (w.deriv t) (u t)

/-- Produced properties. No component is an input of the headline producer. -/
def IsTrace (ι : V →L[ℝ] W) (T : ℝ)
    (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T) (U : ℝ → W) : Prop :=
  ContinuousOn U (Icc (0 : ℝ) T) ∧
  U =ᵐ[timeMeasure T] (fun t => ι (u t)) ∧
  (∀ t ∈ Icc (0 : ℝ) T, massEmbedding V W ι (U t) = w.toFun t) ∧
  IntervalEnergy V W T u w U ∧
  Tendsto U (𝓝[Icc (0 : ℝ) T] 0) (𝓝 (U 0)) ∧
  Tendsto U (𝓝[Icc (0 : ℝ) T] T) (𝓝 (U T))

/-- Stronger producer: the terminal dual value is also represented in W. -/
def NativeContract : Prop :=
  ∀ (ι : V →L[ℝ] W), Function.Injective ι → DenseRange ι →
  ∀ T : ℝ, 0 < T → ∀ (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T),
    Compatible V W ι T u w → ∃ U : ℝ → W, IsTrace V W ι T u w U

/-- Uniqueness is on the closed interval, not at irrelevant exterior times. -/
def UniquenessContract : Prop :=
  ∀ (ι : V →L[ℝ] W) T, 0 < T →
  ∀ (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T) (U Z : ℝ → W),
    IsTrace V W ι T u w U → IsTrace V W ι T u w Z → EqOn U Z (Icc (0 : ℝ) T)

/-- Exact original telescope, retaining both independent complete real Hilbert spaces. -/
def OriginalFamily : Prop :=
  ∀ ι : V →L[ℝ] W, Pro.MovingHodge.FixedTripleTraceContract V W ι

/-- Both the literal original conclusion and the stronger native output remain required. -/
def FullTraceFamily : Prop :=
  OriginalFamily V W ∧ NativeContract V W ∧ UniquenessContract V W

omit [CompleteSpace V] [CompleteSpace W]

/-- Evaluation of the original middle-space mass pairing. -/
@[simp] theorem massEmbedding_apply (ι : V →L[ℝ] W) (f : W) (v : V) :
    massEmbedding V W ι f v = inner ℝ f (ι v) := rfl

/-- Evaluation of the mass pairing after the given dense embedding. -/
@[simp] theorem massOnV_apply (ι : V →L[ℝ] W) (v z : V) :
    massOnV V W ι v z = inner ℝ (ι v) (ι z) := rfl

/-- Literal original mass map, not just an isomorphic dual. -/
theorem massEmbedding_original (ι : V →L[ℝ] W) (f : W) :
    massEmbedding V W ι f = Pro.MovingHodge.referenceMassDual V W ι f := rfl

/-- Density alone makes the actual mass embedding injective. -/
theorem massEmbedding_injective (ι : V →L[ℝ] W) (hd : DenseRange ι) :
    Function.Injective (massEmbedding V W ι) := by
  intro f g h
  have heq : (innerSL ℝ f : W → ℝ) = (innerSL ℝ g : W → ℝ) := by
    apply DenseRange.equalizer hd (innerSL ℝ f).continuous (innerSL ℝ g).continuous
    funext v
    exact congrArg (fun L : V →L[ℝ] ℝ => L v) h
  have hfg : inner ℝ (f - g) (f - g) = 0 := by
    have hv := congrFun heq (f - g)
    simpa only [innerSL_apply_apply, inner_sub_left, sub_eq_zero] using hv
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hfg)

/-- The interval uniqueness argument uses full support of Lebesgue time measure. -/
theorem trace_unique (ι : V →L[ℝ] W) (T : ℝ) (hT : 0 < T)
    (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T) (U Z : ℝ → W)
    (hU : IsTrace V W ι T u w U) (hZ : IsTrace V W ι T u w Z) :
    EqOn U Z (Icc (0 : ℝ) T) := by
  exact Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT) (hU.2.1.trans hZ.2.1.symm) hU.1 hZ.1
end Pro.HilbertTriple
