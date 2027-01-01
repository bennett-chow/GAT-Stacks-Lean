/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HilbertTriple.EndpointTrace

/-! Complete implementation frontier and actual full-telescope assembly.
No internal frontier is a hypothesis of the headline OriginalFamily/NativeContract.
This SOURCE phase does not assert a proof of the remaining frontier. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Pro.HilbertTriple
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Energy passage to the produced uniform limit; all inputs are honest convergence
facts produced by the internal approximation stage, not external geometric fields. -/
def EnergyLimitContract : Prop :=
  ∀ (ι : V →L[ℝ] W) T, 0 < T →
  ∀ (u : timeL2 V T) (w : timeH1 (V →L[ℝ] ℝ) T)
    (v : ℕ → timeH1 V T) (U : ℝ → W),
    Tendsto (fun n => (v n).toFunL2) atTop (𝓝 u) →
    Tendsto (fun n => (massOnV V W ι).compLpL 2 (timeMeasure T) (v n).deriv)
      atTop (𝓝 w.deriv) →
    TendstoUniformlyOn (fun n t => ι ((v n).toFun t)) U atTop (Icc (0 : ℝ) T) →
    IntervalEnergy V W T u w U

/-- Explicit remaining native dependency forest, not a supplied-data structure. -/
def AnalyticFrontier : Prop :=
  ReflectionContract V ∧ ApproximationContract V W ∧
  UniformEstimateContract V W ∧ DifferenceEstimateContract V W ∧
  ProductLimitContract V ∧ IntervalLimitContract ∧
  ContinuousLimitContract V W ∧ EnergyLimitContract V W

omit [CompleteSpace V] [CompleteSpace W]

/-- Coherent final assembly from the three genuinely analytic internal producers.
These are proof-dependency arguments only; final public theorem must supply all three. -/
theorem native_of_internal_producers
    (happrox : ApproximationContract V W) (hlimit : ContinuousLimitContract V W)
    (henergy : EnergyLimitContract V W) : NativeContract V W := by
  intro ι _ _ T hT u w hw
  obtain ⟨v, _, _, hv, hgd⟩ := happrox ι T hT u w hw
  obtain ⟨U, huni, hc, hae, hmass⟩ := hlimit ι T hT u w hw v hv hgd
  refine ⟨U, hc, hae, hmass, henergy ι T hT u w v U hv hgd huni, ?_⟩
  exact both_strong_traces W T hT U hc

/-- Original/native/uniqueness all appear literally in the complete target. -/
theorem full_of_native (h : NativeContract V W) : FullTraceFamily V W := by
  refine ⟨original_of_native V W h, h, ?_⟩
  intro ι T hT u w U Z hU hZ
  exact trace_unique V W ι T hT u w U Z hU hZ
end Pro.HilbertTriple
