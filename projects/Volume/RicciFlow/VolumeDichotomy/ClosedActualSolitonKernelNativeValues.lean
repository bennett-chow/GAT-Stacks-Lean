/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricModelKernelData
import RicciFlow.VolumeDichotomy.ClosedModelTimeRestrictionAtActualHeatConsumers

/-! # The actual soliton tests are the original native observables -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow
open scoped Topology Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The ordinary native forward observable, with its literal original kernel.
Its zero branch merely gives a total function before the prescribed source. -/
def originalNativeForwardObservable
    (s : ↥(Q.times ∩ Iio (0 : ℝ))) (v : (tangentNegativeFlow Q).Slice s → ℝ)
    (p : (P.originalOpenPairs none).flow.SpaceTime) : ℝ := by
  classical
  exact if h : (s : ℝ) < p.time then
    ∫ y, v y ∂(P.originalOpenPairs none).flow.kernel ⟨s,s.2.2,s.2.1⟩ p.time h.le p.point else 0

/-- No change of the original forward kernel or datum occurs on the action's
negative clock. The terminal point is the same original slice point. -/
theorem actual_soliton_forward_native_value
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    {D : Type*} (j : D → X) (s : ↥(Q.times ∩ Iio (0 : ℝ)))
    (v : (tangentNegativeFlow Q).Slice s → ℝ) (t : ↥(Q.times ∩ Iio (0 : ℝ)))
    (prior : (s : ℝ) < t) (x : D) :
    solitonForwardTransition A j s v t x = P.originalNativeForwardObservable s v
      ⟨⟨t,t.2.2,t.2.1⟩,A.phiInv t (j x)⟩ := by
  classical
  simp only [solitonForwardTransition,originalNativeForwardObservable,
    dite_eq_left (show (t : ℝ) ∈ Q.times ∩ Iio (0 : ℝ) ∧ (s : ℝ) < t from ⟨t.property,prior⟩),
    dite_eq_left prior]
  rfl

/-- The later pole remains the outer argument of the two-point density after
both time restrictions, for an arbitrary prescribed terminal probability. -/
theorem actual_soliton_terminal_native_value (full : Q.times = Iic 0)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    {D : Type*} (j : D → X) (b t : ↥(Q.times ∩ Iio (0 : ℝ)))
    (law : ProbabilityMeasure ((tangentNegativeFlow Q).Slice b)) (x : D) :
    solitonTerminalAverage A j b law (-t) x =
      ∫ y, (P.originalOpenPairs none).flow.regularPartHeatKernel ⟨⟨b,b.2.2,b.2.1⟩,y⟩
        ⟨⟨t,t.2.2,t.2.1⟩,A.phiInv t (j x)⟩ ∂law.toMeasure := by
  classical
  have member : -(-(t : ℝ)) ∈ Q.times ∩ Iio (0 : ℝ) := by
    simpa only [neg_neg] using t.property
  simp only [solitonTerminalAverage,dite_eq_left member]
  have same : (⟨-(-(t : ℝ)),member⟩ : ↥(Q.times ∩ Iio (0 : ℝ))) = t :=
    Subtype.ext (neg_neg (t : ℝ))
  rw [same]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y =>
    P.original_comparison_kernel_on_negative_model_clock full ⟨b,y⟩ ⟨t,A.phiInv t (j x)⟩

/-- Equality of the coherent action and the native spacetime orbit gives the
actual forward time germ, including both domain and positive-lag conditions. -/
theorem actual_soliton_forward_native_germ (full : Q.times = Iic 0)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    {D : Type*} (j : D → X) (s : ↥(Q.times ∩ Iio (0 : ℝ)))
    (v : (tangentNegativeFlow Q).Slice s → ℝ) (x : D)
    (z : ℝ → (P.originalOpenPairs none).flow.SpaceTime)
    (orbit : ∀ r : ↥(Q.times ∩ Iio (0 : ℝ)),
      z r = ⟨⟨r,r.2.2,r.2.1⟩,A.phiInv r (j x)⟩)
    {t : ℝ} (neg : t < 0) (prior : (s : ℝ) < t) :
    (fun r => solitonForwardTransition A j s v r x) =ᶠ[𝓝 t]
      (fun r => P.originalNativeForwardObservable s v (z r)) := by
  have nearNegative : ∀ᶠ r : ℝ in 𝓝 t, r < 0 := isOpen_Iio.mem_nhds neg
  have nearPrior : ∀ᶠ r : ℝ in 𝓝 t, (s : ℝ) < r := isOpen_Ioi.mem_nhds prior
  filter_upwards [nearNegative,nearPrior] with r hr hs
  let rr : ↥(Q.times ∩ Iio (0 : ℝ)) :=
    ⟨r,full.ge (mem_Iic.mpr hr.le),mem_Iio.mpr hr⟩
  rw [orbit rr]
  exact P.actual_soliton_forward_native_value A j s v rr hs x

/-- The age reversal in the conjugate test is literal: the native source is
at physical time minus the age, while the prescribed terminal law stays fixed. -/
theorem actual_soliton_terminal_native_germ (full : Q.times = Iic 0)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    {D : Type*} (j : D → X) (b : ↥(Q.times ∩ Iio (0 : ℝ)))
    (law : ProbabilityMeasure ((tangentNegativeFlow Q).Slice b)) (x : D)
    (z : ℝ → (P.originalOpenPairs none).flow.SpaceTime)
    (orbit : ∀ r : ↥(Q.times ∩ Iio (0 : ℝ)),
      z r = ⟨⟨r,r.2.2,r.2.1⟩,A.phiInv r (j x)⟩)
    {a : ℝ} (age : 0 < a) :
    (fun r => solitonTerminalAverage A j b law r x) =ᶠ[𝓝 a]
      (fun r => ∫ y, (P.originalOpenPairs none).flow.regularPartHeatKernel
        ⟨⟨b,b.2.2,b.2.1⟩,y⟩ (z (-r)) ∂law.toMeasure) := by
  have nearAge : ∀ᶠ r : ℝ in 𝓝 a, 0 < r := isOpen_Ioi.mem_nhds age
  filter_upwards [nearAge] with r hr
  let rr : ↥(Q.times ∩ Iio (0 : ℝ)) :=
    ⟨-r,full.ge (mem_Iic.mpr (neg_nonpos.mpr hr.le)),mem_Iio.mpr (neg_neg_of_pos hr)⟩
  rw [orbit rr]
  simpa only [rr,neg_neg] using P.actual_soliton_terminal_native_value full A j b rr law x

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
