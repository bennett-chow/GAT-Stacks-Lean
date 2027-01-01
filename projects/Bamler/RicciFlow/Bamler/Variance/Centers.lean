/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVarianceCenters
import RicciFlow.Bamler.Variance.KernelBound

/-!
# Hn-centers of the actual conjugate heat probability

Conditional on the same explicit evolving kernel: existence, diameter,
and positive-time open-ball mass. Includes the equal-time Dirac center.
Source: Bamler arXiv:2008.07093v3, Prop_exist_H-center and Prop_nu_ball_bound;
integrated prop:centers, iteration 136.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Bamler.Variance
/-- Bamler's dimensional squared-distance comparison constant (used for n>=1). -/
def Hn (n : ℕ) : ℝ := 4 + (n - 1 : ℕ) * Real.pi ^ 2 / 2

theorem Hn_pos (n : ℕ) : 0 < Hn n := by unfold Hn; positivity
end RicciFlow.Bamler.Variance

namespace RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Variance
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual Hn-center, with its physical time ordering and actual second moment.
The measure is always built from the same specified K. -/
def IsHnCenter (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (x : M) (t s : ℝ) (z : M) : Prop :=
  s ≤ t ∧ (∫ y, (riemannianEDistOf (g s) z y).toReal ^ 2
    ∂conjugateKernelMeasure g K t x s) ≤ Hn (Module.finrank ℝ E) * (t-s)

omit [PreconnectedSpace M] in
/-- The pole itself is a center at the Dirac endpoint. -/
theorem isHnCenter_self (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (x : M) (t : ℝ) : IsHnCenter g K x t t x := by
  simp only [IsHnCenter,conjugateKernelMeasure_self,integral_dirac,
    riemannianEDistOf_self,ENNReal.toReal_zero,zero_pow (by decide : 2 ≠ 0),
    sub_self,mul_zero,le_refl,and_self]

/-- Every Hn-center at equal time is the pole itself. -/
theorem isHnCenter_same_time_iff (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (x z : M) (t : ℝ) : IsHnCenter g K x t t z ↔ z = x := by
  constructor
  · intro hz
    have hh := hz.2
    simp only [conjugateKernelMeasure_self,integral_dirac,sub_self,mul_zero] at hh
    let : PseudoMetricSpace M := (g t).toPseudoMetricSpace
    let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
    change dist z x ^ 2 ≤ 0 at hh
    have hd : dist z x = 0 := by nlinarith [dist_nonneg (x := z) (y := x)]
    exact dist_eq_zero.mp hd
  · rintro rfl
    exact isHnCenter_self g K z t

/-- Actual centers inherit the generic second-moment diameter estimate. -/
theorem IsHnCenter.dist_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b)
    {x z w : M} (hz : IsHnCenter g K x t s z) (hw : IsHnCenter g K x t s w) :
    (riemannianEDistOf (g s) z w).toReal ≤ 2 * Real.sqrt (Hn (Module.finrank ℝ E) * (t-s)) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  exact dist_le_two_sqrt_of_secondMoment_le
    (conjugateKernelProbability g K hK has hz.1 htb x) z w hz.2 hw.2

variable [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
/-- Every pointed conjugate probability has an Hn-center, including equal time. -/
theorem IsEvolvingHeatKernel.exists_isHnCenter
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g r) x v v ≤ deriv (fun q => (g q).inner x v v) r)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    ∃ z, IsHnCenter g K x t s z := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨z,hz⟩ := exists_secondMoment_le_self_variance
    (conjugateKernelProbability g K hK has hst htb x)
  refine ⟨z,hst,hz.trans ?_⟩
  change (riemannianMetricVariance (g s) (conjugateKernelMeasure g K t x s)
    (conjugateKernelMeasure g K t x s)).toReal ≤ Hn (Module.finrank ℝ E) * (t-s)
  simpa only [Hn,riemannianEDistOf_self,ENNReal.toReal_zero,
    zero_pow (by decide : 2 ≠ 0),zero_add] using hK.metricVariance_bound hg hSR has hst htb x x
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Variance
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An Hn-center captures the stated mass in the actual open Riemannian ball.
The time gap is strictly positive, as is needed for an open ball. -/
theorem IsHnCenter.one_sub_inv_le_ball
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t A : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {x z : M} (hz : IsHnCenter g K x t s z) (hA : 0 < A) :
    1 - A⁻¹ ≤ (conjugateKernelMeasure g K t x s).real
      (riemannianBallOf (g s) z (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t-s))))) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have he (r : ℝ) : riemannianBallOf (g s) z r = Metric.ball z r := by
    ext y
    change edist z y < ENNReal.ofReal r ↔ dist y z < r
    rw [edist_lt_ofReal,dist_comm]
  rw [he]
  exact one_sub_inv_le_real_measure_ball_of_secondMoment_le
    (conjugateKernelProbability g K hK has hst.le htb x) z
    (mul_pos (Hn_pos _) (sub_pos.mpr hst)) hA hz.2
end RicciFlow.Analysis.Heat.Evolving
