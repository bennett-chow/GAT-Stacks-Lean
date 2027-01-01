/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.Calculus
import RicciFlow.Analysis.Heat.Evolving.PoincareDeficits
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
/-!
# Exact Fisher deficits

EntropyRevision prop:fisher-deficits. Actual frozen-score information and
gradient give both signed algebraic decompositions and the weighted Bochner
identity. Only the sign corollary assumes super-Ricci. The same canonical
K,hK is explicit throughout; existence remains a separate workstream.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual directional score second moment under the same conjugate measure. -/
def kernelScoreSecondMoment (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  ∫ y, (kernelScore K t s x v y)^2 ∂conjugateKernelMeasure g K t x s

/-- Gradient after evolving the score frozen at the chosen pole and direction. -/
def kernelFrozenScoreGradient (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v : TangentSpace I x) : TangentSpace I x :=
  gradientFun (g t) (kernelEvolution g K s (kernelScore K t s x v) t) x

/-- Actual reverse Poincare deficit of the frozen canonical score. -/
def kernelScoreReverseDeficit (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  kernelScoreSecondMoment g K s t x v - 2*(t-s)*(g t).inner x
    (kernelFrozenScoreGradient g K s t x v) (kernelFrozenScoreGradient g K s t x v)

/-- Cauchy-Schwarz deficit of the actual frozen-score gradient pairing. -/
def kernelScoreCauchyDeficit (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  (g t).inner x v v * (g t).inner x (kernelFrozenScoreGradient g K s t x v)
    (kernelFrozenScoreGradient g K s t x v) - (kernelScoreSecondMoment g K s t x v)^2

/-- The genuine gradient pairing is the genuine score second moment. -/
theorem kernelFrozenScoreGradient_pairing
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v : TangentSpace I x) :
    (g t).inner x v (kernelFrozenScoreGradient g K s t x v) = kernelScoreSecondMoment g K s t x v :=
  (kernelEvolution_frozen_score hK has hst htb x v).2.2.1

/-- The normalized Fisher form is exactly twice the time gap times information. -/
theorem kernelFisherForm_eq_secondMoment
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v : TangentSpace I x) :
    kernelFisherForm hK has hst htb x v v = 2*(t-s)*kernelScoreSecondMoment g K s t x v :=
  (kernelEvolution_frozen_score hK has hst htb x v).2.2.2

/-- Exact square splitting of the actual Fisher deficit, without a curvature sign. -/
theorem kernelFisher_deficit_square
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v : TangentSpace I x) :
    (g t).inner x v v - kernelFisherForm hK has hst htb x v v =
      (g t).inner x (v-(2*(t-s)) • kernelFrozenScoreGradient g K s t x v)
        (v-(2*(t-s)) • kernelFrozenScoreGradient g K s t x v) +
      2*(t-s)*kernelScoreReverseDeficit g K s t x v := by
  rw [kernelFisherForm_eq_secondMoment]
  unfold kernelScoreReverseDeficit
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
  rw [(g t).symm x (kernelFrozenScoreGradient g K s t x v) v,
    kernelFrozenScoreGradient_pairing hK has hst htb]
  ring

/-- Exact Cauchy splitting of the actual Fisher deficit, also without a sign assumption. -/
theorem kernelFisher_deficit_cauchy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v : TangentSpace I x) :
    kernelScoreSecondMoment g K s t x v *
      ((g t).inner x v v - kernelFisherForm hK has hst htb x v v) =
      (g t).inner x v v * kernelScoreReverseDeficit g K s t x v +
        2*(t-s)*kernelScoreCauchyDeficit g K s t x v := by
  rw [kernelFisherForm_eq_secondMoment]
  unfold kernelScoreReverseDeficit kernelScoreCauchyDeficit
  ring

/-- The metric Cauchy deficit is nonnegative for every smooth background. -/
theorem kernelScoreCauchyDeficit_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v : TangentSpace I x) : 0 ≤ kernelScoreCauchyDeficit g K s t x v := by
  have h := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq (g t) x v
    (kernelFrozenScoreGradient g K s t x v)
  rw [kernelFrozenScoreGradient_pairing hK has hst htb] at h
  exact sub_nonneg.mpr h

/-- The actual score reverse deficit is the exact signed weighted Bochner integral. -/
theorem kernelScoreReverseDeficit_eq_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) (v : TangentSpace I x) :
    kernelScoreReverseDeficit g K s t x v =
      2*∫ r in s..t, (r-s)*kernelHeatDissipation g K s t (kernelScore K t s x v) x r := by
  have hd := conjugateKernel_reverse_poincare_deficit hK hg has hst htb
    (kernelScore K t s x v) (kernelScore_contMDiff hK has hst htb x v) x
  rw [(kernelEvolution_frozen_score hK has hst htb x v).2.1] at hd
  exact hd

/-- Only the super-Ricci specialization is used to make the reverse deficit nonnegative. -/
theorem kernelScoreReverseDeficit_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) : 0 ≤ kernelScoreReverseDeficit g K s t x v := by
  have h := kernelEvolution_reverse_poincare hK hg has hst htb (kernelScore K t s x v)
    (kernelScore_contMDiff hK has hst htb x v).continuous hSR x
  rw [(kernelEvolution_frozen_score hK has hst htb x v).2.1] at h
  exact sub_nonneg.mpr h
/-- The actual signed weighted dissipation of the smooth frozen score is
absolutely integrable on the physical closed time interval. -/
theorem kernelScoreReverseDeficit_weighted_integrable
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) (v : TangentSpace I x) :
    IntervalIntegrable (fun r => (r-s)*kernelHeatDissipation g K s t
      (kernelScore K t s x v) x r) volume s t := by
  have hw : ContinuousOn (fun r : ℝ => r-s) (Icc s t) := by fun_prop
  exact (hw.mul (kernelHeatDissipation_continuousOn hK hg has hst htb
    (kernelScore K t s x v) (kernelScore_contMDiff hK has hst htb x v) x)).intervalIntegrable_of_Icc
      hst.le
omit [I.Boundaryless] in
/-- Directional information is nonnegative, with no division by its value. -/
theorem kernelScoreSecondMoment_nonneg (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v : TangentSpace I x) : 0 ≤ kernelScoreSecondMoment g K s t x v :=
  integral_nonneg (fun y => sq_nonneg (kernelScore K t s x v y))

omit [I.Boundaryless] in
/-- Actual directional information is quadratic in the frozen tangent vector. -/
theorem kernelScoreSecondMoment_smul (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (c : ℝ) (v : TangentSpace I x) :
    kernelScoreSecondMoment g K s t x (c • v) = c^2 * kernelScoreSecondMoment g K s t x v := by
  unfold kernelScoreSecondMoment
  simp_rw [kernelScore_smul,mul_pow]
  exact integral_const_mul _ _
end RicciFlow.Bamler.Score
