/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.FisherDeficits
/-!
# Strict Fisher upper bound

EntropyRevision prop:fisher-strict-upper. Every nonzero direction has strict
Fisher loss on a closed connected super-Ricci background. The zero-information
branch is retained, and no backward uniqueness or positive definiteness is used.
The same explicit K,hK is used for all quantities; existence is separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A constant canonical centered score has zero directional information. -/
theorem kernelScoreSecondMoment_eq_zero_of_constant
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) (v : TangentSpace I x) (hc : ∃ c : ℝ, ∀ y, kernelScore K t s x v y = c) :
    kernelScoreSecondMoment g K s t x v = 0 := by
  obtain ⟨c,hc⟩ := hc
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hq : kernelScore K t s x v = fun _ => c := funext hc
  have hm := kernelScore_centered hK has hst htb x v
  rw [hq] at hm
  have hc0 : c = 0 := by simpa using hm
  unfold kernelScoreSecondMoment
  rw [hq,hc0]
  simp

/-- Positive information makes the actual reverse deficit strictly positive on
connected super-Ricci backgrounds, without backward uniqueness. -/
theorem kernelScoreReverseDeficit_pos [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) (hI : 0 < kernelScoreSecondMoment g K s t x v) :
    0 < kernelScoreReverseDeficit g K s t x v := by
  have hn := kernelScoreReverseDeficit_nonneg hK hg has hst htb hSR x v
  have hne : kernelScoreReverseDeficit g K s t x v ≠ 0 := by
    intro he
    have hr := conjugateKernel_reverse_poincare_eq_iff hK hg has hst htb
      (kernelScore K t s x v) (kernelScore_contMDiff hK has hst htb x v) x hSR
    rw [(kernelEvolution_frozen_score hK has hst htb x v).2.1] at hr
    have hconst := hr.mp (sub_eq_zero.mp he).symm
    have hz := kernelScoreSecondMoment_eq_zero_of_constant hK has hst htb x v hconst
    linarith
  exact lt_of_le_of_ne hn (Ne.symm hne)

/-- The canonical Fisher form is strictly below the later metric in every
nonzero direction. The zero-information case needs no positivity theorem. -/
theorem kernelFisherForm_lt_metric [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    kernelFisherForm hK has hst htb x v v < (g t).inner x v v := by
  by_cases hI : kernelScoreSecondMoment g K s t x v = 0
  · rw [kernelFisherForm_eq_secondMoment,hI,mul_zero]
    exact (g t).pos x v hv
  · have hp := kernelScoreReverseDeficit_pos hK hg has hst htb hSR x v
      (lt_of_le_of_ne (kernelScoreSecondMoment_nonneg g K s t x v) (Ne.symm hI))
    have hd := kernelFisher_deficit_square hK has hst htb x v
    have hn := metric_inner_self_nonneg (g t) x
      (v-(2*(t-s)) • kernelFrozenScoreGradient g K s t x v)
    have ht : 0 < 2*(t-s) := by positivity
    linarith [mul_pos ht hp]
end RicciFlow.Bamler.Score
