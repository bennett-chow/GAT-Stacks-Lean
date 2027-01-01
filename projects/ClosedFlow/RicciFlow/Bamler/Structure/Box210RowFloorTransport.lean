/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashFloorConjugateComparison
import RicciFlow.Bamler.MetricFlow.NaturalConvergence
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair

/-! # Transport bounds between a conjugate heat flow, an approximating pole and a point

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.663–665 and `Lem_conv_P_star` (l.4476),
for the uniform Nash floor of Theorem 15.45 (a) in the setting of Subsection 2.3.

* `wassersteinOnePrimal_support_conjugate_kernel`: in the support pair of a conjugate heat flow
  `μ`, `d_{W_1}(μ_s, ν_{z; s})` is the same distance in the original flow.
* `wassersteinOnePrimal_conjugate_kernel_le_of_dirac`: if `d_{W_1}(μ_T, δ_p) ≤ e`, then
  `d_{W_1}(μ_s, ν_{p, T; s}) ≤ e` for every `s ≤ T` (monotonicity of the transport distance).
* `wassersteinOnePrimal_conjugate_kernel_ne_top_of_dirac`: with such a pole, in an
  `H`-concentrated flow, `d_{W_1}(μ_s, ν_{x; s})` is finite.
* `wassersteinOnePrimal_kernel_kernel_lt_of_dirac`: `d_{W_1}(ν_{p; s}, ν_{x; s}) < e + A` when
  `d_{W_1}(μ_s, ν_{x; s}) < A`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal NNReal
universe u
namespace RicciFlow.Bamler.Structure

variable {I : Set ℝ}

/-- **The support pair keeps the transport distance between `μ` and a kernel.** -/
theorem wassersteinOnePrimal_support_conjugate_kernel {F : MetricFlow.{u} I}
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (z : (ofConjugateHeatFlowSupport μ).flow.Slice t) :
    wassersteinOnePrimal ((ofConjugateHeatFlowSupport μ).conjugate.probability s)
        ((ofConjugateHeatFlowSupport μ).flow.kernelProbability s t hst z) =
      wassersteinOnePrimal (μ.probability s) (F.kernelProbability s t hst z.val) := by
  have hp : (((ofConjugateHeatFlowSupport μ).conjugate.probability s).map Subtype.val :
      ProbabilityMeasure (F.Slice s)) = μ.probability s :=
    Subtype.ext (ofConjugateHeatFlowSupport_map_probability μ s)
  have hk : (((ofConjugateHeatFlowSupport μ).flow.kernelProbability s t hst z).map
      Subtype.val : ProbabilityMeasure (F.Slice s)) = F.kernelProbability s t hst z.val :=
    Subtype.ext (ofConjugateHeatFlowSupport_map_kernel μ s t hst z)
  have h := wassersteinOnePrimal_map_eq_of_complete_source
    ((ofConjugateHeatFlowSupport μ).conjugate.probability s)
    ((ofConjugateHeatFlowSupport μ).flow.kernelProbability s t hst z)
    (isometry_subtype_coe :
      Isometry (Subtype.val : (ofConjugateHeatFlowSupport μ).flow.Slice s → F.Slice s))
  rw [hp, hk] at h
  exact h.symm

/-- **A pole close to `μ` stays close at earlier times.** -/
theorem wassersteinOnePrimal_conjugate_kernel_le_of_dirac (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (s T : I) (hsT : s ≤ T) (p : F.Slice T) {e : ℝ≥0∞}
    (he : wassersteinOnePrimal (μ.probability T) (Measure.dirac p).toProbabilityMeasure ≤ e) :
    wassersteinOnePrimal (μ.probability s) (F.kernelProbability s T hsT p) ≤ e := by
  have h := conjugate_kernel_wassersteinOnePrimal_mono F μ s T T hsT le_rfl p
  rw [kernelProbability_self] at h
  exact h.trans he

/-- **The transport distance from `μ` to a kernel is finite**, given a pole at finite distance
from `μ` in an `H`-concentrated flow. -/
theorem wassersteinOnePrimal_conjugate_kernel_ne_top_of_dirac (F : MetricFlow.{u} I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (μ : F.ConjugateHeatFlow) (s t T : I) (hst : s ≤ t)
    (hsT : s ≤ T) (x : F.Slice t) (p : F.Slice T) {e : ℝ≥0∞} (he_top : e ≠ ∞)
    (he : wassersteinOnePrimal (μ.probability T) (Measure.dirac p).toProbabilityMeasure ≤ e) :
    wassersteinOnePrimal (μ.probability s) (F.kernelProbability s t hst x) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (wassersteinOnePrimal_triangle (μ.probability s)
    (F.kernelProbability s T hsT p) (F.kernelProbability s t hst x))
  exact ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top he_top
      (wassersteinOnePrimal_conjugate_kernel_le_of_dirac F μ s T hsT p he),
      kernelProbability_wassersteinOnePrimal_ne_top F hF s T t hsT hst p x⟩

/-- **The pole and the point are at transport distance `< e + A`** at a time `s` where `μ` and
the point are at distance `< A`. -/
theorem wassersteinOnePrimal_kernel_kernel_lt_of_dirac (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (s t T : I) (hst : s ≤ t) (hsT : s ≤ T) (x : F.Slice t)
    (p : F.Slice T) {e A : ℝ≥0∞} (he_top : e ≠ ∞)
    (he : wassersteinOnePrimal (μ.probability T) (Measure.dirac p).toProbabilityMeasure ≤ e)
    (hA : wassersteinOnePrimal (μ.probability s) (F.kernelProbability s t hst x) < A) :
    wassersteinOnePrimal (F.kernelProbability s T hsT p) (F.kernelProbability s t hst x) <
      e + A := by
  have h1 := wassersteinOnePrimal_conjugate_kernel_le_of_dirac F μ s T hsT p he
  rw [wassersteinOnePrimal_comm] at h1
  calc _ ≤ _ := wassersteinOnePrimal_triangle (F.kernelProbability s T hsT p) (μ.probability s)
          (F.kernelProbability s t hst x)
    _ < e + A := ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top he_top h1) h1 hA

end RicciFlow.Bamler.Structure
