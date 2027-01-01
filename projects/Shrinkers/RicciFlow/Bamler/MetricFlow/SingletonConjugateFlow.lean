/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlow
/-! # Conjugate probabilities determined by a singleton terminal slice -/
open MeasureTheory ProbabilityTheory Set
universe u
namespace Bamler.MetricFlow.ConjugateHeatFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}
/-- On a singleton slice the distinguished probability is its point mass. -/
theorem probability_eq_dirac_of_subsingleton (μ : F.ConjugateHeatFlow)
    (t : I) [Subsingleton (F.Slice t)] (x : F.Slice t) :
    (μ.probability t : Measure (F.Slice t)) = Measure.dirac x := by
  ext A hA
  by_cases hx : x ∈ A
  · have heq : A = univ := eq_univ_of_forall (fun y => by
      simpa only [Subsingleton.elim y x] using hx)
    simp [heq]
  · have heq : A = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy => by
      apply hx
      simpa only [Subsingleton.elim y x] using hy)
    simp [heq]
/-- Every earlier distinguished probability is the kernel from a singleton terminal slice
(journal Remark5.3). The ordered pair need not be a maximal time of the entire domain. -/
theorem probability_eq_kernel_of_subsingleton (μ : F.ConjugateHeatFlow)
    (t : I) [Subsingleton (F.Slice t)] (x : F.Slice t) (s : I) (hst : s ≤ t) :
    (μ.probability s : Measure (F.Slice s)) = F.kernel s t hst x := by
  rw [μ.reproduction s t hst, μ.probability_eq_dirac_of_subsingleton t x]
  exact Measure.dirac_bind (Kernel.measurable _) x
end Bamler.MetricFlow.ConjugateHeatFlow
