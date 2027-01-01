/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Uniform limits under a finite measure

A uniform limit of integrable functions remains integrable under a finite
measure, and their integrals converge. The functions need not be bounded and no
common dominating function is supplied: one is constructed from a single member
of the family and uniform convergence. The convergence filter can be any
nontrivial filter; a sequence is selected only to prove measurability of the
limit, and integral convergence follows directly from the uniform error bound.
-/

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory
variable {X E A : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {l : Filter A} [l.NeBot]
    {f : A → X → E} {g : X → E}

/-- A uniform limit of integrable functions for a finite measure is integrable.
No boundedness of the individual functions or supplied dominating function is
required. -/
theorem integrable_of_tendstoUniformly (hf : ∀ a, Integrable (f a) μ)
    (h : TendstoUniformly f g l) : Integrable g μ := by
  obtain ⟨a₀, ha₀⟩ := (Metric.tendstoUniformly_iff.mp h 1 zero_lt_one).exists
  have hbound (x : X) : ‖g x‖ ≤ ‖f a₀ x‖ + 1 :=
    norm_le_norm_add_const_of_dist_le (ha₀ x).le
  have hseq (n : ℕ) : ∃ a : A, ∀ x, dist (g x) (f a x) < 1 / ((n : ℝ) + 1) :=
    (Metric.tendstoUniformly_iff.mp h _ (by positivity)).exists
  choose a ha using hseq
  have hm : AEStronglyMeasurable g μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hf (a n)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    simpa only [dist_comm] using (ha n x).le
  exact ((hf a₀).norm.add (integrable_const 1)).mono' hm (Eventually.of_forall hbound)

variable [NormedSpace ℝ E]

/-- Uniform convergence of integrable functions for a finite measure implies
convergence of the actual Bochner integrals, without a common boundedness
hypothesis on the functions. -/
theorem tendsto_integral_of_tendstoUniformly (hf : ∀ a, Integrable (f a) μ)
    (h : TendstoUniformly f g l) :
    Tendsto (fun a => ∫ x, f a x ∂μ) l (𝓝 (∫ x, g x ∂μ)) := by
  have hg := integrable_of_tendstoUniformly hf h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm : 0 ≤ μ.real Set.univ := measureReal_nonneg
  have hd : 0 < μ.real Set.univ + 1 := by positivity
  have he : 0 < ε / (μ.real Set.univ + 1) := div_pos hε hd
  filter_upwards [Metric.tendstoUniformly_iff.mp h _ he] with a ha
  rw [dist_eq_norm, ← integral_sub (hf a) hg]
  calc
    ‖∫ x, f a x - g x ∂μ‖ ≤ ε / (μ.real Set.univ + 1) * μ.real Set.univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall (fun x => by
        simpa only [← dist_eq_norm, dist_comm] using (ha x).le))
    _ < ε / (μ.real Set.univ + 1) * (μ.real Set.univ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one _) he
    _ = ε := div_mul_cancel₀ _ (ne_of_gt hd)

end MeasureTheory
