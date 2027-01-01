/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ExponentialLimit
import RicciFlow.Analysis.Elliptic.ImplicitSolution
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Closing the implicit equation under uniform approximation

Weak continuity concerns the geometric measures. The right hand sides
converge by a separate estimate on their logarithms.
-/

open Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The admissible class is uniformly closed and the measures converge
weakly for uniformly convergent sequences of admissible potentials. -/
def IsWeaklyContinuousMass (P : Set (X → ℝ)) (m : (X → ℝ) → Measure X) : Prop :=
  ∀ (b : ℕ → X → ℝ) (u : X → ℝ), (∀ n, b n ∈ P) → TendstoUniformly b u atTop →
    u ∈ P ∧ ∀ f : X →ᵇ ℝ≥0, Tendsto (fun n => ∫⁻ x, f x ∂m (b n)) atTop
      (𝓝 (∫⁻ x, f x ∂m u))

variable {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {μ : Measure X} [μ.IsOpenPosMeasure] {h : ℝ} {v : X → ℝ} {d : ℕ → ℝ}
  {a b : ℕ → X → ℝ}

/-- The error against an input with no a priori solution controls the
distance to the limit of the outputs. The proof constructs this limit. -/
theorem SolvesExponentialStep.uniform_limit [OpensMeasurableSpace X]
    (hm : IsLocalFixedMass P m) (hh : 0 < h) (hd : Tendsto d atTop (𝓝 0))
    (ha : ∀ n, Measurable (a n)) (err : ∀ n, ∀ᵐ x ∂μ, |a n x - v x| ≤ d n)
    (nodes : ∀ n, SolvesExponentialStep P m μ h (a n) (b n)) :
    ∃ u, TendstoUniformly b u atTop ∧ ∀ n x, |b n x - u x| ≤ d n := by
  have bound (n k : ℕ) (x : X) : |b n x - b k x| ≤ d n + d k := by
    refine (nodes n).abs_sub_le (nodes k) hm hh (ha n) (ha k) ?_ x
    filter_upwards [err n, err k] with y hy hz
    exact (_root_.abs_sub_le _ (v y) _).trans (add_le_add hy (by rwa [abs_sub_comm]))
  have cauchy (x : X) : CauchySeq (fun n => b n x) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N, hn⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds (half_pos he)))
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    exact (bound i j x).trans_lt ((add_lt_add (hn i hi) (hn j hj)).trans_eq
      (add_halves ε))
  choose u hu using fun x => cauchySeq_tendsto_of_complete (cauchy x)
  have close (n : ℕ) (x : X) : |b n x - u x| ≤ d n := by
    have hi := (tendsto_const_nhds (x := b n x) |>.sub (hu x)).abs
    have hj : Tendsto (fun k => d n + d k) atTop (𝓝 (d n)) := by
      simpa using hd.const_add (d n)
    exact le_of_tendsto_of_tendsto hi hj (Eventually.of_forall fun k => bound n k x)
  refine ⟨u, Metric.tendstoUniformly_iff.mpr ?_, close⟩
  intro ε he
  filter_upwards [hd.eventually (gt_mem_nhds he)] with n hn
  intro x
  rw [dist_comm, Real.dist_eq]
  exact (close n x).trans_lt hn

/-- Recover the equation on the limit by identifying its two measures
against bounded continuous nonnegative functions. -/
theorem IsWeaklyContinuousMass.solve [BorelSpace X] [HasOuterApproxClosed X]
    (weak : IsWeaklyContinuousMass P m) (hm : IsLocalFixedMass P m) (hh : 0 < h)
    (hd : Tendsto d atTop (𝓝 0)) (ha : ∀ n, Measurable (a n))
    (err : ∀ n, ∀ᵐ x ∂μ, |a n x - v x| ≤ d n)
    (nodes : ∀ n, SolvesExponentialStep P m μ h (a n) (b n)) :
    ∃ u, SolvesExponentialStep P m μ h v u ∧ ∀ n x, |b n x - u x| ≤ d n := by
  obtain ⟨u, hu, close⟩ := SolvesExponentialStep.uniform_limit hm hh hd ha err nodes
  obtain ⟨mem, conv⟩ := weak b u (fun n => (nodes n).1) hu
  refine ⟨u, ⟨mem, ?_⟩, close⟩
  let _ : IsFiniteMeasure (m u) := ⟨lt_top_iff_ne_top.mpr (hm.finite _ mem)⟩
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  refine tendsto_nhds_unique (conv f) ?_
  have rhs := exponentialStep_tendsto_integral hh hd err close (fun x => ↑(f x))
  refine rhs.congr' ?_
  filter_upwards with n
  rw [(nodes n).2]

/-- It suffices to solve equations for arbitrarily small uniform changes
of the input. The limiting solution is unique whenever the input is measurable. -/
theorem IsWeaklyContinuousMass.solve_of_approximation [BorelSpace X] [HasOuterApproxClosed X]
    (weak : IsWeaklyContinuousMass P m) (hm : IsLocalFixedMass P m) (hh : 0 < h)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ a b : X → ℝ, Measurable a ∧
      (∀ᵐ x ∂μ, |a x - v x| ≤ ε) ∧ SolvesExponentialStep P m μ h a b) :
    ∃ u, SolvesExponentialStep P m μ h v u := by
  choose a b data using fun n : ℕ => approx (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨u, sol, -⟩ := weak.solve hm hh tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => (data n).1) (fun n => (data n).2.1) (fun n => (data n).2.2)
  exact ⟨u, sol⟩

end MeasureTheory
