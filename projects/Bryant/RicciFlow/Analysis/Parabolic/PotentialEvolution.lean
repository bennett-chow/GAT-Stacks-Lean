/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.CompactComparison
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniqueness and exponential bounds for supplied compact potential solutions

The equation is ∂t u - Δ u + Q u = 0. Solutions need only continuous closed
endpoints, two spatial derivatives and interior time derivatives. The standard
metric-connection Laplacian specializes to the Levi-Civita Laplacian.
No solution or heat kernel existence is asserted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]

/-- Two-function comparison for the actual potential operator. -/
theorem compact_potential_le
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b c : ℝ)
    (Q u v : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hv_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (v t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hv_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => v r x) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hineq : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x ≤
        deriv (fun r => v r x) t - laplacianAt G t (v t) x + Q t x * v t x)
    (hinit : ∀ x, u a x ≤ v a x) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ v t x := by
  have hwP (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      deriv (fun r => u r x - v r x) t -
        laplacianAt G t (fun y => u t y - v t y) x + Q t x * (u t x - v t x) ≤ 0 := by
    have hd : HasDerivAt (fun r => u r x - v r x)
        (deriv (fun r => u r x) t - deriv (fun r => v r x) t) t := by
      convert (hu_time t ht x).hasDerivAt.sub (hv_time t ht x).hasDerivAt using 1
    have hlap := laplacianAt_sub G t (x := x)
      (fun y => (hu_space t ht).mdifferentiableAt (by norm_num))
      (fun y => (hv_space t ht).mdifferentiableAt (by norm_num))
      ((gradientFun_contMDiffAt_one (G.metric t)
        (hu_space t ht).contMDiffAt).mdifferentiableAt one_ne_zero)
      ((gradientFun_contMDiffAt_one (G.metric t)
        (hv_space t ht).contMDiffAt).mdifferentiableAt one_ne_zero)
    rw [hd.deriv, hlap]
    linarith [hineq t ht x]
  have h := compact_potential_subsolution_nonpos G a b c Q
    (fun t x => u t x - v t x) (hu.sub hv)
    (fun t ht => (hu_space t ht).sub (hv_space t ht))
    (fun t ht x => (hu_time t ht x).sub (hv_time t ht x)) hQ hwP
    (fun x => sub_nonpos.mpr (hinit x))
  exact fun t ht x => sub_nonpos.mp (h t ht x)

/-- Actual classical solutions with the same continuous initial values agree on the closed slab. -/
theorem compact_potential_solution_unique
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b c : ℝ)
    (Q u v : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hv_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (v t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hv_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => v r x) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hPu : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x = 0)
    (hPv : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => v r x) t - laplacianAt G t (v t) x + Q t x * v t x = 0)
    (hinit : ∀ x, u a x = v a x) :
    ∀ t ∈ Icc a b, ∀ x, u t x = v t x := by
  have huv := compact_potential_le G a b c Q u v hu hv hu_space hv_space hu_time hv_time
    hQ (fun t ht x => by rw [hPu t ht x, hPv t ht x]) (fun x => (hinit x).le)
  have hvu := compact_potential_le G a b c Q v u hv hu hv_space hu_space hv_time hu_time
    hQ (fun t ht x => by rw [hPv t ht x, hPu t ht x]) (fun x => (hinit x).ge)
  exact fun t ht x => le_antisymm (huv t ht x) (hvu t ht x)

/-- Nonnegative initial values remain nonnegative for the actual potential equation. -/
theorem compact_potential_solution_nonneg
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b c : ℝ)
    (Q u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hPu : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x = 0)
    (hinit : ∀ x, 0 ≤ u a x) :
    ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x :=
  compact_potential_supersolution_nonneg G a b c Q u hu hu_space hu_time hQ
    (fun t ht x => (hPu t ht x).ge) hinit

private theorem potential_exp_hasDerivAt (a c m t : ℝ) :
    HasDerivAt (fun r : ℝ => m * Real.exp (c * (r - a)))
      (c * (m * Real.exp (c * (t - a)))) t := by
  convert ((((hasDerivAt_id t).sub_const a).const_mul c).exp).const_mul m using 1
  · rfl
  · simp only [id_eq, mul_one]
    ring

omit [I.Boundaryless] [CompactSpace M] in
private theorem potential_exp_operator
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (a c m t : ℝ) (Q : ℝ → M → ℝ) (x : M) :
    deriv (fun r : ℝ => m * Real.exp (c * (r - a))) t -
      laplacianAt G t (fun _ => m * Real.exp (c * (t - a))) x +
        Q t x * (m * Real.exp (c * (t - a))) =
      (c + Q t x) * (m * Real.exp (c * (t - a))) := by
  rw [(potential_exp_hasDerivAt a c m t).deriv]
  unfold laplacianAt
  rw [laplacian_const]
  ring

/-- A spatially constant exponential is an upper barrier from a potential lower bound. -/
theorem compact_potential_solution_le_exp
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b c B : ℝ)
    (Q u : ℝ → M → ℝ) (hB : 0 ≤ B)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hPu : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x = 0)
    (hinit : ∀ x, u a x ≤ B) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ B * Real.exp (c * (t - a)) := by
  apply compact_potential_le G a b c Q u (fun t _ => B * Real.exp (c * (t - a)))
    hu (by fun_prop) hu_space (fun _ _ => contMDiff_const) hu_time
    (fun t _ _ => (potential_exp_hasDerivAt a c B t).differentiableAt) hQ
  · intro t ht x
    rw [hPu t ht x, potential_exp_operator]
    exact mul_nonneg (by linarith [hQ t ht x]) (mul_nonneg hB (Real.exp_pos _).le)
  · simpa using hinit

/-- A potential upper bound gives the positive exponential lower barrier. -/
theorem compact_potential_solution_exp_le
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b c C m : ℝ)
    (Q u : ℝ → M → ℝ) (hm : 0 ≤ m)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hQC : ∀ t ∈ Ioo a b, ∀ x, Q t x ≤ C)
    (hPu : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x = 0)
    (hinit : ∀ x, m ≤ u a x) :
    ∀ t ∈ Icc a b, ∀ x, m * Real.exp (-C * (t - a)) ≤ u t x := by
  apply compact_potential_le G a b c Q (fun t _ => m * Real.exp (-C * (t - a))) u
    (by fun_prop) hu (fun _ _ => contMDiff_const) hu_space
    (fun t _ _ => (potential_exp_hasDerivAt a (-C) m t).differentiableAt) hu_time hQ
  · intro t ht x
    rw [hPu t ht x, potential_exp_operator]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hQC t ht x])
      (mul_nonneg hm (Real.exp_pos _).le)
  · simpa using hinit

/-- The absolute-value bound uses both signs of the exponential barrier. -/
theorem compact_potential_solution_abs_le
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b c B : ℝ)
    (Q u : ℝ → M → ℝ) (hB : 0 ≤ B)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hPu : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x = 0)
    (hinit : ∀ x, |u a x| ≤ B) :
    ∀ t ∈ Icc a b, ∀ x, |u t x| ≤ B * Real.exp (c * (t - a)) := by
  have upper := compact_potential_solution_le_exp G a b c B Q u hB hu hu_space hu_time
    hQ hPu (fun x => (abs_le.mp (hinit x)).2)
  have lower : ∀ t ∈ Icc a b, ∀ x, -B * Real.exp (c * (t - a)) ≤ u t x := by
    apply compact_potential_le G a b c Q (fun t _ => -B * Real.exp (c * (t - a))) u
      (by fun_prop) hu (fun _ _ => contMDiff_const) hu_space
      (fun t _ _ => (potential_exp_hasDerivAt a c (-B) t).differentiableAt) hu_time hQ
    · intro t ht x
      rw [hPu t ht x, potential_exp_operator]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hQ t ht x])
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (Real.exp_pos _).le)
    · simpa using (fun x => (abs_le.mp (hinit x)).1)
  intro t ht x
  exact abs_le.mpr ⟨by simpa only [neg_mul] using lower t ht x, upper t ht x⟩

/-- The actual continuous spatial slice obeys the initial-data supremum norm bound. -/
theorem compact_potential_solution_norm_le
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b c : ℝ)
    (Q u : ℝ → M → ℝ) (φ : C(M, ℝ))
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hPu : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x = 0)
    (hinit : ∀ x, u a x = φ x) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖(⟨u t, hu.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht, mem_univ _⟩)⟩ : C(M, ℝ))‖ ≤ Real.exp (c * (t - a)) * ‖φ‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg φ))).mpr
  intro x
  have h := compact_potential_solution_abs_le G a b c ‖φ‖ Q u (norm_nonneg _) hu
    hu_space hu_time hQ hPu (fun y => by
      rw [hinit y, ← Real.norm_eq_abs]
      exact φ.norm_coe_le_norm y) t ht x
  simpa only [ContinuousMap.coe_mk, Real.norm_eq_abs, mul_comm] using h

end DifferentialGeometry.Analysis.Parabolic
