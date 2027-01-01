/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-!
# Compact potential comparison at continuous endpoints

Only twice differentiable spatial slices and actual time derivatives in the
open interval are required. Both closed endpoints are recovered by continuity.
The theorem uses the standard `MetricConnectionFamily` bundle; no time regularity,
Ricci-flow PDE, smooth initial data or connectedness is needed. A Levi-Civita
family specializes its operator to the usual metric Laplacian.

The lower bound on the potential is needed only at interior times. Its constant
may have either sign. Empty and degenerate intervals introduce no extra premise.
The proof reuses the existing interior compact maximum principle, applies an
exponential rescaling, and translates the time interval.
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

/-- Finite spatial regularity and continuous endpoints suffice for compact potential comparison. -/
private theorem compact_potential_supersolution_nonneg_zero
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (T c : ℝ)
    (Q u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hQ : ∀ t ∈ Ioo 0 T, ∀ x, -c ≤ Q t x)
    (hineq : ∀ t ∈ Ioo 0 T, ∀ x,
      0 ≤ deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x)
    (hinit : ∀ x, 0 ≤ u 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ u t x := by
  let w : ℝ → M → ℝ := fun t x => Real.exp (-c * t) * u t x
  let X : ℝ → (x : M) → TangentSpace I x := fun _ _ => 0
  have hw_space (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ContMDiff I 𝓘(ℝ, ℝ) 2 (w t) :=
    contMDiff_const.mul (hu_space t ht)
  have hscale (t : ℝ) : DifferentiableAt ℝ (fun r => Real.exp (-c * r)) t :=
    (((hasDerivAt_id t).const_mul (-c)).exp).differentiableAt
  have hw_nonneg := strict_barrier_nonnegative_of_positive_time_interior G T X w
    (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul hu)
    (fun x => by simpa [w] using hinit x)
    (fun t ht x => ((hscale t).mul (hu_time t ht x)).differentiableWithinAt)
    (fun t ht x => (hw_space t ht).mdifferentiableAt (by norm_num))
    (fun t ht x =>
      ((gradientFun_contMDiffAt_one (G.metric t)
        (hw_space t ht).contMDiffAt).mdifferentiableAt one_ne_zero))
    (fun t ht x hwneg => by
      have huniq : UniqueDiffWithinAt ℝ (Icc 0 T) t :=
        uniqueDiffOn_Icc (ht.1.trans ht.2) t ⟨ht.1.le, ht.2.le⟩
      have hgrad : MDiffAt (T% fun y : M => gradientFun (G.metric t) (u t) y) x :=
        (gradientFun_contMDiffAt_one (G.metric t)
          (hu_space t ht).contMDiffAt).mdifferentiableAt one_ne_zero
      have hid := parabolic_exp_rescale_identity G T c X u t huniq
        (fun y => (hu_space t ht).mdifferentiableAt (by norm_num)) x hgrad
        (hu_time t ht x).differentiableWithinAt (hscale t).differentiableWithinAt
      change 0 ≤ parabolicOperatorWithDrift G T X
        (fun r y => Real.exp (-c * r) * u r y) t x
      rw [hid]
      apply mul_nonneg (Real.exp_pos _).le
      have hu_neg : u t x < 0 :=
        lt_of_mul_lt_mul_left (by simpa [w] using hwneg) (Real.exp_pos (-c * t)).le
      have hpot : 0 ≤ -(Q t x + c) * u t x :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith [hQ t ht x]) hu_neg.le
      have heq : parabolicOperatorWithDrift G T X u t x =
          deriv (fun r => u r x) t - laplacianAt G t (u t) x := by
        rw [parabolicOperatorWithDrift_eq, (hu_time t ht x).derivWithin huniq]
        change deriv (fun r => u r x) t -
          heatOperatorWithDrift G t (fun _ => 0) (u t) x = _
        rw [heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt]
      rw [heq]
      nlinarith [hineq t ht x])
  intro t ht x
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp (hw_nonneg t ht x)

/-- Compact potential comparison with finite spatial regularity and only continuous endpoints. -/
theorem compact_potential_supersolution_nonneg
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b c : ℝ)
    (Q u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hineq : ∀ t ∈ Ioo a b, ∀ x,
      0 ≤ deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x)
    (hinit : ∀ x, 0 ≤ u a x) :
    ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x := by
  let G' : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨fun t => G.metric (a + t), fun t => G.connection (a + t),
      fun t => G.metricCompatible (a + t)⟩
  have hshift (t : ℝ) (ht : t ∈ Ioo 0 (b - a)) : a + t ∈ Ioo a b := by
    constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn (fun p : ℝ × M => u (a + p.1) p.2)
      (Icc 0 (b - a) ×ˢ univ) := by
    apply hu.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
    intro p hp
    change (a + p.1, p.2) ∈ Icc a b ×ˢ univ
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  have htime (t : ℝ) (ht : t ∈ Ioo 0 (b - a)) (x : M) :
      HasDerivAt (fun r => u (a + r) x) (deriv (fun r => u r x) (a + t)) t := by
    convert (hu_time (a + t) (hshift t ht) x).hasDerivAt.comp t
      ((hasDerivAt_id t).const_add a) using 1 <;> simp [Function.comp_def]
  have h := compact_potential_supersolution_nonneg_zero G' (b - a) c
    (fun t x => Q (a + t) x) (fun t x => u (a + t) x) hcont
    (fun t ht => hu_space (a + t) (hshift t ht))
    (fun t ht x => (htime t ht x).differentiableAt)
    (fun t ht x => hQ (a + t) (hshift t ht) x)
    (fun t ht x => by
      rw [(htime t ht x).deriv]
      exact hineq (a + t) (hshift t ht) x)
    (fun x => by simpa using hinit x)
  intro t ht x
  have ht' : t - a ∈ Icc 0 (b - a) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa using h (t - a) ht' x

/-- The subsolution form of compact potential comparison, with both endpoints included. -/
theorem compact_potential_subsolution_nonpos
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b c : ℝ)
    (Q u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hineq : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x ≤ 0)
    (hinit : ∀ x, u a x ≤ 0) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ 0 := by
  have h := compact_potential_supersolution_nonneg G a b c Q (fun t x => -u t x)
    hu.neg (fun t ht => (hu_space t ht).neg)
    (fun t ht x => (hu_time t ht x).neg) hQ
    (fun t ht x => by
      have hgrad : MDiffAt (T% fun y : M => gradientFun (G.metric t) (u t) y) x :=
        (gradientFun_contMDiffAt_one (G.metric t) (hu_space t ht).contMDiffAt).mdifferentiableAt
          one_ne_zero
      have hlap := laplacianAt_smul G t (-1 : ℝ)
        (fun y => (hu_space t ht).mdifferentiableAt (by norm_num)) hgrad
      have hlap' : laplacianAt G t (fun y => -u t y) x = -laplacianAt G t (u t) x := by
        convert hlap using 1
        · congr 1
          funext y
          change -u t y = (-1 : ℝ) * u t y
          ring
        · ring
      have hd : HasDerivAt (fun r => -u r x) (-deriv (fun r => u r x) t) t := by
        convert (hu_time t ht x).hasDerivAt.neg using 1
      rw [hd.deriv, hlap']
      linarith [hineq t ht x])
    (fun x => neg_nonneg.mpr (hinit x))
  intro t ht x
  exact neg_nonneg.mp (h t ht x)

end DifferentialGeometry.Analysis.Parabolic
