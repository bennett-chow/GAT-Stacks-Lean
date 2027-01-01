/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionInitialEstimate
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Exact exponential bounds for actual scalar-potential solutions

Finite-regularity compact comparison gives the sharp scalar exponential
barriers through both closed time faces. The initial data may be signed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic
open scoped Topology ContDiff Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- A lower potential bound gives the exact exponential upper barrier for
arbitrary signed initial data bounded above by a nonnegative constant. -/
theorem IsPotentialHeatSolution.le_exp_upper_barrier
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u)
    (c B : ℝ) (hB : 0 ≤ B) (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hinit : ∀ x, φ x ≤ B) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ B * Real.exp (c * (t - a)) := by
  let W : ℝ → ℝ := fun t => B * Real.exp (c * (t - a))
  have hW : Continuous W := continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hW' (t : ℝ) : HasDerivAt W (c * W t) t := by
    have hd := ((((hasDerivAt_id t).sub_const a).const_mul c).exp).const_mul B
    convert hd using 1
    · rfl
    · dsimp only [W, id_eq]
      ring
  have hWpos (t : ℝ) : 0 ≤ W t := mul_nonneg hB (Real.exp_pos _).le
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun t => LeviCivita (g t), fun t => LeviCivita_isMetricCompatible (g t)⟩
  let v : ℝ → M → ℝ := fun t x => W t - u t x
  have hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) :=
    (hW.comp continuous_fst).continuousOn.sub hu.continuous
  have hvspace (t : ℝ) (ht : t ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) 2 (v t) :=
    contMDiff_const.sub (hu.spatialC2 t ht)
  have hvtime (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      HasDerivAt (fun r => v r x)
        (c * W t - laplacianSubPotential (g t) (Q t) (u t) x) t :=
    (hW' t).sub (hu.equation t ht x)
  have hineq (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      0 ≤ deriv (fun r => v r x) t - laplacianAt G t (v t) x + Q t x * v t x := by
    have he := congrFun (laplacianSubPotential_sub (g t) (Q t)
      (contMDiff_const (c := W t)) (hu.spatialC2 t ht)) x
    rw [laplacianSubPotential_const] at he
    change laplacianSubPotential (g t) (Q t) (v t) x = _ at he
    simp only [Pi.sub_apply] at he
    have hn : 0 ≤ (c + Q t x) * W t := mul_nonneg (by linarith [hQ t ht x]) (hWpos t)
    rw [(hvtime t ht x).deriv]
    dsimp only [laplacianAt, G, laplacianSubPotential] at he ⊢
    nlinarith
  have hn := compact_potential_supersolution_nonneg G a b c Q v hv hvspace
    (fun t ht x => (hvtime t ht x).differentiableAt) hQ hineq (fun x => by
      dsimp only [v, W]
      rw [sub_self, mul_zero, Real.exp_zero, mul_one, hu.initial]
      exact sub_nonneg.mpr (hinit x))
  intro t ht x
  exact sub_nonneg.mp (hn t ht x)

/-- The exact exponential absolute bound retains arbitrary signed initial
values and both closed time faces. The potential lower bound is the only
coefficient hypothesis beyond the original classical equation. -/
theorem IsPotentialHeatSolution.abs_le_exp
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u)
    (c B : ℝ) (hB : 0 ≤ B) (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (hinit : ∀ x, |φ x| ≤ B) :
    ∀ t ∈ Icc a b, ∀ x, |u t x| ≤ B * Real.exp (c * (t - a)) := by
  have hh := hu.le_exp_upper_barrier c B hB hQ
    (fun x => (le_abs_self _).trans (hinit x))
  have hl := hu.neg.le_exp_upper_barrier c B hB hQ
    (fun x => (neg_le_abs _).trans (hinit x))
  intro t ht x
  exact abs_le.mpr ⟨by have h := hl t ht x; change -u t x ≤ _ at h; linarith, hh t ht x⟩

/-- An upper potential bound gives the exact nonnegative exponential lower
barrier. Compact continuity supplies the separate comparison lower bound. -/
theorem IsPotentialHeatSolution.exp_lower_barrier_le
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (C m : ℝ) (hm : 0 ≤ m) (hupper : ∀ t ∈ Ioo a b, ∀ x, Q t x ≤ C)
    (hinit : ∀ x, m ≤ φ x) :
    ∀ t ∈ Icc a b, ∀ x, m * Real.exp (-C * (t - a)) ≤ u t x := by
  let W : ℝ → ℝ := fun t => m * Real.exp (-C * (t - a))
  have hW : Continuous W := continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have hW' (t : ℝ) : HasDerivAt W (-C * W t) t := by
    have hd := ((((hasDerivAt_id t).sub_const a).const_mul (-C)).exp).const_mul m
    convert hd using 1
    · rfl
    · dsimp only [W, id_eq]
      ring
  have hWpos (t : ℝ) : 0 ≤ W t := mul_nonneg hm (Real.exp_pos _).le
  obtain ⟨c, hc⟩ := (isCompact_Icc.prod isCompact_univ).bddBelow_image hQ
  have hlow : ∀ t ∈ Ioo a b, ∀ x, -(-c) ≤ Q t x := by
    intro t ht x
    have hh := hc ⟨(t, x), ⟨Ioo_subset_Icc_self ht, mem_univ x⟩, rfl⟩
    simpa only [neg_neg, Function.uncurry] using! hh
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun t => LeviCivita (g t), fun t => LeviCivita_isMetricCompatible (g t)⟩
  let v : ℝ → M → ℝ := fun t x => u t x - W t
  have hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) :=
    hu.continuous.sub (hW.comp continuous_fst).continuousOn
  have hvspace (t : ℝ) (ht : t ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) 2 (v t) :=
    (hu.spatialC2 t ht).sub contMDiff_const
  have hvtime (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      HasDerivAt (fun r => v r x)
        (laplacianSubPotential (g t) (Q t) (u t) x - -C * W t) t :=
    (hu.equation t ht x).sub (hW' t)
  have hineq (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      0 ≤ deriv (fun r => v r x) t - laplacianAt G t (v t) x + Q t x * v t x := by
    have he := congrFun (laplacianSubPotential_sub (g t) (Q t)
      (hu.spatialC2 t ht) (contMDiff_const (c := W t))) x
    rw [laplacianSubPotential_const] at he
    change laplacianSubPotential (g t) (Q t) (v t) x = _ at he
    simp only [Pi.sub_apply] at he
    have hn := mul_nonneg (sub_nonneg.mpr (hupper t ht x)) (hWpos t)
    rw [(hvtime t ht x).deriv]
    dsimp only [laplacianAt, G, laplacianSubPotential] at he ⊢
    nlinarith
  have hn := compact_potential_supersolution_nonneg G a b (-c) Q v hv hvspace
    (fun t ht x => (hvtime t ht x).differentiableAt) hlow hineq (fun x => by
      dsimp only [v, W]
      rw [sub_self, mul_zero, Real.exp_zero, mul_one, hu.initial]
      exact sub_nonneg.mpr (hinit x))
  intro t ht x
  exact sub_nonneg.mp (hn t ht x)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- An actual closed-time solution slice as its genuine continuous function. -/
def IsPotentialHeatSolution.continuousMap
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u)
    (t : ℝ) (ht : t ∈ Icc a b) : C(M, ℝ) :=
  ⟨u t, hu.continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht, mem_univ x⟩)⟩

/-- The actual supremum norm satisfies the exact exponential potential bound,
including both closed time faces and arbitrary signed continuous initial data. -/
theorem IsPotentialHeatSolution.norm_le_exp
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ : C(M, ℝ)} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u)
    (c : ℝ) (hQ : ∀ t ∈ Ioo a b, ∀ x, -c ≤ Q t x)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖hu.continuousMap t ht‖ ≤ Real.exp (c * (t - a)) * ‖φ‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mpr
  intro x
  have hh := hu.abs_le_exp c ‖φ‖ (norm_nonneg _) hQ
    (fun y => φ.norm_coe_le_norm y) t ht x
  simpa only [continuousMap, ContinuousMap.coe_mk, Real.norm_eq_abs, mul_comm] using! hh

end RicciFlow.Analysis.Heat.Evolving
