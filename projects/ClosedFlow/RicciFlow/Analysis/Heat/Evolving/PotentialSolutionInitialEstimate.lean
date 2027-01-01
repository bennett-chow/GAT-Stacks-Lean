/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionCongr
import RicciFlow.Geometry.Operator.ScalarGeneratorAdd

/-!
# Uniform short-time barriers for actual potential evolutions

A lower bound on the actual potential and an upper bound on the actual
canonical generator of a static test give a quantitative short-time barrier.
The original initial mismatch is retained and both closed endpoints are used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry RicciFlow.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Negating an actual potential solution negates its data with the same potential. -/
theorem IsPotentialHeatSolution.neg
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u) :
    IsPotentialHeatSolution g Q a b (-φ) (fun t => -u t) := by
  have hz : IsPotentialHeatSolution g Q a b (fun _ => 0) (fun _ _ => 0) := by
    refine ⟨continuousOn_const, fun _ _ => contMDiff_const, ?_, fun _ => rfl⟩
    intro t _ x
    simpa only [laplacianSubPotential_const, mul_zero, neg_zero] using
      (hasDerivAt_const t (0 : ℝ))
  have h := hz.sub hu
  change IsPotentialHeatSolution g Q a b (0 - φ) (fun t => 0 - u t) at h
  simpa only [zero_sub] using h

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Restricting the terminal time retains the exact original initial data. -/
theorem IsPotentialHeatSolution.restrict_end
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b c : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u)
    (hcb : c ≤ b) : IsPotentialHeatSolution g Q a c φ u where
  continuous := hu.continuous.mono (Set.prod_mono (Icc_subset_Icc le_rfl hcb) Subset.rfl)
  spatialC2 := fun t ht => hu.spatialC2 t ⟨ht.1, ht.2.trans_le hcb⟩
  equation := fun t ht => hu.equation t ⟨ht.1, ht.2.trans_le hcb⟩
  initial := hu.initial

/-- A static C2 test gives an actual short-time upper barrier for the
canonical potential equation. No time regularity of the original metric,
potential or initial datum is added to the classical solution hypotheses. -/
theorem IsPotentialHeatSolution.le_static_short_time_barrier
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ ψ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 2 ψ) (A C ε : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hsmall : A * (b - a) ≤ 1 / 2)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -A ≤ Q t x)
    (hgen : ∀ t ∈ Ioo a b, ∀ x, laplacianSubPotential (g t) (Q t) ψ x ≤ C)
    (hinit : ∀ x, φ x ≤ ψ x + ε) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ ψ x + ε + 2 * (C + A * ε) * (t - a) := by
  let D := 2 * (C + A * ε)
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (add_nonneg hC (mul_nonneg hA hε))
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun t => LeviCivita (g t), fun t => LeviCivita_isMetricCompatible (g t)⟩
  let v : ℝ → M → ℝ := fun t x => ψ x + (ε + D * (t - a)) - u t x
  have hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) :=
    ((hψ.continuous.comp continuous_snd).add
      (continuous_const.add
        (continuous_const.mul (continuous_fst.sub continuous_const)))).continuousOn.sub
      hu.continuous
  have hvspace (t : ℝ) (ht : t ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) 2 (v t) :=
    (hψ.add contMDiff_const).sub (hu.spatialC2 t ht)
  have hvtime (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      HasDerivAt (fun r => v r x) (D - laplacianSubPotential (g t) (Q t) (u t) x) t := by
    have hd := ((((hasDerivAt_id t).sub_const a).const_mul D).const_add ε).const_add (ψ x)
    convert hd.sub (hu.equation t ht x) using 1 <;>
      simp only [v, id_eq, mul_one]
    funext r
    rfl
  have hineq (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      0 ≤ deriv (fun r => v r x) t - laplacianAt G t (v t) x + Q t x * v t x := by
    have he := congrFun (laplacianSubPotential_sub (g t) (Q t)
      (hψ.add (contMDiff_const (c := ε + D * (t - a)))) (hu.spatialC2 t ht)) x
    have ha := congrFun (laplacianSubPotential_add (g t) (Q t)
      hψ (contMDiff_const (c := ε + D * (t - a)))) x
    have hc := congrFun (laplacianSubPotential_const (g t) (Q t) (ε + D * (t - a))) x
    have hvo : 0 ≤ ε + D * (t - a) := add_nonneg hε (mul_nonneg hD (by linarith [ht.1]))
    have hlow := mul_le_mul_of_nonneg_right (hQ t ht x) hvo
    have hbound := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le a) hA
    have hhalf : A * (t - a) ≤ 1 / 2 := hbound.trans hsmall
    have hscaled := mul_le_mul_of_nonneg_left hhalf hD
    have hb := hgen t ht x
    rw [(hvtime t ht x).deriv]
    change 0 ≤ (D - laplacianSubPotential (g t) (Q t) (u t) x) -
      laplacian (LeviCivita (g t)) (g t) (v t) x + Q t x * v t x
    change laplacianSubPotential (g t) (Q t) (v t) x = _ at he
    simp only [Pi.sub_apply, Pi.add_apply] at he ha hc
    rw [ha, hc] at he
    dsimp only [laplacianSubPotential] at he
    dsimp only [laplacianSubPotential] at hb ⊢
    dsimp only [D] at hscaled
    nlinarith
  have hn := compact_potential_supersolution_nonneg G a b A Q v hv hvspace
    (fun t ht x => (hvtime t ht x).differentiableAt) hQ hineq (fun x => by
      dsimp only [v]
      rw [sub_self, mul_zero, add_zero, hu.initial]
      exact sub_nonneg.mpr (hinit x))
  intro t ht x
  have hh := hn t ht x
  dsimp only [v, D] at hh
  linarith

/-- A C2 test with bounded actual potential generator and a uniform initial
mismatch controls the original solution uniformly on a short closed interval. -/
theorem IsPotentialHeatSolution.abs_sub_test_le_short_time
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {φ ψ : M → ℝ} {u : ℝ → M → ℝ} (hu : IsPotentialHeatSolution g Q a b φ u)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 2 ψ) (A C ε : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hsmall : A * (b - a) ≤ 1 / 2)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -A ≤ Q t x)
    (hgen : ∀ t ∈ Ioo a b, ∀ x, |laplacianSubPotential (g t) (Q t) ψ x| ≤ C)
    (he : ∀ x, |φ x - ψ x| ≤ ε) :
    ∀ t ∈ Icc a b, ∀ x, |u t x - ψ x| ≤ ε + 2 * (C + A * ε) * (t - a) := by
  have hi := hu.le_static_short_time_barrier hψ A C ε hA hC hε hsmall hQ
    (fun t ht x => (le_abs_self _).trans (hgen t ht x))
    (fun x => by have h := (abs_le.mp (he x)).2; linarith)
  have hn := hu.neg.le_static_short_time_barrier hψ.neg A C ε hA hC hε hsmall hQ ?_
    (fun x => by have h := (abs_le.mp (he x)).1; simp only [Pi.neg_apply]; linarith)
  · intro t ht x
    have hh := hi t ht x
    have hl := hn t ht x
    simp only [Pi.neg_apply] at hl
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro t ht x
    have hl := laplacianSubPotential_sub (g t) (Q t) (contMDiff_const (c := (0 : ℝ))) hψ
    change laplacianSubPotential (g t) (Q t) (0 - ψ) = _ at hl
    rw [zero_sub, laplacianSubPotential_const] at hl
    have hh := congrFun hl x
    simp only [Pi.sub_apply, mul_zero, zero_sub] at hh
    change laplacianSubPotential (g t) (Q t) (-ψ) x ≤ C
    rw [hh]
    exact (neg_le_abs _).trans (hgen t ht x)

end RicciFlow.Analysis.Heat.Evolving
