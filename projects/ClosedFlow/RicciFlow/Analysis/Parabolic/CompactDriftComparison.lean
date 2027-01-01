/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.CompactComparison

/-!
# Compact drift comparison with continuous endpoints

A lower barrier follows from the differential inequality only where the function
is negative. No endpoint time derivatives or regularity of the drift is required.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]
/-- Interior comparison only on the negative region; both endpoints follow by continuity. -/
theorem compact_drift_supersolution_nonneg_of_negative
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b : ℝ)
    (X : ℝ → (x : M) → TangentSpace I x) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hineq : ∀ t ∈ Ioo a b, ∀ x, u t x < 0 →
      0 ≤ deriv (fun r => u r x) t - laplacianAt G t (u t) x -
        (G.metric t).inner x (X t x) (gradientFun (G.metric t) (u t) x))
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
  have h := strict_barrier_nonnegative_of_positive_time_interior G' (b - a)
    (fun t => X (a + t)) (fun t x => u (a + t) x) hcont
    (fun x => by simpa using hinit x)
    (fun t ht x => (htime t ht x).differentiableAt.differentiableWithinAt)
    (fun t ht x => (hu_space (a + t) (hshift t ht)).mdifferentiableAt (by norm_num))
    (fun t ht x => (gradientFun_contMDiffAt_one (G.metric (a + t))
      (hu_space (a + t) (hshift t ht)).contMDiffAt).mdifferentiableAt one_ne_zero)
    (fun t ht x hx => by
      rw [parabolicOperatorWithDrift_eq,
        (htime t ht x).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (ht.1.trans ht.2) t ⟨ht.1.le, ht.2.le⟩)]
      change 0 ≤ deriv (fun r => u r x) (a + t) -
        (laplacianAt G (a + t) (u (a + t)) x +
          (G.metric (a + t)).inner x (X (a + t) x)
            (gradientFun (G.metric (a + t)) (u (a + t)) x))
      linarith only [hineq (a + t) (hshift t ht) x hx])
  intro t ht x
  have ht' : t - a ∈ Icc 0 (b - a) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa using h (t - a) ht' x
end DifferentialGeometry.Analysis.Parabolic
namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]
/-- A constant upper barrier requires the drift inequality only above that barrier. -/
theorem compact_drift_subsolution_le_of_above
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b c : ℝ)
    (X : ℝ → (x : M) → TangentSpace I x) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hineq : ∀ t ∈ Ioo a b, ∀ x, c < u t x →
      deriv (fun r => u r x) t - laplacianAt G t (u t) x -
        (G.metric t).inner x (X t x) (gradientFun (G.metric t) (u t) x) ≤ 0)
    (hinit : ∀ x, u a x ≤ c) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ c := by
  have h := compact_drift_supersolution_nonneg_of_negative G a b X
    (fun t x => c - u t x) (continuousOn_const.sub hu)
    (fun t ht => contMDiff_const.sub (hu_space t ht))
    (fun t ht x => (hu_time t ht x).const_sub c)
    (fun t ht x hx => by
      have hd (y : M) := (hu_space t ht).mdifferentiableAt (x := y) (by norm_num)
      have hgrad := (gradientFun_contMDiffAt_one (G.metric t)
        ((hu_space t ht).contMDiffAt (x := x))).mdifferentiableAt one_ne_zero
      have hcgrad := (gradientFun_contMDiffAt_one (G.metric t)
        (contMDiffAt_const (c := c) : ContMDiffAt I 𝓘(ℝ) 2 (fun _ : M => c) x)
        ).mdifferentiableAt one_ne_zero
      rw [(HasDerivAt.const_sub c (hu_time t ht x).hasDerivAt).deriv,
        laplacianAt_sub G t (fun _ => mdifferentiableAt_const) hd hcgrad hgrad,
        gradientFun_sub (G.metric t) mdifferentiableAt_const (hd x),
        gradientFun_const]
      simp only [laplacianAt, laplacian_const, zero_sub, map_neg]
      have hi := hineq t ht x (by linarith)
      change deriv (fun r => u r x) t -
        laplacian (G.connection t) (G.metric t) (u t) x -
          (G.metric t).inner x (X t x) (gradientFun (G.metric t) (u t) x) ≤ 0 at hi
      linarith only [hi])
    (fun x => sub_nonneg.mpr (hinit x))
  intro t ht x
  exact sub_nonneg.mp (h t ht x)
end DifferentialGeometry.Analysis.Parabolic
namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]
/-- A genuine quadratic absorption term yields the sharp weighted bound, including `T = 0`. -/
theorem compact_drift_quadratic_decay
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b T : ℝ) (hT : 0 ≤ T)
    (X : ℝ → (x : M) → TangentSpace I x) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hnonneg : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ u t x)
    (hineq : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t - laplacianAt G t (u t) x -
        (G.metric t).inner x (X t x) (gradientFun (G.metric t) (u t) x) ≤ -2 * u t x ^ 2)
    (hinit : ∀ x, 2 * T * u a x ≤ 1) :
    ∀ t ∈ Icc a b, ∀ x, 2 * (T + t - a) * u t x ≤ 1 := by
  let w : ℝ → M → ℝ := fun t x => 2 * (T + t - a) * u t x
  have hscale (t : ℝ) : HasDerivAt (fun r => 2 * (T + r - a)) 2 t := by
    convert (((hasDerivAt_id t).const_add T).sub_const a).const_mul 2 using 1 <;> norm_num
  have hs : Continuous (fun p : ℝ × M => 2 * (T + p.1 - a)) :=
    continuous_const.mul ((continuous_const.add continuous_fst).sub continuous_const)
  apply compact_drift_subsolution_le_of_above G a b 1 X w (hs.continuousOn.mul hu)
    (fun t ht => contMDiff_const.mul (hu_space t ht))
    (fun t ht x => (hscale t).differentiableAt.mul (hu_time t ht x))
    ?_ (fun x => by simpa [w] using hinit x)
  intro t ht x hw
  have hd (y : M) := (hu_space t ht).mdifferentiableAt (x := y) (by norm_num)
  have hgrad := (gradientFun_contMDiffAt_one (G.metric t)
    ((hu_space t ht).contMDiffAt (x := x))).mdifferentiableAt one_ne_zero
  have hlap : laplacianAt G t (w t) x =
      2 * (T + t - a) * laplacianAt G t (u t) x := by
    exact laplacianAt_smul G t (2 * (T + t - a)) hd hgrad
  have hgr : gradientFun (G.metric t) (w t) x =
      (2 * (T + t - a)) • gradientFun (G.metric t) (u t) x := by
    exact gradientFun_const_smul (G.metric t) _ (hd x)
  have htime := (hscale t).mul (hu_time t ht x).hasDerivAt
  simp only [Pi.mul_def] at htime
  rw [htime.deriv, hlap, hgr]
  simp only [map_smul, smul_eq_mul]
  have hσ : 0 ≤ 2 * (T + t - a) := by linarith [ht.1]
  have hi := mul_le_mul_of_nonneg_left (hineq t ht x) hσ
  have hn := mul_nonneg (hnonneg t ht x) (show 0 ≤ w t x - 1 by linarith)
  dsimp only [w] at hn
  nlinarith only [hi, hn]
end DifferentialGeometry.Analysis.Parabolic

