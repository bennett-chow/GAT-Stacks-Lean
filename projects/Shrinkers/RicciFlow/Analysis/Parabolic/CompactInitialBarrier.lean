/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.CompactComparison

/-! # Actual compact heat evolutions stay within the fixed-test affine barriers -/

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

omit [I.Boundaryless] [CompactSpace M] in
private theorem laplacianAt_sub_two
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (t : ℝ)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) 2 h) (x : M) :
    laplacianAt G t (fun y => f y - h y) x =
      laplacianAt G t f x - laplacianAt G t h x := by
  exact laplacianAt_sub G t
    (fun y => hf.mdifferentiableAt (by norm_num))
    (fun y => hh.mdifferentiableAt (by norm_num))
    ((gradientFun_contMDiffAt_one (G.metric t) hf.contMDiffAt).mdifferentiableAt one_ne_zero)
    ((gradientFun_contMDiffAt_one (G.metric t) hh.contMDiffAt).mdifferentiableAt one_ne_zero)

omit [I.Boundaryless] [CompactSpace M] in
private theorem laplacianAt_neg_two
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (t : ℝ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (x : M) :
    laplacianAt G t (fun y => -f y) x = -laplacianAt G t f x := by
  have he := laplacianAt_sub_two G t (f := fun _ => 0) contMDiff_const hf x
  have hz : laplacianAt G t (fun _ => 0) x = 0 :=
    laplacian_const (G.connection t) (G.metric t) 0 x
  simpa only [zero_sub, hz] using he

private theorem compact_heat_upper_barrier
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b A : ℝ)
    (u : ℝ → M → ℝ) (f : M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hus : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hut : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hheat : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t ≤ laplacianAt G t (u t) x)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hbound : ∀ t ∈ Ioo a b, ∀ x, laplacianAt G t f x ≤ A)
    (hinit : ∀ x, u a x ≤ f x) :
    ∀ t ∈ Icc a b, ∀ x, u t x - f x ≤ A * (t - a) := by
  let w : ℝ → M → ℝ := fun t x => (u t x - f x) - A * (t - a)
  have hwc : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc a b ×ˢ univ) :=
    (hu.sub (hf.continuous.comp continuous_snd).continuousOn).sub
      (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
  have hws t (ht : t ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) 2 (w t) :=
    ((hus t ht).sub hf).sub contMDiff_const
  have hwd t (ht : t ∈ Ioo a b) (x : M) :
      HasDerivAt (fun r => w r x) (deriv (fun r => u r x) t - A) t := by
    convert ((hut t ht x).hasDerivAt.sub_const (f x)).sub
      (((hasDerivAt_id t).sub_const a).const_mul A) using 1 <;> first | rfl | ring
  have hwl t (ht : t ∈ Ioo a b) (x : M) :
      laplacianAt G t (w t) x = laplacianAt G t (u t) x - laplacianAt G t f x := by
    change laplacianAt G t (fun y => (u t y - f y) - A * (t - a)) x = _
    rw [laplacianAt_sub_two G t ((hus t ht).sub hf) contMDiff_const,
      laplacianAt_sub_two G t (hus t ht) hf]
    have hz : laplacianAt G t (fun _ => A * (t - a)) x = 0 :=
      laplacian_const (G.connection t) (G.metric t) (A * (t - a)) x
    rw [hz, sub_zero]
  have hw := DifferentialGeometry.Analysis.Parabolic.compact_potential_subsolution_nonpos
    G a b 0 (fun _ _ => 0) w hwc hws
    (fun t ht x => (hwd t ht x).differentiableAt)
    (fun _ _ _ => by norm_num)
    (fun t ht x => by
      rw [(hwd t ht x).deriv, hwl t ht x, zero_mul, add_zero]
      linarith [hheat t ht x, hbound t ht x])
    (fun x => by simpa only [w, sub_self, mul_zero, sub_zero] using sub_nonpos.mpr (hinit x))
  intro t ht x
  exact sub_nonpos.mp (hw t ht x)

/-- On a compact manifold, an actual heat solution with joint continuous initial
and final values stays within A times the elapsed time of its fixed initial test,
provided the actual test Laplacian is bounded by A. Only C2 spatial slices and
ordinary interior time derivatives are needed. -/
theorem compact_heat_initial_test_error_bound
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b A : ℝ)
    (u : ℝ → M → ℝ) (f : M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hus : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hut : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hheat : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t = laplacianAt G t (u t) x)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hbound : ∀ t ∈ Ioo a b, ∀ x, |laplacianAt G t f x| ≤ A)
    (hinit : ∀ x, u a x = f x) :
    ∀ t ∈ Icc a b, ∀ x, |u t x - f x| ≤ A * (t - a) := by
  have hupper := compact_heat_upper_barrier G a b A u f hu hus hut
    (fun t ht x => (hheat t ht x).le) hf
    (fun t ht x => (abs_le.mp (hbound t ht x)).2) (fun x => (hinit x).le)
  have hlower := compact_heat_upper_barrier G a b A (fun t x => -u t x) (fun x => -f x)
    hu.neg (fun t ht => (hus t ht).neg) (fun t ht x => (hut t ht x).neg)
    (fun t ht x => by
      have hd : HasDerivAt (fun r => -u r x) (-deriv (fun r => u r x) t) t :=
        (hut t ht x).hasDerivAt.neg
      rw [hd.deriv, laplacianAt_neg_two G t (hus t ht), hheat t ht x])
    hf.neg
    (fun t ht x => by
      rw [laplacianAt_neg_two G t hf]
      linarith [(abs_le.mp (hbound t ht x)).1])
    (fun x => by rw [hinit x])
  intro t ht x
  exact abs_le.mpr ⟨by linarith [hlower t ht x], hupper t ht x⟩
end RicciFlow.Analysis.Parabolic
