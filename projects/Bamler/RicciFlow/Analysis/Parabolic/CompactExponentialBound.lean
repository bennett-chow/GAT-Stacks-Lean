/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.CompactComparison

/-! # Exponential upper bounds for compact potential equations -/
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- A compact potential subsolution initially bounded by one remains below the
scalar exponential barrier. Only the lower potential bound and interior C2/time
regularity are used; both endpoints are retained by joint continuity. -/
theorem compact_potential_subsolution_le_exp
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) (a b C : ℝ)
    (Q u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ univ))
    (hus : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (hut : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun r => u r x) t)
    (hQ : ∀ t ∈ Ioo a b, ∀ x, -C ≤ Q t x)
    (hineq : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun r => u r x) t - laplacianAt G t (u t) x + Q t x * u t x ≤ 0)
    (hinit : ∀ x, u a x ≤ 1) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ Real.exp (C * (t - a)) := by
  let v : ℝ → ℝ := fun t => Real.exp (C * (t - a))
  have hvc : Continuous v := Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))
  have hvd (t : ℝ) : HasDerivAt v (C * v t) t := by
    convert (((hasDerivAt_id t).sub_const a).const_mul C).exp using 1 <;>
      simp only [mul_one, v, mul_comm, id_eq]
  let w : ℝ → M → ℝ := fun t x => u t x - v t
  have hwd (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      HasDerivAt (fun r => w r x) (deriv (fun r => u r x) t - C * v t) t :=
    (hut t ht x).hasDerivAt.sub (hvd t)
  have hwl (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      laplacianAt G t (w t) x = laplacianAt G t (u t) x := by
    have hconst : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun _ : M => v t) := contMDiff_const
    have hsub := laplacianAt_sub G t (x := x)
      (fun y => (hus t ht).mdifferentiableAt (by norm_num))
      (fun y => hconst.mdifferentiableAt (by norm_num))
      ((gradientFun_contMDiffAt_one (G.metric t) (hus t ht).contMDiffAt).mdifferentiableAt
        one_ne_zero)
      ((gradientFun_contMDiffAt_one (G.metric t) hconst.contMDiffAt).mdifferentiableAt
        one_ne_zero)
    simpa only [w, laplacianAt, laplacian_const, sub_zero] using hsub
  have hw := DifferentialGeometry.Analysis.Parabolic.compact_potential_subsolution_nonpos
    G a b C Q w (hu.sub (hvc.comp continuous_fst).continuousOn)
    (fun t ht => (hus t ht).sub contMDiff_const)
    (fun t ht x => (hwd t ht x).differentiableAt) hQ
    (fun t ht x => by
      rw [(hwd t ht x).deriv, hwl t ht x]
      have h := mul_nonneg (by linarith [hQ t ht x] : 0 ≤ C + Q t x)
        (Real.exp_pos (C * (t - a))).le
      change deriv (fun r => u r x) t - C * v t - laplacianAt G t (u t) x +
        Q t x * (u t x - v t) ≤ 0
      dsimp only [v] at *
      nlinarith [hineq t ht x])
    (fun x => by simpa only [w, v, sub_self, mul_zero, Real.exp_zero, sub_nonpos] using hinit x)
  intro t ht x
  exact sub_nonpos.mp (hw t ht x)

end RicciFlow.Analysis.Parabolic
