/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionCongr
import RicciFlow.Geometry.Operator.ScalarGeneratorAdd

/-!
# Exact solution congruence on the original closed time slab

Equality on the original slab transports the actual solution class, and only
that equality is needed. The zero-potential class is exactly the existing
KernelFoundations heat-solution contract, without a changed endpoint or an
extra initial-data derivative.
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
/-- Negating an actual classical heat solution negates precisely its data. -/
theorem IsHeatSolution.neg
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsHeatSolution g a b φ u) :
    IsHeatSolution g a b (-φ) (fun t => -u t) := by
  have hz : IsPotentialHeatSolution g (fun _ _ => 0) a b (fun _ => 0) (fun _ _ => 0) := by
    refine ⟨continuousOn_const, fun _ _ => contMDiff_const, ?_, fun _ => rfl⟩
    intro t _ x
    simpa only [laplacianSubPotential_const, neg_zero, mul_zero] using
      (hasDerivAt_const t (0 : ℝ))
  have h := hz.sub ((isHeatSolution_iff_potential_zero g a b φ u).mp hu)
  apply (isHeatSolution_iff_potential_zero g a b (-φ) (fun t => -u t)).mpr
  change IsPotentialHeatSolution g (fun _ _ => 0) a b (0 - φ) (fun t => 0 - u t) at h
  simpa only [zero_sub] using h

/-- A static C2 test function with a uniform upper Laplacian bound gives an
actual barrier through both original endpoints. The initial mismatch is explicit. -/
theorem IsHeatSolution.le_static_barrier
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {φ ψ : M → ℝ}
    {u : ℝ → M → ℝ} (hu : IsHeatSolution g a b φ u)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 2 ψ) (C ε : ℝ)
    (hΔ : ∀ t ∈ Ioo a b, ∀ x, sliceLaplacian g t ψ x ≤ C)
    (hinit : ∀ x, φ x ≤ ψ x + ε) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ ψ x + ε + C * (t - a) := by
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    ⟨g, fun t => LeviCivita (g t), fun t => LeviCivita_isMetricCompatible (g t)⟩
  let v : ℝ → M → ℝ := fun t x => ψ x + (ε + C * (t - a)) - u t x
  have hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ) :=
    ((hψ.continuous.comp continuous_snd).add
      (continuous_const.add
        (continuous_const.mul (continuous_fst.sub continuous_const)))).continuousOn.sub
      hu.continuous
  have hvspace (t : ℝ) (ht : t ∈ Ioo a b) : ContMDiff I 𝓘(ℝ, ℝ) 2 (v t) :=
    (hψ.add contMDiff_const).sub (hu.spatialC2 t ht)
  have hvtime (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      HasDerivAt (fun r => v r x) (C - sliceLaplacian g t (u t) x) t := by
    have hd := ((((hasDerivAt_id t).sub_const a).const_mul C).const_add ε).const_add (ψ x)
    convert hd.sub (hu.equation t ht x) using 1 <;>
      simp only [v, id_eq, mul_one]
    funext r
    rfl
  have hineq (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      0 ≤ deriv (fun r => v r x) t - laplacianAt G t (v t) x + (0 : ℝ) * v t x := by
    have he := congrFun (laplacianSubPotential_sub (g t) (fun _ => 0)
      (hψ.add (contMDiff_const (c := ε + C * (t - a)))) (hu.spatialC2 t ht)) x
    have ha := congrFun (laplacianSubPotential_add (g t) (fun _ => 0)
      hψ (contMDiff_const (c := ε + C * (t - a)))) x
    have hc := congrFun (laplacianSubPotential_const (g t) (fun _ => 0)
      (ε + C * (t - a))) x
    simp only [laplacianSubPotential, zero_mul, sub_zero, Pi.sub_apply, Pi.add_apply,
      neg_zero] at he ha hc
    rw [(hvtime t ht x).deriv]
    change 0 ≤ (C - sliceLaplacian g t (u t) x) -
      laplacian (LeviCivita (g t)) (g t) (v t) x + 0 * v t x
    change laplacian (LeviCivita (g t)) (g t) (v t) x = _ at he
    rw [he, ha, hc]
    have hb := hΔ t ht x
    dsimp only [sliceLaplacian] at hb ⊢
    linarith
  have hn := compact_potential_supersolution_nonneg G a b 0 (fun _ _ => 0) v hv hvspace
    (fun t ht x => (hvtime t ht x).differentiableAt)
    (fun _ _ _ => by norm_num) hineq (fun x => by
      dsimp only [v]
      rw [sub_self, mul_zero, add_zero, hu.initial]
      exact sub_nonneg.mpr (hinit x))
  intro t ht x
  have hh := hn t ht x
  dsimp only [v] at hh
  linarith

/-- A C2 test function with bounded Laplacian and a uniform initial mismatch
controls the original solution on the whole closed slab. -/
theorem IsHeatSolution.abs_sub_test_le
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {φ ψ : M → ℝ}
    {u : ℝ → M → ℝ} (hu : IsHeatSolution g a b φ u)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) 2 ψ) (C ε : ℝ)
    (hΔ : ∀ t ∈ Ioo a b, ∀ x, |sliceLaplacian g t ψ x| ≤ C)
    (he : ∀ x, |φ x - ψ x| ≤ ε) :
    ∀ t ∈ Icc a b, ∀ x, |u t x - ψ x| ≤ ε + C * (t - a) := by
  have hi := hu.le_static_barrier hψ C ε
    (fun t ht x => (le_abs_self _).trans (hΔ t ht x))
    (fun x => by have h := (abs_le.mp (he x)).2; linarith)
  have hn := hu.neg.le_static_barrier hψ.neg C ε ?_
    (fun x => by have h := (abs_le.mp (he x)).1; simp only [Pi.neg_apply]; linarith)
  · intro t ht x
    have hh := hi t ht x
    have hl := hn t ht x
    simp only [Pi.neg_apply] at hl
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro t ht x
    have hl := laplacianSubPotential_sub (g t) (fun _ => 0)
      (contMDiff_const (c := (0 : ℝ))) hψ
    change laplacianSubPotential (g t) (fun _ => 0) (0 - ψ) = _ at hl
    rw [zero_sub] at hl
    have hc := laplacianSubPotential_const (g t) (fun _ => 0) 0
    rw [hc] at hl
    have hl' := congrFun hl x
    simp only [laplacianSubPotential, Pi.sub_apply, zero_mul, sub_zero, mul_zero, neg_zero] at hl'
    change sliceLaplacian g t (-ψ) x ≤ C
    change laplacian (LeviCivita (g t)) (g t) (-ψ) x ≤ C
    rw [hl']
    simpa only [zero_sub, sliceLaplacian] using (neg_le_abs _).trans (hΔ t ht x)

/-- A uniform bound on the actual Laplacian gives the quantitative initial
estimate for an original C2 datum, with both closed-slab endpoints included. -/
theorem IsHeatSolution.abs_sub_initial_le
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {φ : M → ℝ}
    {u : ℝ → M → ℝ} (hu : IsHeatSolution g a b φ u)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) 2 φ) (C : ℝ)
    (hΔ : ∀ t ∈ Ioo a b, ∀ x, |sliceLaplacian g t φ x| ≤ C) :
    ∀ t ∈ Icc a b, ∀ x, |u t x - φ x| ≤ C * (t - a) := by
  simpa only [zero_add] using hu.abs_sub_test_le hφ C 0 hΔ (fun x => by simp)

end RicciFlow.Analysis.Heat.Evolving
