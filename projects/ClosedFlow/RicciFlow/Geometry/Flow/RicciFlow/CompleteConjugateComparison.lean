/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CompleteBackwardPotential
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import RicciFlow.Geometry.Flow.RicciFlow.HamiltonGeometry

/-! # Actual complete Ricci-flow conjugate comparison -/
set_option autoImplicit false
noncomputable section
open Bundle Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] [PreconnectedSpace M]

/-- Complete conjugate comparison with a quantitative initial error. The
subsolution only needs an upper bound; the comparison solution is bounded.
The error grows by the scalar-curvature exponential on the same closed slab. -/
theorem complete_conjugate_comparison
    (g : ℝ → SmoothRiemannianMetric I M) {a b δ T B : ℝ}
    (hab : a < b) (hn : 2 ≤ Module.finrank ℝ E)
    (hflow : IsRicciFlowOn g (Icc a b))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (hB : 0 ≤ B) (hRm : ∀ t ∈ Icc a b, ∀ x,
      DifferentialGeometry.CheegerGromovCompactness.curvDerivNorm 0 (g t) x ≤ B)
    (hδ : 0 ≤ δ) (hδT : δ ≤ T) (hT : T ≤ b - a)
    (u w : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc δ T ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc δ T ×ˢ univ))
    (hut : ∀ t ∈ Ioo δ T, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hus : ∀ t ∈ Ioo δ T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hws : ∀ t ∈ Ioo δ T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t))
    (hPu : ∀ t ∈ Ioo δ T, ∀ x,
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita (g (b - t))) (g (b - t)) (u t) x -
        metricScalarAt (g (b - t)) x * u t x)
    (hPw : ∀ t ∈ Ioo δ T, ∀ x, HasDerivAt (fun s => w s x)
      (laplacian (LeviCivita (g (b - t))) (g (b - t)) (w t) x -
        metricScalarAt (g (b - t)) x * w t x) t)
    (hbounded : ∃ A : ℝ, ∀ t ∈ Icc δ T, ∀ x, u t x ≤ A)
    (hwbounded : ∃ A : ℝ, ∀ t ∈ Icc δ T, ∀ x, |w t x| ≤ A)
    {ε : ℝ} (hε : 0 ≤ ε) (hinit : ∀ x, u δ x ≤ w δ x + ε) :
    ∀ t ∈ Icc δ T, ∀ x, u t x ≤ w t x +
      ε * Real.exp ((Module.finrank ℝ E : ℝ)^2 * B * (t - δ)) := by
  let Q := (Module.finrank ℝ E : ℝ)^2 * B
  let e := fun t => ε * Real.exp (Q * (t - δ))
  let z := fun t x => u t x - w t x - e t
  have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg _) hB
  have he0 (t : ℝ) : 0 ≤ e t := mul_nonneg hε (Real.exp_pos _).le
  have hec : Continuous e :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have hed (t : ℝ) : HasDerivAt e (Q * e t) t := by
    convert (((((hasDerivAt_id t).sub_const δ).const_mul Q).exp).const_mul ε) using 1 <;>
      dsimp only [e, id_eq]
    ring
  have hz : ContinuousOn (Function.uncurry z) (Icc δ T ×ˢ univ) :=
    (hu.sub hw).sub (hec.comp continuous_fst).continuousOn
  have hzt (t : ℝ) (ht : t ∈ Ioo δ T) (x : M) :
      DifferentiableAt ℝ (fun s => z s x) t :=
    ((hut t ht x).sub (hPw t ht x).differentiableAt).sub (hed t).differentiableAt
  have hzs (t : ℝ) (ht : t ∈ Ioo δ T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (z t) :=
    ((hus t ht).sub (hws t ht)).sub contMDiff_const
  have hR (t : ℝ) (ht : t ∈ Icc δ T) (x : M) :
      -Q ≤ metricScalarAt (g (b - t)) x := by
    have hs : b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hb := (RicciFlow.Geometry.Curvature.abs_scalar_le_curvDerivNorm (g (b - t)) x).trans
      (mul_le_mul_of_nonneg_left (hRm (b - t) hs x) (sq_nonneg _))
    exact (abs_le.mp hb).1
  have hPz (t : ℝ) (ht : t ∈ Ioo δ T) (x : M) (_ : 0 < z t x) :
      deriv (fun s => z s x) t ≤
        laplacian (LeviCivita (g (b - t))) (g (b - t)) (z t) x -
          metricScalarAt (g (b - t)) x * z t x := by
    have hd := (((hut t ht x).hasDerivAt.sub (hPw t ht x)).sub (hed t)).deriv
    have hl : laplacian (LeviCivita (g (b - t))) (g (b - t)) (z t) x =
        laplacian (LeviCivita (g (b - t))) (g (b - t)) (u t) x -
          laplacian (LeviCivita (g (b - t))) (g (b - t)) (w t) x := by
      dsimp only [z]
      rw [laplacian_sub_const _ _ (e t)
        (((hus t ht).sub (hws t ht)).mdifferentiable (by simp)) x,
        laplacian_sub_at_of_contMDiffAt _ _ (hus t ht).contMDiffAt (hws t ht).contMDiffAt]
    change deriv (fun s => z s x) t = _ at hd
    rw [hd, hl]
    have hh := mul_nonneg (show 0 ≤ Q + metricScalarAt (g (b - t)) x from
      by linarith only [hR t ⟨ht.1.le, ht.2.le⟩ x]) (he0 t)
    dsimp only [z]
    nlinarith only [hPu t ht x, hh]
  have hzb : ∃ A : ℝ, ∀ t ∈ Icc δ T, ∀ x, z t x ≤ A := by
    obtain ⟨A, hA⟩ := hbounded
    obtain ⟨D, hD⟩ := hwbounded
    refine ⟨A + D, ?_⟩
    intro t ht x
    have hwlow := (abs_le.mp (hD t ht x)).1
    dsimp only [z]
    linarith only [hA t ht x, hwlow, he0 t]
  have hzi (x : M) : z δ x ≤ 0 := by
    simpa only [z, e, sub_self, mul_zero, Real.exp_zero, mul_one, sub_nonpos] using
      (show u δ x - w δ x ≤ ε by linarith only [hinit x])
  have hh := complete_backward_potential_nonpos g hab hn hflow hcomplete hB hRm hδ hδT hT hQ
    z hz hzt (fun t ht => (hzs t ht).of_le (by simp))
    (fun t x => metricScalarAt (g (b - t)) x)
    (fun t ht => hR t ⟨ht.1.le, ht.2.le⟩) hPz hzb hzi
  intro t ht x
  have hzle := hh t ht x
  dsimp only [z, e, Q] at hzle
  linarith only [hzle]

end RicciFlow.Geometry.Flow
