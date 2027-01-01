/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashBootstrap
import RicciFlow.Bamler.Entropy.NashCenter
import RicciFlow.Geometry.Metric.BallOscillation

/-!
# Kernel oscillation on an intermediate center ball

An earlier entropy-weighted bootstrap bound gives a local oscillation
bound for the same kernel at a later intermediate slice. The entropy
normalization is at the final pole and retains the original reference
time. The center ball uses the intermediate Riemannian metric.

This is the local oscillation ingredient of Bamler I,
arXiv:2008.07093v3, `Thm_HK_Linfty_bound`. The earlier bootstrap
coefficient is an input here; its universal elimination remains separate.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Pairwise kernel oscillation on a center ball, from an earlier
entropy-weighted bound. No convexity or minimizing-geodesic premise
is imposed on the ball. All constants are explicit. -/
theorem kernel_oscillation_on_center_ball_of_entropy_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s m r t ρ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsm : s < m) (hmr : m < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (w : M) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ y, |K y m w s| ≤ B *
      Real.exp (-pointedNashEntropy S.family.metric K s m y))
    {x z p q : M} (hz : IsHnCenter S.family.metric K x t r z)
    (hp : p ∈ riemannianBallOf (S.family.metric r) z ρ)
    (hq : q ∈ riemannianBallOf (S.family.metric r) z ρ) :
    |K p r w s - K q r w s| ≤
      2 * (B / Real.sqrt (2 * (r - m)) *
        Real.exp (2 * (r - m) *
          ((Module.finrank ℝ E : ℝ) / (2 * (m - s)) - Rmin) +
          Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
            (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + ρ) -
          pointedNashEntropy S.family.metric K s t x)) * ρ := by
  let Lm := (Module.finrank ℝ E : ℝ) / (2 * (m - s)) - Rmin
  let Lr := Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)
  let N := pointedNashEntropy S.family.metric K s t x
  let e := Lr * (Real.sqrt (Hn (Module.finrank ℝ E) * (t - r)) + ρ)
  let F := 2 * (r - m) * Lm + e - N
  let C := B / Real.sqrt (2 * (r - m)) * Real.exp F
  have hd : 0 < 2 * (r - m) := by positivity
  have hC : 0 ≤ C := mul_nonneg
    (div_nonneg hB (Real.sqrt_nonneg _)) (Real.exp_pos F).le
  have he : Real.exp F ^ 2 = Real.exp (2 * F) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hCsq : 2 * (r - m) * C ^ 2 = B ^ 2 * Real.exp (2 * F) := by
    dsimp only [C]
    rw [mul_pow, div_pow, Real.sq_sqrt hd.le, he]
    field_simp [(sub_pos.mpr hmr).ne']
  have hgrad (y : M) (hy : y ∈ riemannianBallOf (S.family.metric r) z ρ) :
      (S.family.metric r).inner y
        (gradientFun (S.family.metric r) (fun u => K u r w s) y)
        (gradientFun (S.family.metric r) (fun u => K u r w s) y) ≤ C ^ 2 := by
    have hg' := kernel_gradient_sq_le_of_entropy_bound S hS hK hg hflow hcarrier
      has hsm hmr (hrt.trans htb) hn Rmin hR w hB hbound y
    have hN := pointedNashEntropy_sub_le_of_isHnCenter S hS hK hg hflow hcarrier
      has (hsm.trans hmr) hrt htb hn Rmin hR hz y
    let : PseudoMetricSpace M := (S.family.metric r).toPseudoMetricSpace
    have hdist : (riemannianEDistOf (S.family.metric r) z y).toReal < ρ := by
      change edist z y < ENNReal.ofReal ρ at hy
      exact edist_lt_ofReal.mp hy
    have hN' : N - pointedNashEntropy S.family.metric K s r y ≤ e :=
      hN.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdist.le)
        (Real.sqrt_nonneg _))
    have hexp : -2 * pointedNashEntropy S.family.metric K s r y +
        4 * (r - m) * Lm ≤ 2 * F := by
      dsimp only [F]
      linarith only [hN']
    have hh := hg'.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hexp) (sq_nonneg B))
    rw [← hCsq] at hh
    exact (mul_le_mul_iff_right₀ hd).mp hh
  have hsmooth := hK.classicalCore.spatialSmooth s r has
    (hsm.trans hmr) (hrt.trans htb) w
  exact DifferentialGeometry.Geometry.abs_sub_le_two_mul_of_gradient_sq_le_on_ball
    (S.family.metric r) (hsmooth.of_le (by simp)).contMDiffOn
    (C := ⟨C, hC⟩) hgrad hp hq

end RicciFlow.Bamler.Entropy
