/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.IntegralBounds
import Mathlib.Tactic

/-!
# Curvature of a curve in an evolving metric

The regularized inequality retains the cubic reaction at a zero of curvature, and
the integrated estimate applies to the actual total curvature on a smooth interval.
-/

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

namespace RicciFlow.Poincare.MovingCurve

private theorem sqrt_comparison {k h n C d v a : ℝ} (hk : 0 ≤ k) (hh : 0 < h)
    (hkh : k ≤ h) (hn : 0 ≤ n) (hC : 0 ≤ C) (hd : d ^ 2 ≤ 4 * k ^ 2 * n)
    (hv : v ≤ a - 2 * n + 2 * (k ^ 2) ^ 2 + 2 * C * (k ^ 2 + k)) :
    1 / (2 * h) * v ≤ 1 / (2 * h) * a - d ^ 2 / (4 * h ^ 3) + k ^ 3 + C * (h + 1) := by
  have hdiff : d ^ 2 / (4 * h ^ 3) ≤ n / h := by
    apply (div_le_div_iff₀ (by positivity) hh).2
    nlinarith [mul_le_mul_of_nonneg_right hd hh.le,
      mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hk hkh 2))
        (mul_nonneg (by positivity : 0 ≤ 4 * h) hn)]
  have hcubic : (k ^ 2) ^ 2 / h ≤ k ^ 3 := by
    apply (div_le_iff₀ hh).2
    nlinarith [mul_nonneg (by positivity : 0 ≤ k ^ 3) (sub_nonneg.mpr hkh)]
  have hambient : C * (k ^ 2 + k) / h ≤ C * (h + 1) := by
    apply (div_le_iff₀ hh).2
    nlinarith [mul_nonneg hC (sub_nonneg.mpr (pow_le_pow_left₀ hk hkh 2)),
      mul_nonneg hC (sub_nonneg.mpr hkh)]
  calc
    1 / (2 * h) * v ≤ 1 / (2 * h) * (a - 2 * n + 2 * (k ^ 2) ^ 2 + 2 * C * (k ^ 2 + k)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 1 / (2 * h) * a - n / h + (k ^ 2) ^ 2 / h + C * (k ^ 2 + k) / h := by ring
    _ ≤ _ := by linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  {D : RealTimeInterval} {a b s u : ℝ}

/-- The corrected estimate with the unregularized cubic reaction in the book. -/
-- BEGIN READER regularized_curvature_cubic
theorem regularized_curvature_cubic (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Icc s u))
    (ε : ℝ) (hε : 0 < ε) (x t : ℝ) (ht : t ∈ Icc s u) :
    derivWithin (fun r => c.regularizedCurvature B.family.metric ε x r) (Icc s u) t ≤
      c.ds B.family.metric (c.ds B.family.metric (c.regularizedCurvature B.family.metric ε)) x t +
      c.curvature B.family.metric x t ^ 3 +
        B.C * (c.regularizedCurvature B.family.metric ε x t + 1) := by
  let g := B.family.metric
  have htime : DifferentiableWithinAt ℝ (fun r => c.curvatureSq g x r) (Icc s u) t := by
    have hcs := CurveMap.Field.smoothOn_curvatureSq g B.smooth (fun r hr => B.regular (hwindow hr))
      (uniqueDiffOn_Icc hsu) c hc.smooth hc.immersed
    have hz : ContDiffWithinAt ℝ ∞ (fun r : ℝ => (x,r)) (Icc s u) t :=
      contDiffWithinAt_const.prodMk contDiffWithinAt_id
    exact ((hcs.contDiffWithinAt ⟨mem_univ x, ht⟩).comp t hz
      (fun r hr => ⟨mem_univ x, hr⟩)).differentiableWithinAt (by norm_num)
  have htreg := CurveMap.derivWithin_regularizedCurvature g c (Icc s u) ε hε x t
    ((uniqueDiffOn_Icc hsu) t ht) htime.hasDerivWithinAt
  have hsreg := CurveMap.ds_ds_regularizedCurvature g c (Icc s u) hc.smooth hc.immersed ε hε x t ht
  have hn := c.normSq_nonneg g (c.normalCurvatureDerivative g) x t
  have hk := c.curvature_nonneg g x t
  have hsq := c.curvature_sq g x t
  have hkle := (c.regularizedCurvature_error g ε hε.le x t).1
  have hpos : 0 < c.regularizedCurvature g ε x t := by
    apply Real.sqrt_pos.mpr
    nlinarith [c.normSq_nonneg g (c.curvatureVector g) x t, sq_pos_of_pos hε,
      (show c.curvatureSq g x t = c.normSq g (c.curvatureVector g) x t from rfl)]
  have hC : 0 ≤ B.C := by
    rw [RicciBackground.C]
    linarith [B.B₀_nonneg,B.B₁_nonneg,B.B₂_nonneg]
  have hgrad := CurveMap.ds_curvatureSq_sq_le_mul_normSq_normalCurvatureDerivative g c
    (Icc s u) hc.smooth hc.immersed x t ht
  have hev := curvature_evolution_le B hsu hwindow c hc x t ht
  rw [htreg,hsreg]
  apply sqrt_comparison hk hpos (by linarith) hn hC
  · simpa only [hsq] using hgrad
  · simpa only [hsq] using hev
-- END READER regularized_curvature_cubic

/-- Integrating over the parameter circle also controls times of vanishing curvature. -/
-- BEGIN READER total_curvature_and_length
theorem total_curvature_and_length (B : RicciBackground (I := I) (M := M) D a b)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Icc s u)) {r t : ℝ}
    (hr : r ∈ Icc s u) (ht : t ∈ Icc r u) :
    c.totalCurvature B.family.metric t + c.length B.family.metric t ≤
      Real.exp ((B.C + B.B₀)*(t-r)) *
        (c.totalCurvature B.family.metric r + c.length B.family.metric r) := by
  exact ((rfs_csf_integral_bounds B hsu hwindow c hc).2.2.2.2 r hr t ht).2.2.2
-- END READER total_curvature_and_length

end RicciFlow.Poincare.MovingCurve

#print axioms RicciFlow.Poincare.MovingCurve.regularized_curvature_cubic
#print axioms RicciFlow.Poincare.MovingCurve.total_curvature_and_length
