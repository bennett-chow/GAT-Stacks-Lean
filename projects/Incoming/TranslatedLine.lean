/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu upper distance argument.
-/
import DifferentialGeometry.Geometry.Metric.CurveEnergy
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! # Line lengths in a regular chart of the outgoing manifold

The distance on the completed slice agrees with the intrinsic distance
on the whole regular manifold. A chart may be defined only on the smaller
common locus. Its derivative and the pullback metric are used there.
-/

open Bundle Manifold MeasureTheory Metric Set
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace MMPCheck.Projective

/-- Apply the Riemannian length bound to the image of a straight line
under a C¹ parametrization. No global chart, extension of a metric or
differentiability of the distance function is needed. -/
theorem translated_line {E F H M Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MetricSpace Z] (g : SmoothRiemannianMetric I M)
    (a : M → Z) (ha : ∀ x y, riemannianEDistOf g x y = edist (a x) (a y))
    {R : ℝ} (ι : E → M) (hi : ContMDiffOn 𝓘(ℝ, E) I 1 ι (ball 0 R))
    {G : E → E → ℝ} (pull : ∀ u ∈ ball (0 : E) R, ∀ v,
      G u v = g.inner (ι u) (mfderiv 𝓘(ℝ, E) I ι u v) (mfderiv 𝓘(ℝ, E) I ι u v)) :
    ∀ p ∈ ball (0 : E) R, ∀ q ∈ ball (0 : E) R,
      dist (a (ι p)) (a (ι q)) ≤
        ∫ s in Icc (0 : ℝ) 1, √(G ((1 - s) • p + s • q) (q - p)) := by
  intro p hp q hq
  let f : ℝ → E := AffineMap.lineMap p q
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 f :=
    contMDiff_iff_contDiff.mpr (AffineMap.contDiff_lineMap p q)
  have maps : MapsTo f (Icc 0 1) (ball 0 R) := by
    intro t ht
    rw [show f t = (1 - t) • p + t • q from AffineMap.lineMap_apply_module p q t]
    exact (convex_ball _ _) hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have vel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      mfderiv 𝓘(ℝ, ℝ) I (ι ∘ f) t (1 : ℝ) = mfderiv 𝓘(ℝ, E) I ι (f t) (q - p) := by
    have d := (hi.contMDiffAt (isOpen_ball.mem_nhds (maps ht))).mdifferentiableAt one_ne_zero
    have deriv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t (1 : ℝ) = q - p := by
      rw [mfderiv_eq_fderiv]
      exact (show HasDerivAt f (q - p) t from AffineMap.hasDerivAt_lineMap).deriv
    exact (mfderiv_comp_apply t d (hf.contMDiffAt.mdifferentiableAt one_ne_zero) (1 : ℝ)).trans
      (congrArg (fun v : E => mfderiv 𝓘(ℝ, E) I ι (f t) v) deriv)
  have len := riemannianEDistOf_toReal_le_arcLength g (zero_le_one : (0 : ℝ) ≤ 1)
    (hi.comp hf.contMDiffOn maps)
  have endpoints : dist (a (ι p)) (a (ι q)) ≤ Variation.arcLength g (ι ∘ f) 0 1 := by
    simpa only [ha, Function.comp_apply, f, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using len
  refine endpoints.trans_eq ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hv := congrArg (fun w => g.inner (ι (f t)) w w) (vel t ht)
  have loc : f t = (1 - t) • p + t • q := AffineMap.lineMap_apply_module p q t
  exact congrArg Real.sqrt ((hv.trans (pull (f t) (maps ht) (q - p)).symm).trans
    (congrArg (fun z => G z (q - p)) loc))

end MMPCheck.Projective
