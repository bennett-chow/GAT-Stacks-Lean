/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Integration.SignDerivative

/-! All compact planar tests detect the line measure in the derivative of sign. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

/-- The first-coordinate sign identity holds for every compact C1 planar test,
not just for separated products of one-dimensional tests. -/
theorem integral_stepSign_mul_fderiv_fst_eq_line (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) :
    (∫ z : ℝ × ℝ, (if z.1 ≤ 0 then (-1 : ℝ) else 1) *
      fderiv ℝ φ z (1, 0)) = -2 * ∫ y : ℝ, φ (0, y) := by
  let s : ℝ × ℝ → ℝ := fun z => if z.1 ≤ 0 then -1 else 1
  have hs : Measurable s := measurable_const.piecewise
    (isClosed_le continuous_fst continuous_const).measurableSet measurable_const
  have hdi : Integrable (fun z : ℝ × ℝ => fderiv ℝ φ z (1, 0)) :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hK.fderiv_apply ℝ (1, 0))
  have hi : Integrable (fun z => s z * fderiv ℝ φ z (1, 0)) :=
    hdi.bdd_mul (c := 1) hs.aestronglyMeasurable
      (Eventually.of_forall fun z => by dsimp only [s]; split_ifs <;> norm_num)
  have hline (y : ℝ) :
      (∫ x : ℝ, s (x, y) * fderiv ℝ φ (x, y) (1, 0)) = -2 * φ (0, y) := by
    have hc : ContDiff ℝ 1 (fun x : ℝ => φ (x, y)) :=
      hφ.comp (contDiff_id.prodMk contDiff_const)
    have he : Topology.IsClosedEmbedding (fun x : ℝ => (x, y)) := by
      refine ⟨isEmbedding_prodMkLeft y, ?_⟩
      have hr : range (fun x : ℝ => (x, y)) = univ ×ˢ {y} := by
        ext z
        rcases z with ⟨a, b⟩
        simp [eq_comm]
      rw [hr]
      exact isClosed_univ.prod isClosed_singleton
    have hk : HasCompactSupport (fun x : ℝ => φ (x, y)) := hK.comp_isClosedEmbedding he
    have hd (x : ℝ) : deriv (fun t : ℝ => φ (t, y)) x = fderiv ℝ φ (x, y) (1, 0) :=
      ((hφ.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv
    simpa only [hd, s] using integral_stepSign_mul_deriv_eq_neg_twice _ hc hk
  change (∫ z, s z * fderiv ℝ φ z (1, 0)) = _
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  simp_rw [hline]
  exact integral_const_mul _ _
