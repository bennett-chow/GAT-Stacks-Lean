/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.Smooth
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarGradient

/-! # Reciprocal spatial Gram coarea on one actual regular first level

After fixing a regular value of the first coordinate, scalar coarea for the
second coordinate has precisely the reciprocal ORIGINAL two-gradient Gram
Jacobian. The weights may be infinite. This fixed-level statement does not
assert joint measurability in the first value or in time, nor select a fiber.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 2))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (s : ℝ) : MeasurableSpace {x : M // f x = s} := borel _
private local instance (f : M → ℝ) (s : ℝ) : BorelSpace {x : M // f x = s} := ⟨rfl⟩

/-- On a fixed regular first level, the second scalar coarea formula has the
reciprocal spatial Gram factor of the original ambient metric and coordinates.
Only regular points of the second restriction are included. -/
theorem coarea_fixed_regular_level_inverse_spatial_gram
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    {w : M → ℝ≥0∞} (hw : Measurable w) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    let _ : SigmaCompactSpace {x : M // f x = s} :=
      (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
    let gL := regularLevelMetric g hf s hreg
    let R := {x : {x : M // f x = s} |
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) (h ∘ Subtype.val) x ≠ 0}
    Measurable (fun t : ℝ => ∫⁻ x in R ∩ {x | h x.1 = t},
      w x.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram g f h x.1).det)
        ∂riemannianHausdorffMeasure gL n) ∧
    (∫⁻ x in R, w x.1 / ENNReal.ofReal
      (Real.sqrt (g.inner x.1 (gradientFun g f x.1) (gradientFun g f x.1)))
      ∂riemannianVolumeMeasure
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (M := {x : M // f x = s}) gL) =
      ∫⁻ t : ℝ, ∫⁻ x in R ∩ {x | h x.1 = t},
        w x.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram g f h x.1).det)
          ∂riemannianHausdorffMeasure gL n := by
  let _ := regularLevelChartedSpace hf s hreg
  let _ := regularLevelIsManifold hf s hreg
  let _ : SigmaCompactSpace {x : M // f x = s} :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  let gL := regularLevelMetric g hf s hreg
  let hL : {x : M // f x = s} → ℝ := h ∘ Subtype.val
  let A (x : {x : M // f x = s}) :=
    ENNReal.ofReal (Real.sqrt (g.inner x.1 (gradientFun g f x.1) (gradientFun g f x.1)))
  let B (x : {x : M // f x = s}) := ENNReal.ofReal
    (Real.sqrt (gL.inner x (gradientFun gL hL x) (gradientFun gL hL x)))
  have hA0 (x : {x : M // f x = s}) : A x ≠ 0 :=
    (ENNReal.ofReal_pos.mpr
      ((metricGradientNorm_pos_iff_mfderiv_ne_zero g hf x.1).mpr (hreg x.1 x.2))).ne'
  have hquot (x : {x : M // f x = s}) :
      (w x.1 / A x) / B x =
        w x.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram g f h x.1).det) := by
    have hgram := gradient_norm_mul_regularLevel_eq_sqrt_gram g hf hh s hreg x
    rw [← hgram, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    change (w x.1 / A x) / B x = w x.1 / (A x * B x)
    simp only [div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (hA0 x)) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
  have hhsmooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) ∞ hL :=
    hh.comp (contMDiff_regularLevelInclusion hf s hreg)
  have hA : Measurable A :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_metricGradientNorm g hf).comp continuous_subtype_val)).measurable
  have hwL : Measurable (fun x : {x : M // f x = s} => w x.1 / A x) :=
    (hw.comp continuous_subtype_val.measurable).div hA
  obtain ⟨hm, he⟩ := coarea_regular_points_inverse_gradient gL hhsmooth hwL
  have heq :
      (fun t : ℝ => ∫⁻ x in {x | mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) hL x ≠ 0} ∩ {x | hL x = t},
        (w x.1 / A x) / B x ∂riemannianHausdorffMeasure gL n) =
      (fun t : ℝ => ∫⁻ x in {x | mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, ℝ) hL x ≠ 0} ∩ {x | hL x = t},
        w x.1 / ENNReal.ofReal (Real.sqrt (spatialTwoScalarGram g f h x.1).det)
          ∂riemannianHausdorffMeasure gL n) := by
    funext t
    exact lintegral_congr hquot
  exact ⟨heq ▸ hm, he.trans (congrArg (fun F : ℝ → ℝ≥0∞ => ∫⁻ t, F t) heq)⟩

end RicciFlow.Analysis.Manifold.Coarea
