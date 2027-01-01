/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RiemannianChartIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-! # Complex coordinate integration against the original Riemannian volume -/

public section
noncomputable section
open Bundle MeasureTheory Set TauCeti
open scoped Manifold ENNReal ContDiff
namespace Smoothability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun x : M => TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- The actual density-weighted complex coordinate function is integrable, and
its integral equals the original Riemannian integral with the same normalization. -/
theorem integrableOn_and_setIntegral_riemannianVolume_chart_complex (a : M) {t : Set M}
    (ht : MeasurableSet t) (hs : t ⊆ (chartAt H a).source)
    (φ : M → ℂ) (hφ : Continuous φ) (hfi : IntegrableOn φ t (riemannianVolume I M)) :
    IntegrableOn
      (fun y => (chartVolumeDensity (I := I) a ((extChartAt I a).symm y) : ℂ) *
        φ ((extChartAt I a).symm y))
      ((extChartAt I a) '' t) (Module.finBasis ℝ F).addHaar ∧
      (∫ x in t, φ x ∂riemannianVolume I M) =
        ∫ y in (extChartAt I a) '' t,
          (chartVolumeDensity (I := I) a ((extChartAt I a).symm y) : ℂ) *
            φ ((extChartAt I a).symm y) ∂(Module.finBasis ℝ F).addHaar := by
  let χ := extChartAt I a
  let δ := fun y => chartVolumeDensity (I := I) a (χ.symm y)
  let w := fun y => (δ y : ℂ) * φ (χ.symm y)
  have hsχ : t ⊆ χ.source := by
    change t ⊆ (extChartAt I a).source
    simpa only [extChartAt_source] using hs
  have himage : MeasurableSet (χ '' t) := ht.image_extChartAt a hsχ
  have hsubset : χ '' t ⊆ χ.target := image_subset_iff.mpr (χ.mapsTo.mono_left hsχ)
  have hδ : ContinuousOn δ χ.target := by
    let _ : IsManifold I (0 + 1) M := by
      simpa using (inferInstance : IsManifold I 1 M)
    let _ : IsContMDiffRiemannianBundle I 0 F (fun x : M => TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    apply (contMDiffOn_chartVolumeDensity (I := I) (n := 0) a).continuousOn.comp
      (continuousOn_extChartAt_symm a)
    intro y hy
    have hm := χ.symm.map_source hy
    change (extChartAt I a).symm y ∈ (extChartAt I a).source at hm
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hm
  have hw : ContinuousOn w (χ '' t) :=
    ((Complex.continuous_ofReal.comp_continuousOn hδ).mul
      (hφ.comp_continuousOn (continuousOn_extChartAt_symm a))).mono hsubset
  have hlin (g : M → ℝ) :
      (∫⁻ y in χ '' t, ENNReal.ofReal (δ y * g (χ.symm y))
        ∂(Module.finBasis ℝ F).addHaar) =
      ∫⁻ x in t, ENNReal.ofReal (g x) ∂riemannianVolume I M := by
    have h := setLIntegral_riemannianVolume_of_subset (I := I) hs ht
      (fun x => ENNReal.ofReal (g x))
    have he (y) : ENNReal.ofReal (δ y * g (χ.symm y)) =
        ENNReal.ofReal (δ y) * ENNReal.ofReal (g (χ.symm y)) :=
      ENNReal.ofReal_mul (chartVolumeDensity_nonneg (I := I) a (χ.symm y))
    exact (lintegral_congr he).trans h.symm
  have hwi : IntegrableOn w (χ '' t) (Module.finBasis ℝ F).addHaar := by
    refine ⟨hw.aestronglyMeasurable himage, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hn (y) : ‖w y‖ = δ y * ‖φ (χ.symm y)‖ := by
      change ‖(δ y : ℂ) * φ (χ.symm y)‖ = _
      rw [norm_mul,
        Complex.norm_of_nonneg (chartVolumeDensity_nonneg (I := I) a (χ.symm y))]
    simp only [hn]
    rw [hlin (fun x => ‖φ x‖)]
    exact (hasFiniteIntegral_iff_norm φ).mp hfi.hasFiniteIntegral
  refine ⟨hwi, ?_⟩
  change (∫ x in t, φ x ∂riemannianVolume I M) =
    ∫ y in χ '' t, w y ∂(Module.finBasis ℝ F).addHaar
  apply Complex.ext
  · change RCLike.re (∫ x in t, φ x ∂riemannianVolume I M) =
      RCLike.re (∫ y in χ '' t, w y ∂(Module.finBasis ℝ F).addHaar)
    rw [← integral_re hfi, ← integral_re hwi]
    change (∫ x in t, (φ x).re ∂riemannianVolume I M) =
      ∫ y in χ '' t, (w y).re ∂(Module.finBasis ℝ F).addHaar
    have hr := setIntegral_riemannianVolume_chart_of_continuous a ht hs
      (fun x => (φ x).re) (Complex.continuous_re.comp hφ) hfi.re
    simpa only [w, δ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hr
  · change RCLike.im (∫ x in t, φ x ∂riemannianVolume I M) =
      RCLike.im (∫ y in χ '' t, w y ∂(Module.finBasis ℝ F).addHaar)
    rw [← integral_im hfi, ← integral_im hwi]
    change (∫ x in t, (φ x).im ∂riemannianVolume I M) =
      ∫ y in χ '' t, (w y).im ∂(Module.finBasis ℝ F).addHaar
    have hi := setIntegral_riemannianVolume_chart_of_continuous a ht hs
      (fun x => (φ x).im) (Complex.continuous_im.comp hφ) hfi.im
    simpa only [w, δ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using hi

end Smoothability
