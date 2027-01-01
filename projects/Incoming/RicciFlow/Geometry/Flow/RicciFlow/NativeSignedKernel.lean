/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import RicciFlow.Geometry.Flow.RicciFlow.NativeRadialTrace

/-! # Smooth kernels against an integrable signed observable -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.PDE.RicciFlow

/-- All derivatives fall on the kernel. The scalar input is
only integrable on the compact set. -/
def nativeSignedKernelContract : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) (K : Set Y) (U : Set X) (f : Y → ℝ) (G : X × Y → ℝ),
    IsCompact K → IsOpen U → IntegrableOn f K μ →
    ContDiffOn ℝ ∞ G (U ×ˢ univ) →
    (∀ x ∈ U, IntegrableOn (fun y => f y * G (x, y)) K μ) ∧
    ContDiffOn ℝ ∞ (fun x => ∫ y in K, f y * G (x, y) ∂μ) U

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem kernel_positive {K : Set Y} {U : Set X} {f : Y → ℝ} {G : X × Y → ℝ}
    {μ : Measure Y} (hK : IsCompact K) (hU : IsOpen U) (hi : IntegrableOn f K μ)
    (hg : ContDiffOn ℝ ∞ G (U ×ˢ univ)) :
    (∀ x ∈ U, IntegrableOn (fun y => max (f y) 0 * G (x, y)) K μ) ∧
    ContDiffOn ℝ ∞ (fun x => ∫ y in K, max (f y) 0 * G (x, y) ∂μ) U := by
  let ν : Measure K := μ.comap Subtype.val
  let d := fun y : K => ENNReal.ofReal (f y)
  let σ := ν.withDensity d
  have hf : Integrable (fun y : K => f y) ν :=
    (integrableOn_iff_comap_subtypeVal hK.measurableSet).mp hi
  have hσ : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hf.2
  have hd : AEMeasurable d ν := hf.aemeasurable.ennreal_ofReal
  have ht : ∀ᵐ y ∂ν, d y < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  constructor
  · intro x hx
    have hcomp : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hgc : Continuous (fun y : K => G (x, y)) :=
      hg.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        (fun _ => ⟨hx, mem_univ _⟩)
    have hj : Integrable (fun y : K => G (x, y)) σ :=
      hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply (integrableOn_iff_comap_subtypeVal hK.measurableSet).mpr
    exact (integrable_withDensity_iff_integrable_smul₀' hd ht).mp hj
  · have hh := contDiffOn_integral_subtype_of_isCompact ⊤ hK σ hU
      (hU.prod isOpen_univ) (prod_mono_right (subset_univ K)) hg
    apply hh.congr
    intro x _
    rw [← integral_subtype_comap hK.measurableSet]
    exact (integral_withDensity_eq_integral_toReal_smul₀ hd ht (fun y : K => G (x, y))).symm

/-- Put the two signs of f into finite measures on the same
compact subtype. Subtract the actual integrals on that carrier. -/
theorem native_signed_kernel : nativeSignedKernelContract := by
  intro X Y _ _ _ _ _ _ μ K U f G hK hU hi hg
  obtain ⟨hp, hcp⟩ := kernel_positive hK hU hi hg
  obtain ⟨hn, hcn⟩ := kernel_positive hK hU hi.neg hg
  have he (x : X) : (fun y => f y * G (x, y)) =
      (fun y => max (f y) 0 * G (x, y)) - (fun y => max ((-f) y) 0 * G (x, y)) := by
    funext y
    rw [Pi.sub_apply, Pi.neg_apply, ← sub_mul]
    rcases le_total 0 (f y) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  constructor
  · intro x hx
    rw [he]
    exact (hp x hx).sub (hn x hx)
  · apply (hcp.sub hcn).congr
    intro x hx
    rw [he]
    exact integral_sub (hp x hx) (hn x hx)

end DifferentialGeometry.PDE.RicciFlow
end
