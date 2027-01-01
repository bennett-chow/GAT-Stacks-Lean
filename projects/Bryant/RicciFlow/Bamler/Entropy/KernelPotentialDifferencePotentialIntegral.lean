/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialDifferenceMoments
import RicciFlow.MeasureTheory.Integral.WeightedComparisonConstant

/-! # The actual two-pole eighth potential moment under measure transfer -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Centered eighth moments and actual measure comparison bound the
actual test's eighth moment on a slice. The pole-gap anchor contribution
is retained exactly, and both backward-time upper bounds are explicit. -/
theorem kernelPotentialDifference_pow_eight_integrable_and_le_of_measure_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b t T U LT LU A B C α : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t)
    (htT : t < T) (htU : t < U) (hTb : T ≤ b) (hUb : U ≤ b)
    (hLT : T - t ≤ LT) (hLU : U - t ≤ LU) (hC : 0 ≤ C) (r : ℝ) (p q : M)
    (hmeasure : conjugateKernelMeasure g K T p t ≤ ENNReal.ofReal C •
      (conjugateKernelMeasure g K U q t).withDensity
        (fun x => ENNReal.ofReal (Real.exp (α * kernelPotential g K t U q x)))) :
    let zT := fun x => kernelPotential g K t T p x -
      ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (T - r ^ 2) T p)
    let zU := fun x => kernelPotential g K t U q x -
      ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (U - r ^ 2) U q)
    (∫ x, (zU x) ^ 8 * Real.exp (α * kernelPotential g K t U q x)
      ∂conjugateKernelMeasure g K U q t) ≤ A →
    (∫ x, (zT x) ^ 8 ∂conjugateKernelMeasure g K T p t) ≤ B →
    Integrable (fun x => (kernelPotentialDifference g K T U r p q t x) ^ 8)
      (conjugateKernelMeasure g K T p t) ∧
      (∫ x, (kernelPotentialDifference g K T U r p q t x) ^ 8
        ∂conjugateKernelMeasure g K T p t) ≤
      16384 * (LU ^ 8 * C * A + LT ^ 8 * B + (U - T) ^ 8 *
        ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (U - r ^ 2) U q) ^ 8) := by
  dsimp only
  intro hA hB
  let ν := conjugateKernelMeasure g K T p t
  let μ := conjugateKernelMeasure g K U q t
  let zT := fun x => kernelPotential g K t T p x -
    ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (T - r ^ 2) T p)
  let zU := fun x => kernelPotential g K t U q x -
    ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (U - r ^ 2) U q)
  let Q := (U - T) ^ 8 *
    ((Module.finrank ℝ E : ℝ) / 2 + pointedNashEntropy g K (U - r ^ 2) U q) ^ 8
  let w := fun x => Real.exp (α * kernelPotential g K t U q x)
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate hat htU.le hUb q
  have hfT := (kernelPotential_contMDiff hK hat htT hTb p).continuous
  have hfU := (kernelPotential_contMDiff hK hat htU hUb q).continuous
  have hzT : Continuous zT := hfT.sub continuous_const
  have hzU : Continuous zU := hfU.sub continuous_const
  have hw : Continuous w := Real.continuous_exp.comp (hfU.const_mul α)
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v ν :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : Continuous (kernelPotentialDifference g K T U r p q t) :=
    ((hfU.const_mul (U - t)).sub (hfT.const_mul (T - t))).sub continuous_const
  have hcross := (integrable_and_integral_le_of_le_smul_withDensity hC hw.measurable
    (fun x => (Real.exp_pos _).le) (fun x => by positivity : ∀ x, 0 ≤ (zU x) ^ 8) hmeasure
    ((hw.mul (hzU.pow 8)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).2
  have hcross' : (∫ x, (zU x) ^ 8 ∂ν) ≤ C * A := by
    simp_rw [mul_comm (w _) ((zU _) ^ 8)] at hcross
    exact hcross.trans (mul_le_mul_of_nonneg_left hA hC)
  have hUi : Integrable (fun x => LU ^ 8 * (zU x) ^ 8) ν := (hi (hzU.pow 8)).const_mul _
  have hTi : Integrable (fun x => LT ^ 8 * (zT x) ^ 8) ν := (hi (hzT.pow 8)).const_mul _
  have hsum : Integrable (fun x => LU ^ 8 * (zU x) ^ 8 + LT ^ 8 * (zT x) ^ 8) ν :=
    hUi.add hTi
  have hbound (x : M) : (kernelPotentialDifference g K T U r p q t x) ^ 8 ≤
      16384 * (LU ^ 8 * (zU x) ^ 8 + LT ^ 8 * (zT x) ^ 8 + Q) := by
    have hb := kernelPotentialDifference_pow_eight_le g K T U r p q t x
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_pos.mpr htU).le hLU 8) (by positivity : 0 ≤ (zU x) ^ 8)
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sub_pos.mpr htT).le hLT 8) (by positivity : 0 ≤ (zT x) ^ 8)
    exact hb.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h₁ h₂) le_rfl) (by norm_num))
  have hb := integral_mono (hi (hu.pow 8)) ((hsum.add (integrable_const Q)).const_mul 16384)
    hbound
  change (∫ x, (kernelPotentialDifference g K T U r p q t x) ^ 8 ∂ν) ≤
    (∫ x, 16384 * (LU ^ 8 * (zU x) ^ 8 + LT ^ 8 * (zT x) ^ 8 + Q) ∂ν) at hb
  rw [integral_const_mul, integral_add hsum (integrable_const Q), integral_add hUi hTi,
    integral_const_mul, integral_const_mul, integral_const] at hb
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hb
  refine ⟨hi (hu.pow 8), hb.trans ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hcross' (by positivity : 0 ≤ LU ^ 8)
  have h₂ := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ LT ^ 8)
  change _ ≤ 16384 * (LU ^ 8 * C * A + LT ^ 8 * B + Q)
  nlinarith only [h₁, h₂]

end RicciFlow.Bamler.Entropy
