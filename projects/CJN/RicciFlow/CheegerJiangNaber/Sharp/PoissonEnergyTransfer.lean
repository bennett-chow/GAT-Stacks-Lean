/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.Perturbation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Transfer full shifted energy from an input potential and its actual error. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Integral.Measure Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual output energy on an inner region is controlled by input energy
on the working domain and full unshifted energy of the actual difference. -/
theorem integral_sharpPoissonEnergy_le_input_add_error (g : SmoothRiemannianMetric I M)
    {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2))
    {f h : M → ℝ} {U A : Set M} (hU : IsOpen U) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hfi : IntegrableOn (sharpPoissonEnergy g n δ f) U (riemannianVolumeMeasure I M g))
    (hhi : IntegrableOn (sharpPoissonEnergy g n δ h) A (riemannianVolumeMeasure I M g))
    (hwi : IntegrableOn (sharpScalarEnergy g n δ (fun x => h x - f x)) A
      (riemannianVolumeMeasure I M g)) :
    (∫ x in A, sharpPoissonEnergy g n δ h x ∂riemannianVolumeMeasure I M g) ≤
      2 * (∫ x in U, sharpPoissonEnergy g n δ f x ∂riemannianVolumeMeasure I M g) +
      2 * (∫ x in A, sharpScalarEnergy g n δ (fun y => h y - f y) x
        ∂riemannianVolumeMeasure I M g) := by
  have hfA := hfi.mono_set hAU
  have hp : ∀ x ∈ A, sharpPoissonEnergy g n δ h x ≤
      2 * sharpPoissonEnergy g n δ f x +
        2 * sharpScalarEnergy g n δ (fun y => h y - f y) x := by
    intro x hx
    have hb := sharpPoissonEnergy_add_le_young g hn δ hRic (by norm_num : (0 : ℝ) < 1)
      hU hf (hh.sub hf) (hAU hx)
    simpa only [add_sub_cancel, inv_one, one_add_one_eq_two] using hb
  have hb := setIntegral_mono_on hhi ((hfA.const_mul 2).add (hwi.const_mul 2)) hA hp
  simp only [Pi.add_apply] at hb
  rw [integral_add (hfA.const_mul 2) (hwi.const_mul 2), integral_const_mul,
    integral_const_mul] at hb
  have hm := setIntegral_mono_set hfi
    (Eventually.of_forall (sharpPoissonEnergy_nonneg g hn δ hRic f)) (Eventually.of_forall hAU)
  linarith only [hb, hm]

end CheegerJiangNaber
