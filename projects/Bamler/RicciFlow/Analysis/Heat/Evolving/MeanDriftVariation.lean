/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.MeanVariation

/-! # Variation of actual conjugate means after subtracting a constant drift -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual heat residual with any signed constant drift controls the
corresponding difference of actual means, including both closed band faces. -/
theorem abs_conjugate_integral_sub_add_drift_le_heat_residual
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T v w c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : v ∈ Icc s d) (hw : w ∈ Icc s d) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    |(∫ x, u v x ∂ν v) - (∫ x, u w x ∂ν w) + c * (v - w)| ≤
      ∫ t in s..d, ∫ x,
        |derivWithin (fun r => u r x) (Icc s d) t -
          laplacian (LeviCivita (g t)) (g t) (u t) x + c| ∂ν t := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  have hsd : s ≤ d := hv.1.trans hv.2
  rcases hsd.eq_or_lt with he | hsd'
  · subst d
    have hv' : v = s := le_antisymm hv.2 hv.1
    have hw' : w = s := le_antisymm hw.2 hw.1
    simp only [hv', hw', sub_self, mul_zero, add_zero, abs_zero,
      intervalIntegral.integral_same, le_refl]
  let f := fun t x => u t x - c * (T - t)
  have hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ) :=
    hu.sub (contMDiffOn_const.mul (contMDiffOn_const.sub contMDiffOn_fst))
  have hus (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hres (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      derivWithin (fun r => f r x) (Icc s d) t -
          laplacian (LeviCivita (g t)) (g t) (f t) x =
        derivWithin (fun r => u r x) (Icc s d) t -
          laplacian (LeviCivita (g t)) (g t) (u t) x + c := by
    have hut : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r => u r x) (Icc s d) :=
      hu.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun r hr => ⟨hr, mem_univ x⟩)
    have hdu := (hut.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt
    have hdf := (hdu.sub (((hasDerivWithinAt_id t (Icc s d)).const_sub T).const_mul c)).derivWithin
      ((uniqueDiffOn_Icc hsd') t ht)
    change derivWithin (fun r => f r x) (Icc s d) t = _ at hdf
    rw [hdf]
    change _ - laplacian (LeviCivita (g t)) (g t) (fun z => u t z - c * (T - t)) x = _
    rw [laplacian_sub_const _ _ _ ((hus t ht).mdifferentiable (by simp))]
    ring
  have hmean (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, f t x ∂ν t) = (∫ x, u t x ∂ν t) - c * (T - t) := by
    let := hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hi : Integrable (u t) (ν t) :=
      (hus t ht).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ x, u t x - c * (T - t) ∂ν t) = _
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  have hh := abs_conjugate_integral_sub_le_heat_residual hK hg has hdT hTb p f hf hv hw
  change |(∫ x, f v x ∂ν v) - (∫ x, f w x ∂ν w)| ≤ _ at hh
  rw [hmean v hv, hmean w hw] at hh
  have he : (∫ x, u v x ∂ν v) - c * (T - v) -
      ((∫ x, u w x ∂ν w) - c * (T - w)) =
      (∫ x, u v x ∂ν v) - (∫ x, u w x ∂ν w) + c * (v - w) := by ring
  rw [he] at hh
  refine hh.trans_eq ?_
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc s d := by simpa only [uIcc_of_le hsd'.le] using ht
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => congrArg abs (hres t ht' x)))

end RicciFlow.Analysis.Heat.Evolving
