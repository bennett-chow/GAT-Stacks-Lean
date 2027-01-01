/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineCone
import RicciFlow.Bamler.Structure.Prop17LinkGaussianMass

/-! # Link area from the engine's Gaussian cone mass with one splitting coordinate

For `k = 1` the engine's Gaussian cone density on `N × ℝ × ℝ¹` is
`max r 0 ^ 2 (4πτ)^{-2} e^{-W-(r²+|y|²)/(4τ)}`. If its mass on `{r > 0}` is at most
one, then `area(N) ≤ 4π e^W` (Bamler III, proof of `Prop_reg_codim_4`, lines
6038–6043, one-sided form). This transfers `area_le_of_gaussian_cone_mass` along
`ℝ ≃ EuclideanSpace ℝ (Fin 1)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace RicciFlow.Bamler.Structure

/-- The volume-preserving identification `ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1)`. -/
private def realEuclidOne : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private theorem measurePreserving_realEuclidOne :
    MeasurePreserving realEuclidOne volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm

private theorem norm_sq_realEuclidOne (y : ℝ) : ‖realEuclidOne y‖ ^ 2 = y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [realEuclidOne]

/-- One-sided link area from the `k = 1` engine cone mass. -/
theorem area_le_of_split_cone_mass_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {W τ : ℝ} (hτ : 0 < τ)
    (hmass : (((μ.prod (volume.prod volume)).withDensity
        fun p : X × ℝ × EuclideanSpace ℝ (Fin 1) =>
          ENNReal.ofReal (splitConeDensity 2 1 W τ p.2.1 p.2.2)).restrict
            {p | 0 < p.2.1}) univ ≤ 1) :
    μ univ ≤ ENNReal.ofReal (Real.exp W * (4 * Real.pi)) := by
  set Φ : X × ℝ × ℝ ≃ᵐ X × ℝ × EuclideanSpace ℝ (Fin 1) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl X)
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) realEuclidOne) with hΦ
  have hΦmp : MeasurePreserving Φ (μ.prod (volume.prod volume))
      (μ.prod (volume.prod volume)) :=
    (MeasurePreserving.id μ).prod
      ((MeasurePreserving.id (volume : Measure ℝ)).prod measurePreserving_realEuclidOne)
  set f : X × ℝ × EuclideanSpace ℝ (Fin 1) → ENNReal :=
    fun p => ENNReal.ofReal (splitConeDensity 2 1 W τ p.2.1 p.2.2) with hf
  set T : Set (X × ℝ × EuclideanSpace ℝ (Fin 1)) := {p | 0 < p.2.1} with hT
  have hTm : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have hmass' : ∫⁻ q in T, f q ∂(μ.prod (volume.prod volume)) ≤ 1 := by
    rwa [Measure.restrict_apply_univ, withDensity_apply _ hTm] at hmass
  refine area_le_of_gaussian_cone_mass μ hτ fun R hR => ?_
  calc ∫⁻ p in univ ×ˢ (Ioo (1 / R) R ×ˢ Ioo (-R) R),
        ENNReal.ofReal (gaussianConeDensity W τ p.2.1 p.2.2) ∂(μ.prod (volume.prod volume))
      = ∫⁻ p in univ ×ˢ (Ioo (1 / R) R ×ˢ Ioo (-R) R), f (Φ p)
          ∂(μ.prod (volume.prod volume)) := by
        refine setLIntegral_congr_fun (by measurability) fun p hp => ?_
        have hr : 0 < p.2.1 := lt_trans (by positivity) hp.2.1.1
        change ENNReal.ofReal _ =
          ENNReal.ofReal (splitConeDensity 2 1 W τ p.2.1 (realEuclidOne p.2.2))
        congr 1
        rw [splitConeDensity, max_eq_left hr.le, norm_sq_realEuclidOne, gaussianConeDensity]
        ring
    _ ≤ ∫⁻ p in Φ ⁻¹' T, f (Φ p) ∂(μ.prod (volume.prod volume)) := by
        refine lintegral_mono_set fun p hp => ?_
        change 0 < p.2.1
        exact lt_trans (by positivity) hp.2.1.1
    _ = ∫⁻ q in T, f q ∂(μ.prod (volume.prod volume)) :=
        hΦmp.setLIntegral_comp_preimage_emb Φ.measurableEmbedding f T
    _ ≤ 1 := hmass'

end RicciFlow.Bamler.Structure
