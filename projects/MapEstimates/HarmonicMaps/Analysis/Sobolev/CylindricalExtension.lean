/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivativeProduct
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.LinearEquiv
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# Constant axial Sobolev extension

Construct the actual scalar Sobolev witness on a finite cylinder, with zero
axial derivative and the original spatial gradient. The stored differential
and energy identities hold pointwise for this witness. A common axial test
identity serves both the scalar Sobolev and energy-stress arguments.

Source: Chow--Jiang--Naber, Chapter 1, `ex:cone_projection2`, complete working
book V125. The cylinder consumer uses the three-dimensional normalization cone.
`CylindricalStationarity` proves stationarity of the same extension witnesses.
-/

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal ContDiff
noncomputable section

namespace DeGiorgi

/-- A locally integrable spatial coefficient pairs to zero with an axial
compact-test derivative on the product source. Both scalar Sobolev extension
and its energy-stress identity use this common Fubini argument. -/
theorem integral_axial_fderiv_eq_zero_of_locallyIntegrable {d : ℕ} {a b : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LocallyIntegrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.2)
      ((volume.restrict (Ioo a b)).prod (volume.restrict Ω)))
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
    (∫ p, f p.2 * fderiv ℝ φ p (1, 0)
      ∂(volume.restrict (Ioo a b)).prod (volume.restrict Ω)) = 0 := by
  have hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      f p.2 * fderiv ℝ φ p (1, 0))
      ((volume.restrict (Ioo a b)).prod (volume.restrict Ω)) :=
    hf.integrable_smul_right_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) (1, 0))
  rw [integral_prod_symm _ hint]
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun z => by
    change (∫ t in Ioo a b, f z * fderiv ℝ φ (t, z) (1, 0)) = (0 : ℝ)
    let ψ : ℝ → ℝ := fun t => φ (t, z)
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hsupport : tsupport ψ ⊆ Prod.fst '' tsupport φ := by
      intro t ht
      exact ⟨(t, z), tsupport_comp_subset_preimage
        (f := fun s : ℝ => (s, z)) φ (by fun_prop) ht, rfl⟩
    have hψc : HasCompactSupport ψ :=
      IsCompact.of_isClosed_subset (hφc.image continuous_fst)
        (isClosed_tsupport _) hsupport
    have hψs : tsupport ψ ⊆ Ioo a b := by
      intro t ht
      exact (hφs (tsupport_comp_subset_preimage
        (f := fun s : ℝ => (s, z)) φ (by fun_prop) ht)).1
    have hd (t : ℝ) : fderiv ℝ ψ t 1 = fderiv ℝ φ (t, z) (1, 0) := by
      have hpair : HasFDerivAt (fun s : ℝ => (s, z))
          ((ContinuousLinearMap.id ℝ ℝ).prod
            (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d))) t :=
        (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) z t)
      have houter : HasFDerivAt φ (fderiv ℝ φ (t, z)) (t, z) :=
        (hφ.differentiable (by simp) (t, z)).hasFDerivAt
      have h : HasFDerivAt ψ
          ((fderiv ℝ φ (t, z)).comp
            ((ContinuousLinearMap.id ℝ ℝ).prod
              (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)))) t :=
        houter.comp t hpair
      exact congrArg (fun L => L 1) h.fderiv
    have hderiv : (∫ t in Ioo a b, fderiv ℝ ψ t 1) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
        rw [fderiv_of_notMem_tsupport ℝ (fun hmem => ht (hψs hmem)), zero_apply])]
      have hzero : Integrable (fun _ : ℝ => (0 : ℝ)) volume := integrable_zero ℝ ℝ volume
      have hc : Continuous (fun t : ℝ => fderiv ℝ ψ t 1) :=
        (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hdint : Integrable (fun t : ℝ => fderiv ℝ ψ t 1) volume :=
        hc.integrable_of_hasCompactSupport (hψc.fderiv_apply (𝕜 := ℝ) 1)
      have hψint : Integrable ψ volume :=
        hψ.continuous.integrable_of_hasCompactSupport hψc
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := volume) (f := fun _ : ℝ => (1 : ℝ)) (g := ψ) (v := (1 : ℝ))
        (by simpa only [fderiv_const_apply, zero_apply, zero_mul] using hzero)
        (by simpa only [one_mul] using hdint)
        (by simpa only [one_mul] using hψint)
        (fun _ _ => differentiableAt_const _)
        (fun t _ => hψ.differentiable (by simp) t)
      simpa only [fderiv_const_apply, zero_apply, zero_mul, one_mul,
        integral_zero, neg_zero] using h
    simp_rw [← hd]
    rw [integral_const_mul, hderiv, mul_zero]

private theorem integral_axial_test_eq_zero {d : ℕ} {a b : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
    (∫ p, f p.2 * fderiv ℝ φ p (1, 0)
      ∂(volume.restrict (Ioo a b)).prod (volume.restrict Ω)) = 0 := by
  exact integral_axial_fderiv_eq_zero_of_locallyIntegrable
    ((hf.comp_snd (volume.restrict (Ioo a b))).locallyIntegrable (by norm_num))
    φ hφ hφc hφs

/-- Extend a scalar `H¹` witness constantly in one additional coordinate. The
chosen gradient has leading coordinate zero and retains every original component. -/
def MemW1pWitness.constantAxialExtension {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemW1pWitness 2 f Ω) (a b : ℝ) :
    MemW1pWitness 2
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
        f (EuclideanSpace.finSuccEquivProd d x).2)
      ((EuclideanSpace.finSuccEquivProd d) ⁻¹' (Ioo a b ×ˢ Ω)) := by
  let e := EuclideanSpace.finSuccEquivProd d
  let ν := (volume.restrict (Ioo a b)).prod (volume.restrict Ω)
  have hν : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
      (Ioo a b ×ˢ Ω) = ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have he : MeasurePreserving e
      (volume.restrict (e ⁻¹' (Ioo a b ×ˢ Ω))) ν := by
    have h := (EuclideanSpace.measurePreserving_finSuccEquivProd d).restrict_preimage_emb
      e.toHomeomorph.measurableEmbedding (Ioo a b ×ˢ Ω)
    simpa only [hν] using h
  refine
    { memLp := (hf.memLp.comp_snd (volume.restrict (Ioo a b))).comp_measurePreserving he
      weakGrad := fun x => WithLp.toLp 2
        (Fin.cases 0 (fun i => hf.weakGrad (e x).2 i))
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [PiLp.toLp_apply, Fin.cases_zero] using
        (MemLp.zero' (μ := volume.restrict (e ⁻¹' (Ioo a b ×ˢ Ω))) (p := 2))
    · simpa only [PiLp.toLp_apply, Fin.cases_succ, Function.comp_def] using
        ((hf.weakGrad_component_memLp j).comp_snd
          (volume.restrict (Ioo a b))).comp_measurePreserving he
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change HasWeakPartialDeriv 0 (fun _ => 0)
        ((fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.2) ∘ e) _
      apply hasWeakPartialDeriv_comp_continuousLinearEquiv e
          (EuclideanSpace.measurePreserving_finSuccEquivProd d) 0
          (u := fun p => f p.2) (v := fun _ => 0)
      intro φ hφ hφc hφs
      rw [EuclideanSpace.finSuccEquivProd_single_zero, hν]
      simpa only [zero_mul, integral_zero, neg_zero] using
        integral_axial_test_eq_zero hf.memLp φ hφ hφc hφs
    · change HasWeakPartialDeriv j.succ
        ((fun p : ℝ × EuclideanSpace ℝ (Fin d) => hf.weakGrad p.2 j) ∘ e)
        ((fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.2) ∘ e) _
      apply hasWeakPartialDeriv_comp_continuousLinearEquiv e
          (EuclideanSpace.measurePreserving_finSuccEquivProd d) j.succ
      intro φ hφ hφc hφs
      rw [EuclideanSpace.finSuccEquivProd_single_succ, hν]
      apply integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
          ((hf.memLp.comp_snd (volume.restrict (Ioo a b))).locallyIntegrable
            (by norm_num))
          (((hf.weakGrad_component_memLp j).comp_snd
            (volume.restrict (Ioo a b))).locallyIntegrable (by norm_num)) j
          (Eventually.of_forall fun _ => hf.isWeakGrad j) φ hφ hφc
      exact hφs.trans (Set.prod_mono (subset_univ _) Subset.rfl)

/-- The extension's stored gradient, before any a.e. identification. -/
theorem MemW1pWitness.constantAxialExtension_weakGrad {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemW1pWitness 2 f Ω) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (hf.constantAxialExtension a b).weakGrad x =
      WithLp.toLp 2 (Fin.cases 0 (fun i =>
        hf.weakGrad (EuclideanSpace.finSuccEquivProd d x).2 i)) := rfl

/-- The new axial column vanishes for every point, for the chosen witness. -/
theorem weakGradientColumn_constantAxialExtension_zero {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    weakGradientColumn (fun j => (hu j).constantAxialExtension a b) x 0 = 0 := by
  ext j
  rfl

/-- The spatial columns are exactly those of the original witness. -/
theorem weakGradientColumn_constantAxialExtension_succ {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    weakGradientColumn (fun j => (hu j).constantAxialExtension a b) x i.succ =
      weakGradientColumn hu (EuclideanSpace.finSuccEquivProd d x).2 i := rfl

/-- Constant axial extension preserves the actual energy density pointwise. -/
theorem weakEnergyDensity_constantAxialExtension {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    weakEnergyDensity (fun j => (hu j).constantAxialExtension a b) x =
      weakEnergyDensity hu (EuclideanSpace.finSuccEquivProd d x).2 := by
  simp only [weakEnergyDensity, Fin.sum_univ_succ,
    weakGradientColumn_constantAxialExtension_zero,
    weakGradientColumn_constantAxialExtension_succ, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add]

/-- The actual differential discards only the added axial component. -/
theorem weakDifferential_constantAxialExtension {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a b : ℝ)
    (x v : EuclideanSpace ℝ (Fin (d + 1))) :
    weakDifferential (fun j => (hu j).constantAxialExtension a b) x v =
      weakDifferential hu (EuclideanSpace.finSuccEquivProd d x).2
        (EuclideanSpace.finSuccEquivProd d v).2 := by
  rw [weakDifferential_apply, Fin.sum_univ_succ, weakDifferential_apply]
  simp only [weakGradientColumn_constantAxialExtension_zero,
    weakGradientColumn_constantAxialExtension_succ, smul_zero, zero_add]
  rfl

end DeGiorgi

end
