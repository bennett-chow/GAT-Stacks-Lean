/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CylindricalExtension
import HarmonicMaps.Analysis.Sobolev.DomainStationarity

/-!
# Domain stationarity under constant axial extension

A domain-stationary Sobolev map remains domain-stationary on a finite cylinder.
The actual stored differential gives zero mixed stress blocks, the original
spatial stress, and the base energy in the axial diagonal. Fubini and compact
test support give axial cancellation and the original spatial stationarity.
The energy coefficient is L¹; its axial test identity shares the scalar
Sobolev extension's local-integrability argument.

Source: Chow--Jiang--Naber, Chapter 1, `ex:cone_projection2`, working book V125.
The conclusion preserves the actual extension witnesses. It does not assert
energy minimization or quantitative-stratum membership.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace DeGiorgi

/-- An integrable spatial coefficient pairs to zero with an axial derivative
of a compactly supported smooth test on a finite cylinder. -/
theorem integral_axial_fderiv_eq_zero_of_integrableOn {d : ℕ} {a b : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f Ω)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
    (∫ p, f p.2 * fderiv ℝ φ p (1, 0)
      ∂(volume.restrict (Ioo a b)).prod (volume.restrict Ω)) = 0 := by
  have hflift := (memLp_one_iff_integrable.mpr hf).comp_snd
    (volume.restrict (Ioo a b))
  exact integral_axial_fderiv_eq_zero_of_locallyIntegrable
    (hflift.locallyIntegrable (by norm_num)) φ hφ hφc hφs

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem cylindrical_stress_zero_zero
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    weakStressEnergy (fun j => (hu j).constantAxialExtension a b) x 0 0 =
      weakEnergyDensity hu (EuclideanSpace.finSuccEquivProd d x).2 := by
  simp only [weakStressEnergy, ite_true, weakEnergyDensity_constantAxialExtension,
    weakGradientColumn_constantAxialExtension_zero, inner_zero_left, mul_zero, sub_zero]

private theorem cylindrical_stress_zero_succ
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    weakStressEnergy (fun j => (hu j).constantAxialExtension a b) x 0 i.succ = 0 := by
  simp [weakStressEnergy, Ne.symm (Fin.succ_ne_zero i),
    weakGradientColumn_constantAxialExtension_zero]

private theorem cylindrical_stress_succ_zero
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    weakStressEnergy (fun j => (hu j).constantAxialExtension a b) x i.succ 0 = 0 := by
  rw [weakStressEnergy_symm]
  exact cylindrical_stress_zero_succ hu a b x i

private theorem cylindrical_stress_succ_succ
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i j : Fin d) :
    weakStressEnergy (fun l => (hu l).constantAxialExtension a b) x i.succ j.succ =
      weakStressEnergy hu (EuclideanSpace.finSuccEquivProd d x).2 i j := by
  simp only [weakStressEnergy, Fin.succ_inj, weakEnergyDensity_constantAxialExtension,
    weakGradientColumn_constantAxialExtension_succ]

/-- The actual base stress pairing vanishes on a cylinder, including the
additional axial energy term. This is the product-coordinate form of domain
stationarity, derived from the same base Sobolev witnesses. -/
theorem IsDomainStationary.integral_cylindrical_stress_eq_zero
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (hstat : IsDomainStationary hu) (a b : ℝ)
    (X : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d))
    (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    (hXs : tsupport X ⊆ Ioo a b ×ˢ Ω) :
    (∫ p, weakEnergyDensity hu p.2 * (fderiv ℝ X p (1, 0)).1 +
      ∑ i : Fin d, ∑ j : Fin d, weakStressEnergy hu p.2 i j *
        (fderiv ℝ X p (0, EuclideanSpace.single i 1)).2 j
      ∂(volume.restrict (Ioo a b)).prod (volume.restrict Ω)) = 0 := by
  let ν := (volume.restrict (Ioo a b)).prod (volume.restrict Ω)
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => (X p).1
  let Y : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p => (X p).2
  have hφ : ContDiff ℝ ∞ φ := contDiff_fst.comp hX
  have hφc : HasCompactSupport φ := hXc.comp_left (g := Prod.fst) rfl
  have hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω :=
    (tsupport_comp_subset (g := Prod.fst) rfl X).trans hXs
  have hY : ContDiff ℝ ∞ Y := contDiff_snd.comp hX
  have hYc : HasCompactSupport Y := hXc.comp_left (g := Prod.snd) rfl
  have hYs : tsupport Y ⊆ Ioo a b ×ˢ Ω :=
    (tsupport_comp_subset (g := Prod.snd) rfl X).trans hXs
  have hint (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : IntegrableOn f Ω)
      (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hg : Continuous g)
      (hgc : HasCompactSupport g) :
      Integrable (fun p => f p.2 * g p) ν := by
    have hflift := (memLp_one_iff_integrable.mpr hf).comp_snd
      (volume.restrict (Ioo a b))
    exact (hflift.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      hg hgc
  have hax (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ φ p (1, 0) = (fderiv ℝ X p (1, 0)).1 := by
    have hinner : HasFDerivAt X (fderiv ℝ X p) p :=
      (hX.differentiable (by simp) p).hasFDerivAt
    have h : HasFDerivAt φ
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
          (fderiv ℝ X p)) p :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp p hinner
    exact congrArg (fun L => L (1, 0)) h.fderiv
  have hA : Integrable
      (fun p => weakEnergyDensity hu p.2 * (fderiv ℝ X p (1, 0)).1) ν :=
    hint _ (integrable_weakEnergyDensity hu) _
      (continuous_fst.comp ((hX.continuous_fderiv (by simp)).clm_apply continuous_const))
      ((hXc.fderiv_apply (𝕜 := ℝ) (1, 0)).comp_left (g := Prod.fst) rfl)
  have hSij (i j : Fin d) : Integrable
      (fun p => weakStressEnergy hu p.2 i j *
        (fderiv ℝ X p (0, EuclideanSpace.single i 1)).2 j) ν :=
    hint _ (integrable_weakStressEnergy hu i j) _
      ((EuclideanSpace.proj j).continuous.comp
        (continuous_snd.comp
          ((hX.continuous_fderiv (by simp)).clm_apply continuous_const)))
      ((hXc.fderiv_apply (𝕜 := ℝ) (0, EuclideanSpace.single i 1)).comp_left
        (g := fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.2 j) rfl)
  have hS : Integrable (fun p => ∑ i : Fin d, ∑ j : Fin d,
      weakStressEnergy hu p.2 i j *
        (fderiv ℝ X p (0, EuclideanSpace.single i 1)).2 j) ν :=
    integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hSij i j))
  have hAzero : (∫ p, weakEnergyDensity hu p.2 *
      (fderiv ℝ X p (1, 0)).1 ∂ν) = 0 := by
    simpa only [hax] using integral_axial_fderiv_eq_zero_of_integrableOn
      (integrable_weakEnergyDensity hu) φ hφ hφc hφs
  change (∫ p, weakEnergyDensity hu p.2 * (fderiv ℝ X p (1, 0)).1 +
    ∑ i : Fin d, ∑ j : Fin d, weakStressEnergy hu p.2 i j *
      (fderiv ℝ X p (0, EuclideanSpace.single i 1)).2 j ∂ν) = 0
  rw [integral_add hA hS, hAzero, zero_add, integral_prod _ hS]
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun t => by
    change (∫ z in Ω, ∑ i : Fin d, ∑ j : Fin d,
      weakStressEnergy hu z i j *
        (fderiv ℝ X (t, z) (0, EuclideanSpace.single i 1)).2 j) = (0 : ℝ)
    let Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z => Y (t, z)
    have hZ : ContDiff ℝ ∞ Z := hY.comp (contDiff_const.prodMk contDiff_id)
    have hsupport : tsupport Z ⊆ Prod.snd '' tsupport Y := by
      intro z hz
      exact ⟨(t, z), tsupport_comp_subset_preimage
        (f := fun w : EuclideanSpace ℝ (Fin d) => (t, w)) Y (by fun_prop) hz, rfl⟩
    have hZc : HasCompactSupport Z :=
      IsCompact.of_isClosed_subset (hYc.image continuous_snd)
        (isClosed_tsupport _) hsupport
    have hZs : tsupport Z ⊆ Ω := by
      intro z hz
      exact (hYs (tsupport_comp_subset_preimage
        (f := fun w : EuclideanSpace ℝ (Fin d) => (t, w)) Y (by fun_prop) hz)).2
    have hderiv (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
        (fderiv ℝ Z z (EuclideanSpace.single i 1)) j =
          (fderiv ℝ X (t, z) (0, EuclideanSpace.single i 1)).2 j := by
      have hpair : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => (t, w))
          ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) z :=
        (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
      have hinner : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => X (t, w))
          ((fderiv ℝ X (t, z)).comp
            ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))))) z :=
        (hX.differentiable (by simp) (t, z)).hasFDerivAt.comp z hpair
      have h := (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp
        z hinner
      exact congrArg (fun L => (L (EuclideanSpace.single i 1)) j) h.fderiv
    simpa only [hderiv] using hstat Z hZ hZc hZs

/-- A stationary Sobolev map remains stationary after constant extension along
one finite axial interval. The conclusion uses the actual extension witnesses. -/
theorem IsDomainStationary.constantAxialExtension
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (hstat : IsDomainStationary hu) (a b : ℝ) :
    IsDomainStationary (fun j => (hu j).constantAxialExtension a b) := by
  intro X hX hXc hXs
  let e := EuclideanSpace.finSuccEquivProd d
  let ν := (volume.restrict (Ioo a b)).prod (volume.restrict Ω)
  let Y : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) :=
    e ∘ X ∘ e.symm
  have hY : ContDiff ℝ ∞ Y := e.contDiff.comp (hX.comp e.symm.contDiff)
  have hYc : HasCompactSupport Y :=
    (hXc.comp_homeomorph e.symm.toHomeomorph).comp_left (g := e) e.map_zero
  have hYs : tsupport Y ⊆ Ioo a b ×ˢ Ω := by
    intro p hp
    have hmem : e.symm p ∈ tsupport X :=
      tsupport_comp_subset_preimage (f := e.symm) X e.symm.continuous
        (tsupport_comp_subset (g := e) e.map_zero (X ∘ e.symm) hp)
    have h := hXs hmem
    change e (e.symm p) ∈ Ioo a b ×ˢ Ω at h
    simpa only [e.apply_symm_apply] using h
  have hd (x v : EuclideanSpace ℝ (Fin (d + 1))) :
      fderiv ℝ Y (e x) (e v) = e (fderiv ℝ X x v) := by
    change fderiv ℝ (e ∘ (X ∘ e.symm)) (e x) (e v) = _
    rw [fderiv_comp _ e.differentiableAt
      ((hX.differentiable (by simp) _).comp _ e.symm.differentiableAt)]
    rw [fderiv_comp _ (hX.differentiable (by simp) _) e.symm.differentiableAt]
    rw [e.hasFDerivAt.fderiv, e.symm.hasFDerivAt.fderiv]
    simp
  have hd0 (x : EuclideanSpace ℝ (Fin (d + 1))) :
      (fderiv ℝ Y (e x) (1, 0)).1 =
        (fderiv ℝ X x (EuclideanSpace.single 0 1)) 0 := by
    have h := congrArg Prod.fst (hd x (EuclideanSpace.single 0 1))
    rw [show e (EuclideanSpace.single 0 1) = (1, 0) from
      EuclideanSpace.finSuccEquivProd_single_zero d] at h
    exact h
  have hds (x : EuclideanSpace ℝ (Fin (d + 1))) (i j : Fin d) :
      (fderiv ℝ Y (e x) (0, EuclideanSpace.single i 1)).2 j =
        (fderiv ℝ X x (EuclideanSpace.single i.succ 1)) j.succ := by
    have h := congrArg (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.2 j)
      (hd x (EuclideanSpace.single i.succ 1))
    rw [show e (EuclideanSpace.single i.succ 1) = (0, EuclideanSpace.single i 1) from
      EuclideanSpace.finSuccEquivProd_single_succ d i] at h
    exact h
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p =>
    weakEnergyDensity hu p.2 * (fderiv ℝ Y p (1, 0)).1 +
      ∑ i : Fin d, ∑ j : Fin d, weakStressEnergy hu p.2 i j *
        (fderiv ℝ Y p (0, EuclideanSpace.single i 1)).2 j
  have hpoint (x : EuclideanSpace ℝ (Fin (d + 1))) :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        weakStressEnergy (fun l => (hu l).constantAxialExtension a b) x i j *
          (fderiv ℝ X x (EuclideanSpace.single i 1)) j) = F (e x) := by
    simp only [F, Fin.sum_univ_succ, cylindrical_stress_zero_zero,
      cylindrical_stress_zero_succ, cylindrical_stress_succ_zero,
      cylindrical_stress_succ_succ, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, hd0, hds]
    rfl
  have hν : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
      (Ioo a b ×ˢ Ω) = ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have he : MeasurePreserving e
      (volume.restrict (e ⁻¹' (Ioo a b ×ˢ Ω))) ν := by
    have h := (EuclideanSpace.measurePreserving_finSuccEquivProd d).restrict_preimage_emb
      e.toHomeomorph.measurableEmbedding (Ioo a b ×ˢ Ω)
    simpa only [hν] using h
  simp_rw [hpoint]
  rw [he.integral_comp e.toHomeomorph.measurableEmbedding F]
  exact hstat.integral_cylindrical_stress_eq_zero a b Y hY hYc hYs

end DeGiorgi
end
