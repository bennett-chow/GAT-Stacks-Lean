/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CylindricalExtension
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear interpolation of actual Sobolev data on a cylinder

The literal affine combination of two supplied maps has actual H1 witnesses
constructed from constant axial extension and the weak smooth-product rule.
Their stored axial and spatial derivatives are specified pointwise. The energy
bound uses the same witnesses on an arbitrary open Euclidean base domain.

Boundary values concern the given representatives. Target-valued interpolation
and agreement on a neighborhood of the boundary are separate constructions.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

namespace DeGiorgi

private def mulAffineOn {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsOpen Ω) {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : MemW1pWitness 2 f Ω)
    (ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (c : ℝ)
    {B : ℝ} (hB : ∀ x ∈ Ω, |ℓ x + c| ≤ B) :
    MemW1pWitness 2 (fun x => (ℓ x + c) * f x) Ω where
  memLp := by
    refine MemLp.of_le_mul (g := f) (c := B) hf.memLp
      ((ℓ.continuous.add continuous_const).aestronglyMeasurable.mul
        hf.memLp.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simpa only [norm_mul, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (hB x hx) (abs_nonneg (f x))
  weakGrad := fun x => (ℓ x + c) • hf.weakGrad x +
    WithLp.toLp 2 (fun i => ℓ (EuclideanSpace.single i 1) * f x)
  weakGrad_component_memLp := by
    intro i
    have hfirst : MemLp (fun x => (ℓ x + c) * hf.weakGrad x i) 2
        (volume.restrict Ω) := by
      refine MemLp.of_le_mul (g := fun x => hf.weakGrad x i) (c := B)
        (hf.weakGrad_component_memLp i)
        ((ℓ.continuous.add continuous_const).aestronglyMeasurable.mul
          (hf.weakGrad_component_memLp i).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      simpa only [norm_mul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right (hB x hx) (abs_nonneg (hf.weakGrad x i))
    have hsecond := hf.memLp.const_mul (ℓ (EuclideanSpace.single i 1))
    exact MemLp.ae_eq (Eventually.of_forall fun _ => rfl) (hfirst.add hsecond)
  isWeakGrad := by
    intro i
    have hη : ContDiff ℝ ∞ (fun x => ℓ x + c) := ℓ.contDiff.add contDiff_const
    have hd (x) : fderiv ℝ (fun x => ℓ x + c) x = ℓ :=
      (ℓ.hasFDerivAt.add_const c).fderiv
    simpa only [hd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
      using HasWeakPartialDeriv.mul_smooth hΩ (hf.isWeakGrad i) hη
        (hf.memLp.locallyIntegrable (by norm_num))
        ((hf.weakGrad_component_memLp i).locallyIntegrable (by norm_num))

private theorem mulAffineOn_weakGrad {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemW1pWitness 2 f Ω)
    (ℓ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (c : ℝ)
    {B : ℝ} (hB : ∀ x ∈ Ω, |ℓ x + c| ≤ B)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (mulAffineOn hΩ hf ℓ c hB).weakGrad x i =
      (ℓ x + c) * hf.weakGrad x i + ℓ (EuclideanSpace.single i 1) * f x := rfl

/-- The literal affine interpolation, with axial coordinate first. -/
def linearCylinderInterpolation {d n : ℕ}
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (h : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin n) :=
  (1 - x 0 / h) • u (EuclideanSpace.finSuccEquivProd d x).2 +
    (x 0 / h) • v (EuclideanSpace.finSuccEquivProd d x).2

/-- Construct the actual scalar `H¹` witness for affine interpolation on an open
cylinder. The chosen gradient is the usual axial difference quotient together
with the affine combinations of the supplied spatial weak gradients. -/
def MemW1pWitness.linearCylinderInterpolation {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω)
    {h : ℝ} (hh : 0 < h) :
    MemW1pWitness 2
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
        (1 - x 0 / h) * u (EuclideanSpace.finSuccEquivProd d x).2 +
          (x 0 / h) * v (EuclideanSpace.finSuccEquivProd d x).2)
      ((EuclideanSpace.finSuccEquivProd d) ⁻¹' (Ioo 0 h ×ˢ Ω)) := by
  let e := EuclideanSpace.finSuccEquivProd d
  let Ω' := e ⁻¹' (Ioo 0 h ×ˢ Ω)
  have hΩ' : IsOpen Ω' := (isOpen_Ioo.prod hΩ).preimage e.continuous
  let p : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hratio (x : EuclideanSpace ℝ (Fin (d + 1))) (hx : x ∈ Ω') :
      0 ≤ x 0 / h ∧ x 0 / h ≤ 1 := by
    have ht : x 0 ∈ Ioo 0 h := hx.1
    exact ⟨le_of_lt (div_pos ht.1 hh), (div_le_one hh).2 ht.2.le⟩
  have hleft (x : EuclideanSpace ℝ (Fin (d + 1))) (hx : x ∈ Ω') :
      |((-h⁻¹) • p) x + 1| ≤ 1 := by
    have ht := hratio x hx
    simp only [div_eq_mul_inv] at ht
    change |(-h⁻¹) * x 0 + 1| ≤ 1
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  have hright (x : EuclideanSpace ℝ (Fin (d + 1))) (hx : x ∈ Ω') :
      |(h⁻¹ • p) x + 0| ≤ 1 := by
    have ht := hratio x hx
    simp only [div_eq_mul_inv] at ht
    change |h⁻¹ * x 0 + 0| ≤ 1
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  let hu' := mulAffineOn hΩ' (hu.constantAxialExtension 0 h) ((-h⁻¹) • p) 1 hleft
  let hv' := mulAffineOn hΩ' (hv.constantAxialExtension 0 h) (h⁻¹ • p) 0 hright
  let hw := hu'.add hv'
  let G (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 (Fin.cases ((v (e x).2 - u (e x).2) / h)
      (fun j => (1 - x 0 / h) * hu.weakGrad (e x).2 j +
        (x 0 / h) * hv.weakGrad (e x).2 j))
  have hfun : (fun x => (((-h⁻¹) • p) x + 1) * u (e x).2 +
      ((h⁻¹ • p) x + 0) * v (e x).2) =
      (fun x => (1 - x 0 / h) * u (e x).2 + (x 0 / h) * v (e x).2) := by
    funext x
    simp only [smul_apply, smul_eq_mul, p,
      EuclideanSpace.coe_proj]
    ring
  have hgrad : hw.weakGrad = G := by
    funext x
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hw, MemW1pWitness.add, PiLp.add_apply, hu', hv',
        mulAffineOn_weakGrad, MemW1pWitness.constantAxialExtension_weakGrad,
        PiLp.toLp_apply, Fin.cases_zero, smul_apply,
        smul_eq_mul, p, EuclideanSpace.coe_proj, PiLp.single_apply,
        ite_true, G]
      ring
    · have hz : (0 : Fin (d + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [hw, MemW1pWitness.add, PiLp.add_apply, hu', hv',
        mulAffineOn_weakGrad, MemW1pWitness.constantAxialExtension_weakGrad,
        PiLp.toLp_apply, Fin.cases_succ, smul_apply,
        smul_eq_mul, p, EuclideanSpace.coe_proj, PiLp.single_apply,
        hz, ite_false, G]
      ring
  refine
    { memLp := ?_
      weakGrad := G
      weakGrad_component_memLp := ?_
      isWeakGrad := ?_ }
  · rw [← hfun]
    exact hw.memLp
  · intro i
    rw [← hgrad]
    exact hw.weakGrad_component_memLp i
  · rw [← hgrad, ← hfun]
    exact hw.isWeakGrad

/-- Exact chosen axial derivative, including boundary points of the cylinder. -/
theorem MemW1pWitness.linearCylinderInterpolation_weakGrad_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (hu.linearCylinderInterpolation hΩ hv hh).weakGrad x 0 =
      (v (EuclideanSpace.finSuccEquivProd d x).2 -
        u (EuclideanSpace.finSuccEquivProd d x).2) / h := rfl

/-- Exact chosen spatial derivatives, retaining the original witnesses. -/
theorem MemW1pWitness.linearCylinderInterpolation_weakGrad_succ {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d) :
    (hu.linearCylinderInterpolation hΩ hv hh).weakGrad x j.succ =
      (1 - x 0 / h) * hu.weakGrad (EuclideanSpace.finSuccEquivProd d x).2 j +
        (x 0 / h) * hv.weakGrad (EuclideanSpace.finSuccEquivProd d x).2 j := rfl

/-- The coordinate witnesses for the literal vector interpolation. -/
def linearCylinderInterpolationWitness {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    {h : ℝ} (hh : 0 < h) (a : Fin n) :
    MemW1pWitness 2 (fun x => linearCylinderInterpolation u v h x a)
      ((EuclideanSpace.finSuccEquivProd d) ⁻¹' (Ioo 0 h ×ˢ Ω)) :=
  (hu a).linearCylinderInterpolation hΩ (hv a) hh

theorem weakGradientColumn_linearCylinderInterpolation_zero {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    weakGradientColumn (linearCylinderInterpolationWitness hΩ hu hv hh) x 0 =
      h⁻¹ • (v (EuclideanSpace.finSuccEquivProd d x).2 -
        u (EuclideanSpace.finSuccEquivProd d x).2) := by
  ext a
  change (v (EuclideanSpace.finSuccEquivProd d x).2 a -
    u (EuclideanSpace.finSuccEquivProd d x).2 a) / h =
      h⁻¹ * (v (EuclideanSpace.finSuccEquivProd d x).2 a -
        u (EuclideanSpace.finSuccEquivProd d x).2 a)
  ring

theorem weakGradientColumn_linearCylinderInterpolation_succ {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d) :
    weakGradientColumn (linearCylinderInterpolationWitness hΩ hu hv hh) x j.succ =
      (1 - x 0 / h) • weakGradientColumn hu (EuclideanSpace.finSuccEquivProd d x).2 j +
        (x 0 / h) • weakGradientColumn hv (EuclideanSpace.finSuccEquivProd d x).2 j := by
  ext a
  rfl

/-- Bottom boundary matching is literal, independent of any trace convention. -/
theorem linearCylinderInterpolation_bottom {d n : ℕ}
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    linearCylinderInterpolation u v h
      ((EuclideanSpace.finSuccEquivProd d).symm (0, z)) = u z := by
  have he := congrArg Prod.fst ((EuclideanSpace.finSuccEquivProd d).apply_symm_apply (0, z))
  change ((EuclideanSpace.finSuccEquivProd d).symm (0, z)) 0 = 0 at he
  simp [linearCylinderInterpolation, he]

/-- Top boundary matching is literal for every positive height. -/
theorem linearCylinderInterpolation_top {d n : ℕ}
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    {h : ℝ} (hh : 0 < h) (z : EuclideanSpace ℝ (Fin d)) :
    linearCylinderInterpolation u v h
      ((EuclideanSpace.finSuccEquivProd d).symm (h, z)) = v z := by
  have he := congrArg Prod.fst ((EuclideanSpace.finSuccEquivProd d).apply_symm_apply (h, z))
  change ((EuclideanSpace.finSuccEquivProd d).symm (h, z)) 0 = h at he
  simp [linearCylinderInterpolation, he, hh.ne']

/-- On every vertical side the same interpolation parameter is retained. -/
theorem linearCylinderInterpolation_vertical {d n : ℕ}
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (h t : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    linearCylinderInterpolation u v h
      ((EuclideanSpace.finSuccEquivProd d).symm (t, z)) =
      (1 - t / h) • u z + (t / h) • v z := by
  have he := congrArg Prod.fst ((EuclideanSpace.finSuccEquivProd d).apply_symm_apply (t, z))
  change ((EuclideanSpace.finSuccEquivProd d).symm (t, z)) 0 = t at he
  simp [linearCylinderInterpolation, he]

private theorem norm_affine_sq_le_sum {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u v : F) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖(1 - t) • u + t • v‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hid : ‖(1 - t) • u + t • v‖ ^ 2 =
      (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 -
        t * (1 - t) * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hid]
  have hnonneg := mul_nonneg
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg ‖u - v‖)
  have hU := mul_nonneg ht.1 (sq_nonneg ‖u‖)
  have hV := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg ‖v‖)
  nlinarith

/-- Pointwise energy bound for the actual constructed witness. The same formula
holds at the top and bottom faces because its chosen derivatives are explicit. -/
theorem weakEnergyDensity_linearCylinderInterpolation_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin (d + 1)))
    (hx : x 0 ∈ Icc 0 h) :
    weakEnergyDensity (linearCylinderInterpolationWitness hΩ hu hv hh) x ≤
      weakEnergyDensity hu (EuclideanSpace.finSuccEquivProd d x).2 +
        weakEnergyDensity hv (EuclideanSpace.finSuccEquivProd d x).2 +
        h⁻¹ ^ 2 * ‖v (EuclideanSpace.finSuccEquivProd d x).2 -
          u (EuclideanSpace.finSuccEquivProd d x).2‖ ^ 2 := by
  have ht : x 0 / h ∈ Icc 0 1 :=
    ⟨div_nonneg hx.1 hh.le, (div_le_one hh).2 hx.2⟩
  rw [weakEnergyDensity, Fin.sum_univ_succ,
    weakGradientColumn_linearCylinderInterpolation_zero]
  simp_rw [weakGradientColumn_linearCylinderInterpolation_succ]
  calc
    _ ≤ ‖h⁻¹ • (v (EuclideanSpace.finSuccEquivProd d x).2 -
        u (EuclideanSpace.finSuccEquivProd d x).2)‖ ^ 2 +
        ∑ j : Fin d, (‖weakGradientColumn hu (EuclideanSpace.finSuccEquivProd d x).2 j‖ ^ 2 +
          ‖weakGradientColumn hv (EuclideanSpace.finSuccEquivProd d x).2 j‖ ^ 2) := by
      exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => norm_affine_sq_le_sum _ _ ht)
    _ = _ := by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Finset.sum_add_distrib, weakEnergyDensity]
      ring

/-- Quantitative cylinder energy estimate. In a rectangle of height `h`, it is
`h` times the two boundary energies plus `h⁻¹` times the squared discrepancy.
There is no finite-volume or boundedness hypothesis on the base domain. -/
theorem integral_weakEnergyDensity_linearCylinderInterpolation_le {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    {h : ℝ} (hh : 0 < h) :
    (∫ x in (EuclideanSpace.finSuccEquivProd d) ⁻¹' (Ioo 0 h ×ˢ Ω),
      weakEnergyDensity (linearCylinderInterpolationWitness hΩ hu hv hh) x) ≤
      h * (∫ z in Ω, weakEnergyDensity hu z + weakEnergyDensity hv z) +
        h⁻¹ * (∫ z in Ω, ‖v z - u z‖ ^ 2) := by
  let e := EuclideanSpace.finSuccEquivProd d
  let ν := (volume.restrict (Ioo 0 h)).prod (volume.restrict Ω)
  have hν : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict
      (Ioo 0 h ×ˢ Ω) = ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have he : MeasurePreserving e
      (volume.restrict (e ⁻¹' (Ioo 0 h ×ˢ Ω))) ν := by
    have h := (EuclideanSpace.measurePreserving_finSuccEquivProd d).restrict_preimage_emb
      e.toHomeomorph.measurableEmbedding (Ioo 0 h ×ˢ Ω)
    simpa only [hν] using h
  have hdiff : IntegrableOn (fun z => ‖v z - u z‖ ^ 2) Ω := by
    have hum : MemLp u 2 (volume.restrict Ω) := MemLp.of_eval_piLp fun a => (hu a).memLp
    have hvm : MemLp v 2 (volume.restrict Ω) := MemLp.of_eval_piLp fun a => (hv a).memLp
    exact (hvm.sub hum).norm.integrable_sq
  let B (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
    weakEnergyDensity hu z + weakEnergyDensity hv z + h⁻¹ ^ 2 * ‖v z - u z‖ ^ 2
  have hB : IntegrableOn B Ω :=
    ((integrable_weakEnergyDensity hu).add (integrable_weakEnergyDensity hv)).add
      (hdiff.const_mul (h⁻¹ ^ 2))
  have hBprod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => B p.2) ν :=
    hB.comp_snd (volume.restrict (Ioo 0 h))
  have hBcomp : Integrable (fun x => B (e x).2)
      (volume.restrict (e ⁻¹' (Ioo 0 h ×ˢ Ω))) :=
    he.integrable_comp_of_integrable hBprod
  have hmeasure : (volume.restrict (Ioo 0 h)).real univ = h := by
    rw [measureReal_restrict_apply_univ, Measure.real, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hh.le]
  calc
    _ ≤ ∫ x in e ⁻¹' (Ioo 0 h ×ˢ Ω), B (e x).2 := by
      apply integral_mono_ae
        (integrable_weakEnergyDensity (linearCylinderInterpolationWitness hΩ hu hv hh))
        hBcomp
      filter_upwards [ae_restrict_mem ((isOpen_Ioo.prod hΩ).preimage e.continuous).measurableSet]
        with x hx
      exact weakEnergyDensity_linearCylinderInterpolation_le hΩ hu hv hh x
        ⟨hx.1.1.le, hx.1.2.le⟩
    _ = ∫ p, B p.2 ∂ν := he.integral_comp e.toHomeomorph.measurableEmbedding
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => B p.2)
    _ = h * ∫ z in Ω, B z := by
      rw [integral_fun_snd, hmeasure, smul_eq_mul]
    _ = _ := by
      rw [show (∫ z in Ω, B z) =
        (∫ z in Ω, weakEnergyDensity hu z + weakEnergyDensity hv z) +
          h⁻¹ ^ 2 * (∫ z in Ω, ‖v z - u z‖ ^ 2) from by
            dsimp only [B]
            rw [integral_add
              (f := fun z => weakEnergyDensity hu z + weakEnergyDensity hv z)
              (g := fun z => h⁻¹ ^ 2 * ‖v z - u z‖ ^ 2)
              ((integrable_weakEnergyDensity hu).add (integrable_weakEnergyDensity hv))
              (hdiff.const_mul (h⁻¹ ^ 2)), integral_const_mul]]
      field_simp [hh.ne']

end DeGiorgi

end
