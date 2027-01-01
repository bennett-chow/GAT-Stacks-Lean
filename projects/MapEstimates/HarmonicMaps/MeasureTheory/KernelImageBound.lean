/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hausdorff image bounds by contraction of a kernel

The parameter space is finite dimensional and real Hilbert;
the target can be any real normed space. No area formula is assumed. The proof
contracts the actual kernel, applies the Hausdorff Lipschitz estimate, and uses
the exact determinant change of variables for Hausdorff Haar measure on the domain.
-/

section

open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace KernelContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private def scale (K : Submodule ℝ E) (t : ℝ) : E →L[ℝ] E :=
  t • K.starProjection + Kᗮ.starProjection

private lemma scale_apply (K : Submodule ℝ E) (t : ℝ) (x : E) :
    scale K t x = t • K.starProjection x + Kᗮ.starProjection x := rfl

private lemma scale_comp (K : Submodule ℝ E) (s t : ℝ) (x : E) :
    scale K s (scale K t x) = scale K (s * t) x := by
  have hPP : K.starProjection (K.starProjection x) = K.starProjection x :=
    K.starProjection_eq_self_iff.mpr (K.orthogonalProjectionOnto x).property
  have hQQ : Kᗮ.starProjection (Kᗮ.starProjection x) = Kᗮ.starProjection x :=
    Kᗮ.starProjection_eq_self_iff.mpr (Kᗮ.orthogonalProjectionOnto x).property
  have hPQ : K.starProjection (Kᗮ.starProjection x) = 0 := by
    rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
    exact K.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (Kᗮ.orthogonalProjectionOnto x).property
  have hQP : Kᗮ.starProjection (K.starProjection x) = 0 :=
    K.starProjection_orthogonal_apply_eq_zero (K.orthogonalProjectionOnto x).property
  simp only [scale_apply, map_add, map_smul, hPP, hQQ, hPQ, hQP,
    smul_zero, zero_add, add_zero, smul_smul, mul_comm]

private lemma scale_one (K : Submodule ℝ E) (x : E) : scale K 1 x = x := by
  simpa only [scale_apply, one_smul] using K.starProjection_add_starProjection_orthogonal x

private def equiv (K : Submodule ℝ E) (t : ℝ) (ht : t ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (scale K t) (scale K t⁻¹)
    (fun x => by rw [scale_comp, inv_mul_cancel₀ ht, scale_one])
    (fun x => by rw [scale_comp, mul_inv_cancel₀ ht, scale_one])

private lemma equiv_apply (K : Submodule ℝ E) (t : ℝ) (ht : t ≠ 0) (x : E) :
    equiv K t ht x = t • K.starProjection x + Kᗮ.starProjection x := rfl

private lemma equiv_symm_apply (K : Submodule ℝ E) (t : ℝ) (ht : t ≠ 0) (x : E) :
    (equiv K t ht).symm x = t⁻¹ • K.starProjection x + Kᗮ.starProjection x := rfl

private lemma det_scale (K : Submodule ℝ E) (t : ℝ) :
    LinearMap.det (scale K t : E →ₗ[ℝ] E) = t ^ Module.finrank ℝ K := by
  let e := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  let D : (K × Kᗮ) →ₗ[ℝ] (K × Kᗮ) :=
    LinearMap.prodMap (t • LinearMap.id) LinearMap.id
  have hconj : (scale K t : E →ₗ[ℝ] E) =
      e.toLinearMap ∘ₗ D ∘ₗ e.symm.toLinearMap := by
    ext x
    obtain ⟨p, rfl⟩ := e.surjective x
    change scale K t (e p) = e (D (e.symm (e p)))
    rw [e.symm_apply_apply]
    change t • K.starProjection ((p.1 : E) + (p.2 : E)) +
      Kᗮ.starProjection ((p.1 : E) + (p.2 : E)) = t • (p.1 : E) + (p.2 : E)
    have hPQ : K.starProjection (p.2 : E) = 0 := by
      rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
      exact K.orthogonalProjectionOnto_apply_of_mem_orthogonal p.2.property
    have hQP : Kᗮ.starProjection (p.1 : E) = 0 :=
      K.starProjection_orthogonal_apply_eq_zero p.1.property
    simp only [map_add, Submodule.starProjection_mem_subspace_eq_self, hPQ, hQP,
      zero_add, add_zero]
  rw [hconj, LinearMap.det_conj]
  simp only [D, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, mul_one]

private lemma norm_equiv_symm_le (K : Submodule ℝ E) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (x : E) :
    ‖(equiv K t ht.ne').symm x‖ ≤ (2 / t) * ‖x‖ := by
  rw [equiv_symm_apply]
  calc
    _ ≤ ‖t⁻¹ • K.starProjection x‖ + ‖Kᗮ.starProjection x‖ := norm_add_le _ _
    _ = t⁻¹ * ‖K.starProjection x‖ + ‖Kᗮ.starProjection x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    _ ≤ t⁻¹ * ‖x‖ + ‖x‖ := add_le_add
      (mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le x) (inv_nonneg.mpr ht.le))
      (Kᗮ.norm_starProjection_apply_le x)
    _ ≤ (2 / t) * ‖x‖ := by
      have hcoef : t⁻¹ + 1 ≤ 2 / t := by
        apply (le_div_iff₀ ht).mpr
        rw [add_mul, inv_mul_cancel₀ ht.ne', one_mul]
        linarith
      simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hcoef (norm_nonneg x)

end KernelContraction

namespace ApproximatesLinearOn

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A Lipschitz linear-approximation error of size `t ≤ 1` permits compression
along the actual kernel. This is a codimension-independent Hausdorff image bound;
the domain set need not be measurable and either side may be infinite. -/
theorem hausdorffMeasure_image_le_kernel_power {f : E → F} {A : E →L[ℝ] F}
    {S : Set E} {t : ℝ≥0} (ht : 0 < t) (ht1 : t ≤ 1)
    (hf : ApproximatesLinearOn f A S t) :
    (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F) (f '' S) ≤
      ((‖A‖₊ + 2 : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E *
        (t : ℝ≥0∞) ^ Module.finrank ℝ A.ker *
        (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) S := by
  let K := A.ker
  have htR : 0 < (t : ℝ) := ht
  have htR1 : (t : ℝ) ≤ 1 := ht1
  let T := KernelContraction.equiv K (t : ℝ) htR.ne'
  have hAT : ∀ x : E, A (T.symm x) = A x := by
    intro x
    have hP : A (K.starProjection x) = 0 :=
      (K.orthogonalProjectionOnto x).property
    have hQ : A (Kᗮ.starProjection x) = A x := by
      simpa only [map_add, hP, zero_add] using
        congrArg A (K.starProjection_add_starProjection_orthogonal x)
    simp only [T, KernelContraction.equiv_symm_apply, map_add, map_smul, hP, hQ,
      smul_zero, zero_add]
  have hLip : LipschitzOnWith (‖A‖₊ + 2) (fun x => f (T.symm x)) (T '' S) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    simp only [T.symm_apply_apply]
    have hnorm : ‖a - b‖ ≤ (2 / (t : ℝ)) * ‖T a - T b‖ := by
      have hh := KernelContraction.norm_equiv_symm_le K htR htR1 (T a - T b)
      change ‖T.symm (T a - T b)‖ ≤ (2 / (t : ℝ)) * ‖T a - T b‖ at hh
      simpa only [map_sub, T.symm_apply_apply] using hh
    have hlin : A (a - b) = A (T a - T b) := by
      simpa only [map_sub, T.symm_apply_apply] using hAT (T a - T b)
    calc
      ‖f a - f b‖ ≤ ‖f a - f b - A (a - b)‖ + ‖A (a - b)‖ := norm_le_norm_sub_add _ _
      _ ≤ (t : ℝ) * ‖a - b‖ + ‖A‖ * ‖T a - T b‖ :=
        add_le_add (hf a ha b hb) (by rw [hlin]; exact A.le_opNorm _)
      _ ≤ (t : ℝ) * ((2 / (t : ℝ)) * ‖T a - T b‖) +
          ‖A‖ * ‖T a - T b‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm t.coe_nonneg) le_rfl
      _ = ((‖A‖₊ + 2 : ℝ≥0) : ℝ) * ‖T a - T b‖ := by
        simp only [NNReal.coe_add, NNReal.coe_ofNat, coe_nnnorm]
        rw [← mul_assoc, mul_div_cancel₀ 2 htR.ne']
        ring
  have himage : (fun x => f (T.symm x)) '' (T '' S) = f '' S := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change f x = f (T.symm (T x))
      rw [T.symm_apply_apply]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨T x, ⟨x, hx, rfl⟩, ?_⟩
      change f (T.symm (T x)) = f x
      rw [T.symm_apply_apply]
  have hscale :
      (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) (T '' S) =
        (t : ℝ≥0∞) ^ Module.finrank ℝ K *
          (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) S := by
    rw [Measure.addHaar_image_continuousLinearEquiv]
    change ENNReal.ofReal |LinearMap.det
      (KernelContraction.scale K (t : ℝ) : E →ₗ[ℝ] E)| * _ = _
    rw [KernelContraction.det_scale, abs_of_nonneg (pow_nonneg t.coe_nonneg _),
      ENNReal.ofReal_pow t.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hbound := hLip.hausdorffMeasure_image_le (Nat.cast_nonneg (Module.finrank ℝ E))
  rw [himage, hscale, ENNReal.rpow_natCast] at hbound
  simpa only [K, mul_assoc] using hbound

/-- A noninjective approximating map supplies at least one contracted direction.
The estimate holds in every target codimension, with no measurability assumption
on the domain set. -/
theorem hausdorffMeasure_image_le_of_noninjective {f : E → F} {A : E →L[ℝ] F}
    {S : Set E} {t : ℝ≥0} (ht : 0 < t) (ht1 : t ≤ 1)
    (hf : ApproximatesLinearOn f A S t) (hA : ¬Function.Injective A) :
    (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F) (f '' S) ≤
      ((‖A‖₊ + 2 : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ E * (t : ℝ≥0∞) *
        (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure E) S := by
  have hk : 0 < Module.finrank ℝ A.ker := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    unfold Function.Injective at hA
    push Not at hA
    obtain ⟨x, y, hxy, hne⟩ := hA
    refine ⟨⟨x - y, ?_⟩, ?_⟩
    · change A (x - y) = 0
      simp only [map_sub, hxy, sub_self]
    · simpa only [ne_eq, Submodule.mk_eq_zero, sub_eq_zero] using hne
  have hpow : (t : ℝ≥0∞) ^ Module.finrank ℝ A.ker ≤ t := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hj, pow_succ]
    have htle : (t : ℝ≥0∞) ≤ 1 := by exact_mod_cast ht1
    simpa only [one_mul] using mul_le_mul' (pow_le_one' htle j)
      (le_rfl : (t : ℝ≥0∞) ≤ t)
  exact (hf.hausdorffMeasure_image_le_kernel_power ht ht1).trans
    (mul_le_mul' (mul_le_mul' le_rfl hpow) le_rfl)

end ApproximatesLinearOn

end

end
