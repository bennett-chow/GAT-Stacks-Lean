/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CylindricalExtension
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Weighted weak identities on cylinders

Actual face Sobolev data yield spatial integration by parts and the radial
cancellation identity for compact tests. The two dimension terms cancel
without imposing smoothness on the face function.
-/

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal ContDiff

namespace DeGiorgi

private theorem fderiv_power_mul_test {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p v : ℝ × E) :
    fderiv ℝ (fun q : ℝ × E => q.1 ^ m * ψ q) p v =
      p.1 ^ m * fderiv ℝ ψ p v +
        (m : ℝ) * p.1 ^ (m - 1) * v.1 * ψ p := by
  have hpow : ContDiff ℝ ∞ (fun q : ℝ × E => q.1 ^ m) := contDiff_fst.pow m
  rw [fderiv_fun_mul (hpow.differentiable (by simp) p)
    (hψ.differentiable (by simp) p),
    fderiv_fun_pow m differentiable_fst.differentiableAt]
  rw [fderiv_fst]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul]
  change p.1 ^ m * fderiv ℝ ψ p v + ψ p * ((m : ℝ) * p.1 ^ (m - 1) * v.1) = _
  ring

private theorem integrable_face_test_weight {d : ℕ}
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin d))} {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : LocallyIntegrable F μ) (w ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hw : Continuous w) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun p => F p * w p * ψ p) μ := by
  simpa only [smul_eq_mul, Pi.mul_apply, mul_assoc] using
    hF.integrable_smul_right_of_hasCompactSupport (hw.mul hψ) hψc.mul_left

/-- Face weak differentiation commutes with any polynomial radial weight.
The finite cylinder and both coefficients come from the same face witness. -/
theorem MemW1pWitness.integral_cylinder_power_spatial {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemW1pWitness 2 f Ω) (m : ℕ) (i : Fin d)
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ω) :
    (∫ p, f p.2 * (p.1 ^ m *
      fderiv ℝ ψ p (0, EuclideanSpace.single i 1))
      ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)) =
      -∫ p, hf.weakGrad p.2 i * (p.1 ^ m * ψ p)
        ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω) := by
  have htest := integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
    ((hf.memLp.comp_snd (volume.restrict (Ioo (0 : ℝ) 1))).locallyIntegrable
      (by norm_num))
    (((hf.weakGrad_component_memLp i).comp_snd
      (volume.restrict (Ioo (0 : ℝ) 1))).locallyIntegrable (by norm_num))
    i (Eventually.of_forall fun _ => hf.isWeakGrad i)
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.1 ^ m * ψ p)
    ((contDiff_fst.pow m).mul hψ) hψc.mul_left
    (tsupport_mul_subset_right.trans
      (hψs.trans (Set.prod_mono (subset_univ _) Subset.rfl)))
  simpa only [fderiv_power_mul_test m hψ, mul_zero, zero_mul, add_zero] using htest

private theorem integral_cylinder_power_axial {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemW1pWitness 2 f Ω) (m : ℕ)
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ω) :
    (∫ p, f p.2 * p.1 ^ m * fderiv ℝ ψ p (1, 0)
      ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)) +
      (m : ℝ) * (∫ p, f p.2 * p.1 ^ (m - 1) * ψ p
        ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)) = 0 := by
  let μ := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)
  have hloc : LocallyIntegrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.2) μ :=
    (hf.memLp.comp_snd (volume.restrict (Ioo (0 : ℝ) 1))).locallyIntegrable
      (by norm_num)
  have hbase := integral_axial_fderiv_eq_zero_of_locallyIntegrable hloc
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.1 ^ m * ψ p)
    ((contDiff_fst.pow m).mul hψ) hψc.mul_left
    (tsupport_mul_subset_right.trans hψs)
  have hi := integrable_face_test_weight hloc (fun p => p.1 ^ m)
    (fun p => fderiv ℝ ψ p (1, 0)) (continuous_fst.pow _)
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hψc.fderiv_apply (𝕜 := ℝ) (1, 0))
  have hj := integrable_face_test_weight hloc (fun p => p.1 ^ (m - 1)) ψ
    (continuous_fst.pow _) hψ.continuous hψc
  have heq (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      f p.2 * fderiv ℝ (fun q => q.1 ^ m * ψ q) p (1, 0) =
        f p.2 * p.1 ^ m * fderiv ℝ ψ p (1, 0) +
          (m : ℝ) * (f p.2 * p.1 ^ (m - 1) * ψ p) := by
    rw [fderiv_power_mul_test m hψ]
    dsimp only
    ring
  simp_rw [heq] at hbase
  rw [integral_add hi (hj.const_mul _), integral_const_mul] at hbase
  exact hbase

private theorem integral_cylinder_power_coordinate {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemW1pWitness 2 f Ω) (m : ℕ) (i : Fin d)
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ω) :
    (∫ p, f p.2 * p.1 ^ m * ψ p
      ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)) +
      (∫ p, f p.2 * (p.1 ^ m * p.2 i) *
        fderiv ℝ ψ p (0, EuclideanSpace.single i 1)
        ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)) =
      -∫ p, hf.weakGrad p.2 i * (p.1 ^ m * p.2 i) * ψ p
        ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω) := by
  let μ := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)
  let ℓ : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  have hloc : LocallyIntegrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.2) μ :=
    (hf.memLp.comp_snd (volume.restrict (Ioo (0 : ℝ) 1))).locallyIntegrable
      (by norm_num)
  have hc : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => p.2 i) :=
    ℓ.contDiff
  have hbase := hf.integral_cylinder_power_spatial m i
    (fun p => p.2 i * ψ p) (hc.mul hψ) hψc.mul_left
    (tsupport_mul_subset_right.trans hψs)
  have hd (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun q => q.2 i * ψ q) p (0, EuclideanSpace.single i 1) =
        p.2 i * fderiv ℝ ψ p (0, EuclideanSpace.single i 1) + ψ p := by
    rw [fderiv_fun_mul (hc.differentiable (by simp) p)
      (hψ.differentiable (by simp) p)]
    change (p.2 i • fderiv ℝ ψ p + ψ p • fderiv ℝ ℓ p)
      (0, EuclideanSpace.single i 1) = _
    rw [ℓ.fderiv]
    have hℓ : ℓ (0, EuclideanSpace.single i 1) = 1 := by
      change (EuclideanSpace.single i (1 : ℝ)) i = 1
      simp only [PiLp.single_apply, ite_true]
    simp only [add_apply, smul_apply, smul_eq_mul, hℓ, mul_one]
  have hi := integrable_face_test_weight hloc (fun p => p.1 ^ m) ψ
    (continuous_fst.pow _) hψ.continuous hψc
  have hj := integrable_face_test_weight hloc (fun p => p.1 ^ m * p.2 i)
    (fun p => fderiv ℝ ψ p (0, EuclideanSpace.single i 1))
    ((continuous_fst.pow _).mul ℓ.continuous)
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hψc.fderiv_apply (𝕜 := ℝ) (0, EuclideanSpace.single i 1))
  have heq (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      f p.2 * (p.1 ^ m * fderiv ℝ (fun q => q.2 i * ψ q) p
        (0, EuclideanSpace.single i 1)) =
        f p.2 * p.1 ^ m * ψ p +
          f p.2 * (p.1 ^ m * p.2 i) *
            fderiv ℝ ψ p (0, EuclideanSpace.single i 1) := by
    rw [hd]
    ring
  simp_rw [heq] at hbase
  rw [integral_add hi hj] at hbase
  simpa only [mul_assoc] using hbase

/-- The weighted normal weak identity behind degree-zero radial filling.
The dimension terms cancel exactly. This is valid even in face dimension zero;
the later finite-energy construction requires face dimension at least two. -/
theorem MemW1pWitness.integral_cylinder_radial_cancellation {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemW1pWitness 2 f Ω)
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo (0 : ℝ) 1 ×ˢ Ω) :
    (∫ p, f p.2 * (p.1 ^ d * fderiv ℝ ψ p (1, 0) -
      p.1 ^ (d - 1) * ∑ i : Fin d, p.2 i *
        fderiv ℝ ψ p (0, EuclideanSpace.single i 1))
      ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)) =
      ∫ p, p.1 ^ (d - 1) * (∑ i : Fin d, p.2 i * hf.weakGrad p.2 i) * ψ p
        ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω) := by
  classical
  let μ := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict Ω)
  let A : ℝ := ∫ p, f p.2 * p.1 ^ d * fderiv ℝ ψ p (1, 0) ∂μ
  let B : ℝ := ∫ p, f p.2 * p.1 ^ (d - 1) * ψ p ∂μ
  let C (i : Fin d) : ℝ := ∫ p, f p.2 * (p.1 ^ (d - 1) * p.2 i) *
    fderiv ℝ ψ p (0, EuclideanSpace.single i 1) ∂μ
  let D (i : Fin d) : ℝ := ∫ p, hf.weakGrad p.2 i * (p.1 ^ (d - 1) * p.2 i) * ψ p ∂μ
  have haxial : A + (d : ℝ) * B = 0 :=
    integral_cylinder_power_axial hf d ψ hψ hψc hψs
  have hcoord (i : Fin d) : B + C i = -D i :=
    integral_cylinder_power_coordinate hf (d - 1) i ψ hψ hψc hψs
  have hsum : (d : ℝ) * B + ∑ i, C i = -(∑ i, D i) := by
    have hh := congrArg (fun q : Fin d → ℝ => ∑ i, q i) (funext hcoord)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib] using hh
  have halgebra : A - ∑ i, C i = ∑ i, D i := by linarith only [haxial, hsum]
  have hloc : LocallyIntegrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p.2) μ :=
    (hf.memLp.comp_snd (volume.restrict (Ioo (0 : ℝ) 1))).locallyIntegrable
      (by norm_num)
  have hA := integrable_face_test_weight hloc (fun p => p.1 ^ d)
    (fun p => fderiv ℝ ψ p (1, 0)) (continuous_fst.pow _)
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hψc.fderiv_apply (𝕜 := ℝ) (1, 0))
  have hC (i : Fin d) : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      f p.2 * (p.1 ^ (d - 1) * p.2 i) *
        fderiv ℝ ψ p (0, EuclideanSpace.single i 1)) μ := by
    exact integrable_face_test_weight hloc _ _
      ((continuous_fst.pow _).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        continuous_snd))
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hψc.fderiv_apply (𝕜 := ℝ) (0, EuclideanSpace.single i 1))
  have hD (i : Fin d) : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      hf.weakGrad p.2 i * (p.1 ^ (d - 1) * p.2 i) * ψ p) μ := by
    exact integrable_face_test_weight
      (((hf.weakGrad_component_memLp i).comp_snd
        (volume.restrict (Ioo (0 : ℝ) 1))).locallyIntegrable (by norm_num)) _ _
      ((continuous_fst.pow _).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        continuous_snd)) hψ.continuous hψc
  have hleft : (∫ p, f p.2 * (p.1 ^ d * fderiv ℝ ψ p (1, 0) -
      p.1 ^ (d - 1) * ∑ i : Fin d, p.2 i *
        fderiv ℝ ψ p (0, EuclideanSpace.single i 1)) ∂μ) = A - ∑ i, C i := by
    have heq (p : ℝ × EuclideanSpace ℝ (Fin d)) :
        f p.2 * (p.1 ^ d * fderiv ℝ ψ p (1, 0) -
          p.1 ^ (d - 1) * ∑ i : Fin d, p.2 i *
            fderiv ℝ ψ p (0, EuclideanSpace.single i 1)) =
          f p.2 * p.1 ^ d * fderiv ℝ ψ p (1, 0) -
            ∑ i : Fin d, f p.2 * (p.1 ^ (d - 1) * p.2 i) *
              fderiv ℝ ψ p (0, EuclideanSpace.single i 1) := by
      simp only [mul_sub, Finset.mul_sum, mul_assoc]
    simp_rw [heq]
    rw [integral_sub hA (integrable_finsetSum _ (fun i _ => hC i)),
      integral_finsetSum _ (fun i _ => hC i)]
  have hright : (∫ p, p.1 ^ (d - 1) *
      (∑ i : Fin d, p.2 i * hf.weakGrad p.2 i) * ψ p ∂μ) = ∑ i, D i := by
    have heq (p : ℝ × EuclideanSpace ℝ (Fin d)) :
        p.1 ^ (d - 1) * (∑ i : Fin d, p.2 i * hf.weakGrad p.2 i) * ψ p =
          ∑ i : Fin d, hf.weakGrad p.2 i * (p.1 ^ (d - 1) * p.2 i) * ψ p := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [heq]
    rw [integral_finsetSum _ (fun i _ => hD i)]
  exact hleft.trans (halgebra.trans hright.symm)

end DeGiorgi
end
