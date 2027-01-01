/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.InnerProductSpace.ProjectionPerturbation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Horizontal estimates for finite weighted projection image maps

The actual ambient map is `σ(z) = z + Σ φᵢ(z)(Qᵢz + bᵢ - z)`.
It equals the identity wherever all cutoffs vanish. Its horizontal displacement
and differential have quadratic plane-gap terms and linear mixed terms involving
the old normal displacement or slope. No partition identity or fixed-point
inference is used in these estimates.
-/
open ContinuousLinearMap
noncomputable section
namespace Submodule
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Submodule ℝ E) [P.HasOrthogonalProjection]
  (Q : ι → Submodule ℝ E) [∀ i, (Q i).HasOrthogonalProjection]

/-- Horizontal displacement of the actual finite weighted projection image map. -/
theorem norm_starProjection_weighted_displacement_le
    (s : Finset ι) (φ : ι → E → ℝ) (b : ι → E)
    (hb : ∀ i ∈ s, b i ∈ (Q i)ᗮ) (z : E) :
    ‖P.starProjection ((z + ∑ i ∈ s, φ i z • ((Q i).starProjection z + b i - z)) - z)‖ ≤
      ∑ i ∈ s, |φ i z| *
        (‖P.starProjection - (Q i).starProjection‖ ^ 2 * ‖P.starProjection z‖ +
          ‖P.starProjection - (Q i).starProjection‖ * (‖z - P.starProjection z‖ + ‖b i‖)) := by
  simp only [add_sub_cancel_left, map_sum, map_smul]
  apply (norm_sum_le s _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (P.norm_starProjection_affine_displacement_le (Q i) z (hb i hi)) (abs_nonneg _)

/-- The horizontal differential of a weighted image map retains the square gain
on tangential vectors. Cutoff derivatives are charged against the actual horizontal
projection displacement. This also applies in transition regions without full coverage. -/
theorem norm_starProjection_fderiv_weighted_image_sub_le
    (s : Finset ι) (φ : ι → E → ℝ) (b : ι → E)
    (hb : ∀ i ∈ s, b i ∈ (Q i)ᗮ) {z : E}
    (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) z)
    {v n : E} (hv : v ∈ P) (hn : n ∈ Pᗮ) :
    ‖P.starProjection (fderiv ℝ
        (fun y => y + ∑ i ∈ s, φ i y • ((Q i).starProjection y + b i - y)) z (v + n)) - v‖ ≤
      ∑ i ∈ s,
        (|φ i z| * (‖P.starProjection - (Q i).starProjection‖ ^ 2 * ‖v‖ +
          ‖P.starProjection - (Q i).starProjection‖ * ‖n‖) +
        ‖fderiv ℝ (φ i) z‖ * ‖v + n‖ *
          (‖P.starProjection - (Q i).starProjection‖ ^ 2 * ‖P.starProjection z‖ +
            ‖P.starProjection - (Q i).starProjection‖ *
              (‖z - P.starProjection z‖ + ‖b i‖))) := by
  let A (i : ι) : E →L[ℝ] E := (Q i).starProjection - ContinuousLinearMap.id ℝ E
  let e (i : ι) (y : E) := A i y + b i
  have he (i : ι) (y : E) : e i y = (Q i).starProjection y + b i - y := by
    simp only [e, A, sub_apply, id_apply]
    abel
  have hde (i : ι) : DifferentiableAt ℝ (e i) z := (A i).differentiableAt.add_const (b i)
  have hd (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (fun y => φ i y • e i y) z :=
    (hφ i hi).smul (hde i)
  have hPvn : P.starProjection (v + n) = v := by
    rw [map_add, P.starProjection_eq_self_iff.mpr hv,
      P.starProjection_apply_eq_zero_iff.mpr hn, add_zero]
  have hD : fderiv ℝ
      (fun y => y + ∑ i ∈ s, φ i y • e i y) z (v + n) =
      (v + n) + ∑ i ∈ s,
        (φ i z • A i (v + n) + fderiv ℝ (φ i) z (v + n) • e i z) := by
    rw [fderiv_fun_add differentiableAt_fun_id (DifferentiableAt.fun_sum hd),
      fderiv_fun_id, fderiv_fun_sum hd, add_apply, id_apply, sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [fderiv_fun_smul (hφ i hi) (hde i)]
    change (φ i z • fderiv ℝ (fun y => A i y + b i) z +
      (fderiv ℝ (φ i) z).smulRight (e i z)) (v + n) = _
    rw [fderiv_add_const, (A i).fderiv]
    rfl
  simp only [← he]
  rw [hD, map_add, hPvn, add_sub_cancel_left, map_sum]
  apply (norm_sum_le s _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [map_add, map_smul, map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := P.norm_starProjection_affine_sub_le (Q i) hv hn (b := 0) (zero_mem _)
    simpa only [A, sub_apply, id_apply, map_sub, hPvn,
      add_zero, norm_zero] using h
  · apply mul_le_mul
    · exact le_opNorm _ _
    · simpa only [he] using P.norm_starProjection_affine_displacement_le (Q i) z (hb i hi)
    · exact norm_nonneg _
    · positivity

/-- Uniform horizontal differential bound at scale `r`. It is quadratic when
both the plane gap `δ` and the old normal height/slope `ε` have the same order.
The cutoff budget is dimensionless: `r * Σ ‖Dφᵢ‖ ≤ M`. -/
theorem norm_starProjection_fderiv_weighted_image_sub_le_uniform
    (s : Finset ι) (φ : ι → E → ℝ) (b : ι → E)
    {δ ε r M : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hb : ∀ i ∈ s, b i ∈ (Q i)ᗮ)
    (hgap : ∀ i ∈ s, ‖P.starProjection - (Q i).starProjection‖ ≤ δ)
    (hbn : ∀ i ∈ s, ‖b i‖ ≤ δ * r) {z v n : E}
    (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) z)
    (hsum : ∑ i ∈ s, |φ i z| ≤ 1)
    (hcut : r * ∑ i ∈ s, ‖fderiv ℝ (φ i) z‖ ≤ M)
    (hz : ‖P.starProjection z‖ ≤ r) (hzn : ‖z - P.starProjection z‖ ≤ ε * r)
    (hv : v ∈ P) (hn : n ∈ Pᗮ) (hnn : ‖n‖ ≤ ε * ‖v‖) :
    ‖P.starProjection (fderiv ℝ
        (fun y => y + ∑ i ∈ s, φ i y • ((Q i).starProjection y + b i - y)) z (v + n)) - v‖ ≤
      (δ ^ 2 + δ * ε + M * (1 + ε) * (2 * δ ^ 2 + δ * ε)) * ‖v‖ := by
  have hnorm : ‖v + n‖ ≤ (1 + ε) * ‖v‖ := by
    calc
      _ ≤ ‖v‖ + ‖n‖ := norm_add_le _ _
      _ ≤ ‖v‖ + ε * ‖v‖ := add_le_add le_rfl hnn
      _ = _ := by ring
  have hbase (i : ι) (hi : i ∈ s) :
      ‖P.starProjection - (Q i).starProjection‖ ^ 2 * ‖v‖ +
        ‖P.starProjection - (Q i).starProjection‖ * ‖n‖ ≤
      (δ ^ 2 + δ * ε) * ‖v‖ := by
    calc
      _ ≤ δ ^ 2 * ‖v‖ + δ * (ε * ‖v‖) := by
        gcongr
        exacts [hgap i hi, hgap i hi]
      _ = _ := by ring
  have hdisp (i : ι) (hi : i ∈ s) :
      ‖P.starProjection - (Q i).starProjection‖ ^ 2 * ‖P.starProjection z‖ +
        ‖P.starProjection - (Q i).starProjection‖ * (‖z - P.starProjection z‖ + ‖b i‖) ≤
      (2 * δ ^ 2 + δ * ε) * r := by
    calc
      _ ≤ δ ^ 2 * r + δ * (ε * r + δ * r) := by
        gcongr
        exacts [hgap i hi, hgap i hi, hbn i hi]
      _ = _ := by ring
  apply (P.norm_starProjection_fderiv_weighted_image_sub_le Q s φ b hb hφ hv hn).trans
  calc
    _ ≤ ∑ i ∈ s, (|φ i z| * ((δ ^ 2 + δ * ε) * ‖v‖) +
        ‖fderiv ℝ (φ i) z‖ * ((1 + ε) * ‖v‖) * ((2 * δ ^ 2 + δ * ε) * r)) := by
      apply Finset.sum_le_sum
      intro i hi
      gcongr
      · exact hbase i hi
      · exact hdisp i hi
    _ = (∑ i ∈ s, |φ i z|) * ((δ ^ 2 + δ * ε) * ‖v‖) +
        (r * ∑ i ∈ s, ‖fderiv ℝ (φ i) z‖) *
          ((1 + ε) * (2 * δ ^ 2 + δ * ε) * ‖v‖) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      ring
    _ ≤ 1 * ((δ ^ 2 + δ * ε) * ‖v‖) +
        M * ((1 + ε) * (2 * δ ^ 2 + δ * ε) * ‖v‖) := by gcongr
    _ = _ := by ring

end Submodule
