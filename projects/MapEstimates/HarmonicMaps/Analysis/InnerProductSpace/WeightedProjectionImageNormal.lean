/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.InnerProductSpace.WeightedProjectionImage

/-!
# Normal derivatives of finite weighted projection image maps

The normal estimate retains the identity
contribution when the nonnegative weights sum to less than one. No full-coverage
identity or smallness assumption is used. Affine offsets need only a norm bound
for this normal estimate; their perpendicularity is needed by the separate
horizontal estimate.
-/
open ContinuousLinearMap
noncomputable section
namespace Submodule
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Submodule ℝ E) [P.HasOrthogonalProjection]
  (Q : ι → Submodule ℝ E) [∀ i, (Q i).HasOrthogonalProjection]

/-- A partial weighted projection image has a linear normal differential bound.
The old normal derivative survives with coefficient `1 - Σ φᵢ`; cutoff
derivatives are charged against the actual normal affine displacement. -/
theorem norm_starProjection_orthogonal_fderiv_weighted_image_le_uniform
    (s : Finset ι) (φ : ι → E → ℝ) (b : ι → E)
    {γ ε r M : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hgap : ∀ i ∈ s, ‖P.starProjection - (Q i).starProjection‖ ≤ γ)
    (hbn : ∀ i ∈ s, ‖b i‖ ≤ γ * r) {z v n : E}
    (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) z)
    (hφ_nonneg : ∀ i ∈ s, 0 ≤ φ i z) (hsum : ∑ i ∈ s, φ i z ≤ 1)
    (hcut : r * ∑ i ∈ s, ‖fderiv ℝ (φ i) z‖ ≤ M)
    (hz : ‖P.starProjection z‖ ≤ r) (hzn : ‖z - P.starProjection z‖ ≤ ε * r)
    (hv : v ∈ P) (hn : n ∈ Pᗮ) (hnn : ‖n‖ ≤ ε * ‖v‖) :
    ‖Pᗮ.starProjection (fderiv ℝ
        (fun y => y + ∑ i ∈ s, φ i y • ((Q i).starProjection y + b i - y)) z (v + n))‖ ≤
      (ε + γ + γ ^ 2 * ε +
        M * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε)) * ‖v‖ := by
  let A (i : ι) : E →L[ℝ] E := (Q i).starProjection - ContinuousLinearMap.id ℝ E
  let e (i : ι) (y : E) := A i y + b i
  have he (i : ι) (y : E) : e i y = (Q i).starProjection y + b i - y := by
    simp only [e, A, sub_apply, id_apply]
    abel
  have hde (i : ι) : DifferentiableAt ℝ (e i) z := (A i).differentiableAt.add_const (b i)
  have hd (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (fun y => φ i y • e i y) z :=
    (hφ i hi).smul (hde i)
  have hPvn : Pᗮ.starProjection (v + n) = n := by
    rw [map_add, P.starProjection_orthogonal_val, P.starProjection_eq_self_iff.mpr hv,
      sub_self, Pᗮ.starProjection_eq_self_iff.mpr hn, zero_add]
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
  have hPA (i : ι) : Pᗮ.starProjection (A i (v + n)) =
      Pᗮ.starProjection ((Q i).starProjection (v + n)) - n := by
    dsimp only [A]
    rw [sub_apply, id_apply, map_sub, hPvn]
  have hterm (i : ι) : Pᗮ.starProjection
      (φ i z • A i (v + n) + fderiv ℝ (φ i) z (v + n) • e i z) =
      φ i z • (Pᗮ.starProjection ((Q i).starProjection (v + n)) - n) +
        fderiv ℝ (φ i) z (v + n) • Pᗮ.starProjection (e i z) := by
    rw [map_add, map_smul, map_smul, hPA]
  have hsplit : Pᗮ.starProjection (fderiv ℝ
      (fun y => y + ∑ i ∈ s, φ i y • e i y) z (v + n)) =
      (1 - ∑ i ∈ s, φ i z) • n +
        (∑ i ∈ s, φ i z • Pᗮ.starProjection ((Q i).starProjection (v + n))) +
        ∑ i ∈ s, fderiv ℝ (φ i) z (v + n) • Pᗮ.starProjection (e i z) := by
    rw [hD, map_add, hPvn, map_sum]
    simp only [hterm, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_smul, sub_smul, one_smul]
    abel
  have hnorm : ‖v + n‖ ≤ (1 + ε) * ‖v‖ := by
    calc
      _ ≤ ‖v‖ + ‖n‖ := norm_add_le _ _
      _ ≤ ‖v‖ + ε * ‖v‖ := add_le_add le_rfl hnn
      _ = _ := by ring
  have hgap_sq (i : ι) (hi : i ∈ s) :
      ‖P.starProjection - (Q i).starProjection‖ ^ 2 ≤ γ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hgap i hi) 2
  have hnormal (i : ι) (hi : i ∈ s) :
      ‖Pᗮ.starProjection ((Q i).starProjection (v + n))‖ ≤
        (γ + γ ^ 2 * ε) * ‖v‖ := by
    calc
      _ ≤ ‖P.starProjection - (Q i).starProjection‖ * ‖v‖ +
          ‖P.starProjection - (Q i).starProjection‖ ^ 2 * ‖n‖ := by
        simpa only [add_zero, norm_zero] using
          P.norm_starProjection_orthogonal_affine_le (Q i) hv hn (0 : E)
      _ ≤ γ * ‖v‖ + γ ^ 2 * (ε * ‖v‖) := add_le_add
        (mul_le_mul_of_nonneg_right (hgap i hi) (norm_nonneg _))
        (mul_le_mul (hgap_sq i hi) hnn (norm_nonneg _) (sq_nonneg γ))
      _ = _ := by ring
  have hdisplacement (i : ι) (hi : i ∈ s) :
      ‖Pᗮ.starProjection (e i z)‖ ≤ (2 * γ + (1 + γ ^ 2) * ε) * r := by
    have ha : ‖Pᗮ.starProjection ((Q i).starProjection z + b i)‖ ≤
        ‖P.starProjection - (Q i).starProjection‖ * ‖P.starProjection z‖ +
          ‖P.starProjection - (Q i).starProjection‖ ^ 2 *
            ‖z - P.starProjection z‖ + ‖b i‖ := by
      simpa only [add_sub_cancel] using
        P.norm_starProjection_orthogonal_affine_le (Q i)
          (v := P.starProjection z) (n := z - P.starProjection z)
          (by simp) (P.sub_starProjection_mem_orthogonal z) (b i)
    calc
      _ = ‖Pᗮ.starProjection ((Q i).starProjection z + b i) -
          Pᗮ.starProjection z‖ := by rw [he, map_sub]
      _ ≤ ‖Pᗮ.starProjection ((Q i).starProjection z + b i)‖ +
          ‖Pᗮ.starProjection z‖ := norm_sub_le _ _
      _ ≤ (‖P.starProjection - (Q i).starProjection‖ * ‖P.starProjection z‖ +
          ‖P.starProjection - (Q i).starProjection‖ ^ 2 *
            ‖z - P.starProjection z‖ + ‖b i‖) + ‖z - P.starProjection z‖ := by
        exact add_le_add ha (by rw [P.starProjection_orthogonal_val])
      _ ≤ (γ * r + γ ^ 2 * (ε * r) + γ * r) + ε * r :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul (hgap i hi) hz (norm_nonneg _) hγ)
          (mul_le_mul (hgap_sq i hi) hzn (norm_nonneg _) (sq_nonneg γ))) (hbn i hi)) hzn
      _ = _ := by ring
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, φ i z := Finset.sum_nonneg hφ_nonneg
  have hold : ‖(1 - ∑ i ∈ s, φ i z) • n‖ ≤ ε * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsum)]
    calc
      _ ≤ 1 * ‖n‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ ε * ‖v‖ := by simpa only [one_mul] using hnn
  have hweighted :
      ‖∑ i ∈ s, φ i z • Pᗮ.starProjection ((Q i).starProjection (v + n))‖ ≤
        (γ + γ ^ 2 * ε) * ‖v‖ := by
    calc
      _ ≤ ∑ i ∈ s, ‖φ i z • Pᗮ.starProjection ((Q i).starProjection (v + n))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ s, φ i z * ((γ + γ ^ 2 * ε) * ‖v‖) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg i hi)]
        exact mul_le_mul_of_nonneg_left (hnormal i hi) (hφ_nonneg i hi)
      _ = (∑ i ∈ s, φ i z) * ((γ + γ ^ 2 * ε) * ‖v‖) := by rw [Finset.sum_mul]
      _ ≤ 1 * ((γ + γ ^ 2 * ε) * ‖v‖) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = _ := one_mul _
  have hcutoff :
      ‖∑ i ∈ s, fderiv ℝ (φ i) z (v + n) • Pᗮ.starProjection (e i z)‖ ≤
        M * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε) * ‖v‖ := by
    calc
      _ ≤ ∑ i ∈ s, ‖fderiv ℝ (φ i) z (v + n) • Pᗮ.starProjection (e i z)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ‖fderiv ℝ (φ i) z‖ * ((1 + ε) * ‖v‖) *
          ((2 * γ + (1 + γ ^ 2) * ε) * r) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul]
        exact mul_le_mul
          ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
          (hdisplacement i hi) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (by positivity))
      _ = (r * ∑ i ∈ s, ‖fderiv ℝ (φ i) z‖) *
          ((1 + ε) * (2 * γ + (1 + γ ^ 2) * ε) * ‖v‖) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring
      _ ≤ M * ((1 + ε) * (2 * γ + (1 + γ ^ 2) * ε) * ‖v‖) :=
        mul_le_mul_of_nonneg_right hcut (by positivity)
      _ = _ := by ring
  simp only [← he]
  rw [hsplit]
  calc
    _ ≤ ‖(1 - ∑ i ∈ s, φ i z) • n‖ +
        ‖∑ i ∈ s, φ i z • Pᗮ.starProjection ((Q i).starProjection (v + n))‖ +
        ‖∑ i ∈ s, fderiv ℝ (φ i) z (v + n) • Pᗮ.starProjection (e i z)‖ := norm_add₃_le
    _ ≤ ε * ‖v‖ + (γ + γ ^ 2 * ε) * ‖v‖ +
        M * (1 + ε) * (2 * γ + (1 + γ ^ 2) * ε) * ‖v‖ :=
      add_le_add (add_le_add hold hweighted) hcutoff
    _ = _ := by ring

end Submodule
