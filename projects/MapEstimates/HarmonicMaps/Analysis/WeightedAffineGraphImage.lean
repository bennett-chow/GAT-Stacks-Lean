/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.GraphImageReset
import HarmonicMaps.Analysis.WeightedAffineMaps

/-!
# A finite weighted affine image produces a local C² graph

For actual finite affine maps and smooth cutoffs, the ambient map is
`σ(z) = z + Σ φᵢ(z)(Aᵢz+bᵢ-z)`. It is the identity off the cutoffs.
Closeness to the horizontal projection and cutoff derivative budgets imply a
new image graph. On the full-coverage region its derivative bounds reset,
independently of the particular previous bounds below the fixed threshold one.
The scaled theorem also controls the transition region and only compares planes
on closed active supports. Global covers and stage induction remain separate.
-/
open Set ContinuousLinearMap
open scoped NNReal
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A scaled finite weighted affine image is a graph on its exact horizontal
image. Affine comparisons are required only on closed active supports. The
same graph has reset bounds on full coverage and pointwise rough jet bounds
elsewhere; no new inverse or extension is used for the rough bounds. -/
theorem exists_contDiffOn_graph_weighted_affine_image_at_scale
    (s : Finset ι) (φ : ι → E × F → ℝ)
    (L : ι → (E × F) →L[ℝ] E × F) (b : ι → E × F)
    {u : E → F} {U A : Set E} {δ M c : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hφ : ∀ i ∈ s, ContDiff ℝ 2 (φ i))
    (hc : c < 1) (hbudget : (1 + 3 * M) * δ ≤ c)
    (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hu2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 / r)
    (hweight : ∀ x ∈ U, ∑ i ∈ s, |φ i (x, u x)| ≤ 1)
    (hcut₁ : ∀ x ∈ U, r * ∑ i ∈ s, ‖fderiv ℝ (φ i) (x, u x)‖ ≤ M)
    (hcut₂ : ∀ x ∈ U, r ^ 2 * ∑ i ∈ s,
      ‖fderiv ℝ (fderiv ℝ (φ i)) (x, u x)‖ ≤ M)
    (hlinear : ∀ x ∈ U, ∀ i ∈ s, (x, u x) ∈ tsupport (φ i) →
      ‖L i - (ContinuousLinearMap.fst ℝ E F).prod 0‖ ≤ δ)
    (haffine : ∀ x ∈ U, ∀ i ∈ s, (x, u x) ∈ tsupport (φ i) →
      ‖L i (x, u x) + b i - (x, 0)‖ ≤ (δ : ℝ) * r)
    (hcover : ∀ x ∈ A, ∀ᶠ z in nhds (x, u x), ∑ i ∈ s, φ i z = 1) :
    let σ := fun z : E × F => z + ∑ i ∈ s, φ i z • (L i z + b i - z)
    let H := fun x => (σ (x, u x)).1
    ∃ g : E → F, ContDiffOn ℝ 2 g (H '' U) ∧
      (fun x => σ (x, u x)) '' U = (H '' U).graphOn g ∧
      (∀ x ∈ U, g (H x) = (σ (x, u x)).2) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      (∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
        2 * (c : ℝ) / (r * (1 - (c : ℝ)) ^ 3)) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ (δ : ℝ) * r) ∧
      (∀ x ∈ U, ‖H x - x‖ ≤ (δ : ℝ) * r) ∧
      LipschitzOnWith c (fun x => H x - x) U ∧
      (∀ x ∈ U, dist (σ (x, u x)) (x, u x) ≤ (δ : ℝ) * r + ‖u x‖) ∧
      InjOn (fun x => σ (x, u x)) U ∧ IsOpen (H '' U) ∧
      (∀ (a : E) (t : ℝ), 0 ≤ t → Metric.closedBall a t ⊆ U →
        Metric.closedBall (H a) ((1 - (c : ℝ)) * t) ⊆ H '' U) ∧
      (∀ x ∈ U, ‖g (H x)‖ ≤ 2 * ‖u x‖ + (δ : ℝ) * r) ∧
      ∀ x ∈ U,
        let B := ‖u x‖ / r
        let S := ‖fderiv ℝ u x‖
        let J := r * ‖fderiv ℝ (fderiv ℝ u) x‖
        let K := (1 - (c : ℝ))⁻¹
        let V₁ := 2 * S + (M : ℝ) * B + c
        let H₂ := (c : ℝ) * (1 + J)
        let V₂ := 2 * J + 2 * (M : ℝ) * S + (M : ℝ) * (1 + J) * B + H₂
        ‖fderiv ℝ g (H x)‖ ≤ V₁ * K ∧
          r * ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤ V₁ * H₂ * K ^ 3 + V₂ * K ^ 2 := by
  let P : (E × F) →L[ℝ] E × F := (ContinuousLinearMap.fst ℝ E F).prod 0
  let e (z : E × F) := ∑ i ∈ s, φ i z • ((L i - P) z + b i)
  let σ (z : E × F) := z + ∑ i ∈ s, φ i z • (L i z + b i - z)
  let χ (z : E × F) := ∑ i ∈ s, φ i z
  have hec : ContDiff ℝ 2 e := ContDiff.sum fun i hi =>
    (hφ i hi).smul ((L i - P).contDiff.add contDiff_const)
  have hχc : ContDiff ℝ 2 χ := ContDiff.sum hφ
  have hcR : (1 + 3 * (M : ℝ)) * (δ : ℝ) ≤ c := by exact_mod_cast hbudget
  have hcut1 (x : E) (hx : x ∈ U) :
      ∑ i ∈ s, ‖fderiv ℝ (φ i) (x, u x)‖ ≤ (M : ℝ) / r := by
    apply (le_div_iff₀ hr).mpr
    simpa only [mul_comm r] using hcut₁ x hx
  have hcut2 (x : E) (hx : x ∈ U) :
      ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (φ i)) (x, u x)‖ ≤ (M : ℝ) / r ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    simpa only [mul_comm (r ^ 2)] using hcut₂ x hx
  have heaff (x : E) (hx : x ∈ U) (i : ι) (hi : i ∈ s)
      (ha : (x, u x) ∈ tsupport (φ i)) :
      ‖(L i - P) (x, u x) + b i‖ ≤ (δ : ℝ) * r := by
    convert haffine x hx i hi ha using 2
    simp only [sub_apply, P, prod_apply, coe_fst', zero_apply]
    abel
  have hinactive (x : E) (i : ι) (hi : (x, u x) ∉ tsupport (φ i)) :
      φ i (x, u x) = 0 ∧ fderiv ℝ (φ i) (x, u x) = 0 ∧
        fderiv ℝ (fderiv ℝ (φ i)) (x, u x) = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hi, fderiv_of_notMem_tsupport ℝ hi,
      fderiv_of_notMem_tsupport ℝ (fun h => hi (tsupport_fderiv_subset ℝ h))⟩
  have he0 (x : E) (hx : x ∈ U) : ‖e (x, u x)‖ ≤ (δ : ℝ) * r := by
    calc
      _ ≤ ∑ i ∈ s, ‖φ i (x, u x) • ((L i - P) (x, u x) + b i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, |φ i (x, u x)| * ‖(L i - P) (x, u x) + b i‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ s, |φ i (x, u x)| * ((δ : ℝ) * r) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases ha : (x, u x) ∈ tsupport (φ i)
        · exact mul_le_mul_of_nonneg_left (heaff x hx i hi ha) (abs_nonneg _)
        · simp only [(hinactive x i ha).1, abs_zero, zero_mul, le_refl]
      _ = (∑ i ∈ s, |φ i (x, u x)|) * ((δ : ℝ) * r) := (Finset.sum_mul ..).symm
      _ ≤ 1 * ((δ : ℝ) * r) :=
        mul_le_mul_of_nonneg_right (hweight x hx) (by positivity)
      _ = _ := one_mul _
  have he1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ e (x, u x)‖ ≤ c := by
    apply (norm_fderiv_sum_smul_affine_le s φ (fun i => L i - P) b
      (fun i hi => (hφ i hi).differentiable (by norm_num) (x, u x))).trans
    calc
      _ ≤ ∑ i ∈ s, (|φ i (x, u x)| * (δ : ℝ) +
          ‖fderiv ℝ (φ i) (x, u x)‖ * ((δ : ℝ) * r)) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases ha : (x, u x) ∈ tsupport (φ i)
        · exact add_le_add
            (mul_le_mul_of_nonneg_left (hlinear x hx i hi ha) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (heaff x hx i hi ha) (norm_nonneg _))
        · simp only [(hinactive x i ha).1, (hinactive x i ha).2.1, abs_zero,
            norm_zero, zero_mul, le_refl]
      _ = (∑ i ∈ s, |φ i (x, u x)|) * (δ : ℝ) +
          (∑ i ∈ s, ‖fderiv ℝ (φ i) (x, u x)‖) * ((δ : ℝ) * r) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 1 * (δ : ℝ) + ((M : ℝ) / r) * ((δ : ℝ) * r) := by
        gcongr
        · exact hweight x hx
        · exact hcut1 x hx
      _ = (1 + (M : ℝ)) * δ := by field_simp
      _ ≤ (1 + 3 * (M : ℝ)) * δ := by gcongr; nlinarith [M.coe_nonneg]
      _ ≤ c := hcR
  have he2 (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fderiv ℝ e) (x, u x)‖ ≤ (c : ℝ) / r := by
    apply (norm_fderiv_fderiv_sum_smul_affine_le s φ (fun i => L i - P) b hφ
      (x, u x)).trans
    calc
      _ ≤ ∑ i ∈ s, (2 * ‖fderiv ℝ (φ i) (x, u x)‖ * (δ : ℝ) +
          ‖fderiv ℝ (fderiv ℝ (φ i)) (x, u x)‖ * ((δ : ℝ) * r)) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases ha : (x, u x) ∈ tsupport (φ i)
        · exact add_le_add
            (mul_le_mul_of_nonneg_left (hlinear x hx i hi ha) (by positivity))
            (mul_le_mul_of_nonneg_left (heaff x hx i hi ha)
              (norm_nonneg (fderiv ℝ (fderiv ℝ (φ i)) (x, u x))))
        · simp only [(hinactive x i ha).2.1, (hinactive x i ha).2.2, norm_zero,
            ContinuousLinearMap.opNorm_zero,
            mul_zero, zero_mul, le_refl]
      _ = 2 * (∑ i ∈ s, ‖fderiv ℝ (φ i) (x, u x)‖) * (δ : ℝ) +
          (∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (φ i)) (x, u x)‖) * ((δ : ℝ) * r) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * ((M : ℝ) / r) * (δ : ℝ) + ((M : ℝ) / r ^ 2) * ((δ : ℝ) * r) := by
        gcongr
        · exact hcut1 x hx
        · exact hcut2 x hx
      _ = (3 * (M : ℝ) * δ) / r := by field_simp; ring
      _ ≤ (c : ℝ) / r := by gcongr; nlinarith [δ.coe_nonneg, hcR]
  let R : E → E × F := fun x => (x, u x)
  have hR : ContDiffOn ℝ 2 R U := contDiffOn_id.prodMk hu
  have hRa (x : E) (hx : x ∈ U) : ContDiffAt ℝ 2 R x := hR.contDiffAt (hU.mem_nhds hx)
  have hR1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ R x‖ ≤ 1 := by
    have hd := differentiableAt_id.fderiv_prodMk
      ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
    simp only [id_eq, fderiv_id] at hd
    rw [hd, opNorm_prod, Prod.norm_def]
    exact max_le ContinuousLinearMap.norm_id_le (hu1 x hx)
  have hR2 (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    apply opNorm_le_bound _ (by positivity)
    intro w
    have heq := contDiffAt_id.fderiv_fderiv_prodMk_apply
      (hu.contDiffAt (hU.mem_nhds hx)) v w
    simp only [id_eq] at heq
    rw [heq]
    have hid : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun _ => fderiv_id
    change ‖(fderiv ℝ (fderiv ℝ (id : E → E)) x v w,
      fderiv ℝ (fderiv ℝ u) x v w)‖ ≤ _
    rw [hid, fderiv_const_apply]
    simpa only [zero_apply, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using
      le_opNorm₂ (fderiv ℝ (fderiv ℝ u) x) v w
  let E₀ : E → E × F := e ∘ R
  have hE : ContDiffOn ℝ 2 E₀ U := hec.comp_contDiffOn hR
  have hE1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ E₀ x‖ ≤ c := by
    rw [fderiv_comp _ (hec.differentiable (by norm_num) _)
      ((hRa x hx).differentiableAt (by norm_num))]
    apply (opNorm_comp_le _ _).trans
    simpa only [mul_one] using mul_le_mul (he1 x hx) (hR1 x hx) (norm_nonneg _) c.coe_nonneg
  have hE2 (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fderiv ℝ E₀) x‖ ≤
        (c : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖) / r := by
    apply ((hRa x hx).norm_fderiv_fderiv_comp_le hec.contDiffAt).trans
    calc
      _ ≤ (c : ℝ) * ‖fderiv ℝ (fderiv ℝ u) x‖ + ((c : ℝ) / r) * 1 ^ 2 := by
        gcongr
        exacts [he1 x hx, hR2 x hx, he2 x hx, hR1 x hx]
      _ = _ := by field_simp; ring
  have hχ1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ χ (R x)‖ ≤ (M : ℝ) / r := by
    rw [fderiv_fun_sum (fun i hi => (hφ i hi).differentiable (by norm_num) (R x))]
    exact (norm_sum_le _ _).trans (hcut1 x hx)
  have hχ2 (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fderiv ℝ χ) (R x)‖ ≤ (M : ℝ) / r ^ 2 :=
    (norm_fderiv_fderiv_sum_le s φ hφ (R x)).trans (hcut2 x hx)
  let θ : E → ℝ := fun x => 1 - χ (R x)
  have hθ : ContDiffOn ℝ 2 θ U := contDiffOn_const.sub (hχc.comp_contDiffOn hR)
  have hθ0 (x : E) (hx : x ∈ U) : |θ x| ≤ 2 := by
    have hχ0 : |χ (R x)| ≤ 1 := (Finset.abs_sum_le_sum_abs _ _).trans (hweight x hx)
    apply (abs_sub 1 (χ (R x))).trans
    norm_num only [abs_one]
    linarith
  have hθ1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ θ x‖ ≤ (M : ℝ) / r := by
    rw [fderiv_const_sub (1 : ℝ)]
    rw [norm_neg]
    change ‖fderiv ℝ (χ ∘ R) x‖ ≤ (M : ℝ) / r
    rw [fderiv_comp _ (hχc.differentiable (by norm_num) _)
      ((hRa x hx).differentiableAt (by norm_num))]
    apply (opNorm_comp_le _ _).trans
    simpa only [mul_one] using
      mul_le_mul (hχ1 x hx) (hR1 x hx) (norm_nonneg _) (by positivity)
  have hθ2 (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fderiv ℝ θ) x‖ ≤
        (M : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖) / r ^ 2 := by
    have heq : fderiv ℝ θ = fun y => -fderiv ℝ (χ ∘ R) y :=
      funext fun _ => fderiv_const_sub (1 : ℝ)
    rw [heq, fderiv_fun_neg, ContinuousLinearMap.opNorm_neg]
    apply ((hRa x hx).norm_fderiv_fderiv_comp_le hχc.contDiffAt).trans
    calc
      _ ≤ ((M : ℝ) / r) * ‖fderiv ℝ (fderiv ℝ u) x‖ + ((M : ℝ) / r ^ 2) * 1 ^ 2 := by
        gcongr
        exacts [hχ1 x hx, hR2 x hx, hχ2 x hx, hR1 x hx]
      _ = _ := by field_simp; ring
  let H : E → E := fun x => x + (E₀ x).1
  let V : E → F := fun x => θ x • u x + (E₀ x).2
  have hHc : ContDiffOn ℝ 2 H U := contDiffOn_id.add hE.fst
  have hVc : ContDiffOn ℝ 2 V U := (hθ.smul hu).add hE.snd
  have hH1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ (fun y => H y - y) x‖ ≤ c := by
    have hid : (fun y => H y - y) = fun y => (E₀ y).1 := by
      funext y
      simp only [H, add_sub_cancel_left]
    rw [hid, fderiv.fst ((hE.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))]
    exact (opNorm_comp_le _ _).trans (by
      simpa only [one_mul] using mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ E F)
        (hE1 x hx) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
  have hHl : LipschitzOnWith c (fun x => H x - x) U :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => ((hHc.sub contDiffOn_id).contDiffAt (hU.mem_nhds hx)).differentiableAt
        (by norm_num)) hH1 hUc
  have hH2 (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fderiv ℝ H) x‖ ≤
        (c : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖) / r := by
    rw [(hE.fst.contDiffAt (hU.mem_nhds hx)).fderiv_fderiv_id_add]
    apply ((hE.contDiffAt (hU.mem_nhds hx)).norm_fderiv_fderiv_clm_comp_le
      (ContinuousLinearMap.fst ℝ E F)).trans
    simpa only [one_mul] using mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ E F)
      (hE2 x hx) (norm_nonneg (fderiv ℝ (fderiv ℝ E₀) x)) (by norm_num : (0 : ℝ) ≤ 1)
  have hEsnd1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ (fun y => (E₀ y).2) x‖ ≤ c := by
    rw [fderiv.snd ((hE.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))]
    exact (opNorm_comp_le _ _).trans (by
      simpa only [one_mul] using mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ E F)
        (hE1 x hx) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))
  have hEsnd2 (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fderiv ℝ (fun y => (E₀ y).2)) x‖ ≤
        (c : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖) / r := by
    apply ((hE.contDiffAt (hU.mem_nhds hx)).norm_fderiv_fderiv_clm_comp_le
      (ContinuousLinearMap.snd ℝ E F)).trans
    simpa only [one_mul] using mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ E F)
      (hE2 x hx) (norm_nonneg (fderiv ℝ (fderiv ℝ E₀) x)) (by norm_num : (0 : ℝ) ≤ 1)
  have hV1 (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ V x‖ ≤ 2 * ‖fderiv ℝ u x‖ + (M : ℝ) * (‖u x‖ / r) + c := by
    have ht := (hθ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hu' := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have hprod : DifferentiableAt ℝ (fun y => θ y • u y) x := ht.smul hu'
    rw [fderiv_fun_add hprod
      ((hE.snd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_fderiv_smul_le ht hu') (hEsnd1 x hx)).trans
    calc
      _ ≤ 2 * ‖fderiv ℝ u x‖ + ((M : ℝ) / r) * ‖u x‖ + c := by
        gcongr
        · exact hθ0 x hx
        · exact hθ1 x hx
      _ = _ := by ring
  have hV2 (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fderiv ℝ V) x‖ ≤
        (2 * (r * ‖fderiv ℝ (fderiv ℝ u) x‖) + 2 * (M : ℝ) * ‖fderiv ℝ u x‖ +
          (M : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖) * (‖u x‖ / r) +
          (c : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖)) / r := by
    have ht := hθ.contDiffAt (hU.mem_nhds hx)
    have hu' := hu.contDiffAt (hU.mem_nhds hx)
    have he := hE.snd.contDiffAt (hU.mem_nhds hx)
    have hprod : ContDiffAt ℝ 2 (fun y => θ y • u y) x := ht.smul hu'
    have hD : ‖fderiv ℝ (fderiv ℝ V) x‖ ≤
        ‖fderiv ℝ (fderiv ℝ (fun y => θ y • u y)) x‖ +
          ‖fderiv ℝ (fderiv ℝ (fun y => (E₀ y).2)) x‖ := by
      have hfun : fderiv ℝ V =ᶠ[nhds x] fun y =>
          fderiv ℝ (fun z => θ z • u z) y + fderiv ℝ (fun z => (E₀ z).2) y := by
        filter_upwards [hprod.eventually (by norm_num), he.eventually (by norm_num)]
          with y hy hy'
        exact fderiv_fun_add (hy.differentiableAt (by norm_num))
          (hy'.differentiableAt (by norm_num))
      rw [hfun.fderiv_eq, fderiv_fun_add
        ((hprod.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((he.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
      exact ContinuousLinearMap.opNorm_add_le
        (f := fderiv ℝ (fderiv ℝ (fun y => θ y • u y)) x)
        (g := fderiv ℝ (fderiv ℝ (fun y => (E₀ y).2)) x)
    apply hD.trans
    apply (add_le_add (ht.norm_fderiv_fderiv_smul_le hu') (hEsnd2 x hx)).trans
    calc
      _ ≤ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ +
          2 * ((M : ℝ) / r) * ‖fderiv ℝ u x‖ +
          ((M : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖) / r ^ 2) * ‖u x‖ +
          (c : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖) / r := by
        gcongr
        exacts [hθ0 x hx, hθ1 x hx, hθ2 x hx]
      _ = _ := by field_simp
  have hσ (x : E) : σ (R x) = (H x, V x) := by
    apply Prod.ext
    · simp only [σ, H, E₀, Function.comp_apply, e, R, Prod.fst_add, Prod.fst_sum,
        Prod.smul_fst, Prod.fst_sub, sub_apply, P, prod_apply, coe_fst', zero_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro i _hi
      congr 1
      abel
    · simp only [σ, V, θ, χ, E₀, Function.comp_apply, e, R, Prod.snd_add, Prod.snd_sum,
        Prod.smul_snd, Prod.snd_sub, sub_apply, P, prod_apply, zero_apply, sub_zero,
        smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
      abel
  have hcore (x : E) (hx : x ∈ A) : V =ᶠ[nhds x] fun y => (E₀ y).2 := by
    have hz := (hRa x (hAU hx)).continuousAt.eventually (hcover x hx)
    filter_upwards [hz] with y hy
    simp only [V, θ, χ, hy, sub_self, zero_smul, zero_add]
  have hcore1 (x : E) (hx : x ∈ A) : ‖fderiv ℝ V x‖ ≤ c := by
    rw [(hcore x hx).fderiv_eq]
    exact hEsnd1 x (hAU hx)
  have hcore2 (x : E) (hx : x ∈ A) : ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ 2 * (c : ℝ) / r := by
    rw [(hcore x hx).fderiv.fderiv_eq]
    apply (hEsnd2 x (hAU hx)).trans
    have hku : r * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 := by
      have h := (le_div_iff₀ hr).mp (hu2 x hx)
      simpa only [one_mul, mul_comm r] using h
    apply div_le_div_of_nonneg_right _ hr.le
    nlinarith [c.coe_nonneg]
  have hcoreH2 (x : E) (hx : x ∈ A) :
      ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ 2 * (c : ℝ) / r := by
    apply (hH2 x (hAU hx)).trans
    have hku : r * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 := by
      have h := (le_div_iff₀ hr).mp (hu2 x hx)
      simpa only [one_mul, mul_comm r] using h
    apply div_le_div_of_nonneg_right _ hr.le
    nlinarith [c.coe_nonneg]
  obtain ⟨g, hg, himage, hparam, hg1, hg2, hinj⟩ :=
    exists_contDiffOn_graph_with_derivative_bounds hU (hHc.prodMk hVc) hHl hc
  have hpos : 0 < 1 - (c : ℝ) := sub_pos.mpr hc
  have hcoe : (((1 - c)⁻¹ : ℝ≥0) : ℝ) = (1 - (c : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_sub hc.le, NNReal.coe_one]
  have hσfun : (fun x => σ (x, u x)) = fun x => (H x, V x) := funext hσ
  have hσpoint (x : E) : σ (x, u x) = (H x, V x) := hσ x
  have hHpoint (x : E) : (σ (x, u x)).1 = H x := congrArg Prod.fst (hσpoint x)
  have hHfun : (fun x => (σ (x, u x)).1) = H := by
    funext x
    exact congrArg Prod.fst (hσ x)
  change ∃ g : E → F, ContDiffOn ℝ 2 g ((fun x => (σ (x, u x)).1) '' U) ∧
      (fun x => σ (x, u x)) '' U = ((fun x => (σ (x, u x)).1) '' U).graphOn g ∧
      (∀ x ∈ U, g ((fun x => (σ (x, u x)).1) x) = (σ (x, u x)).2) ∧
      (∀ x ∈ A, ‖fderiv ℝ g ((fun x => (σ (x, u x)).1) x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      (∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ g) ((fun x => (σ (x, u x)).1) x)‖ ≤
        2 * (c : ℝ) / (r * (1 - (c : ℝ)) ^ 3)) ∧
      (∀ x ∈ A, ‖g ((fun x => (σ (x, u x)).1) x)‖ ≤ (δ : ℝ) * r) ∧
      (∀ x ∈ U, ‖(fun x => (σ (x, u x)).1) x - x‖ ≤ (δ : ℝ) * r) ∧
      LipschitzOnWith c (fun x => (fun x => (σ (x, u x)).1) x - x) U ∧
      (∀ x ∈ U, dist (σ (x, u x)) (x, u x) ≤ (δ : ℝ) * r + ‖u x‖) ∧
      InjOn (fun x => σ (x, u x)) U ∧ IsOpen ((fun x => (σ (x, u x)).1) '' U) ∧
      (∀ (a : E) (t : ℝ), 0 ≤ t → Metric.closedBall a t ⊆ U →
        Metric.closedBall ((fun x => (σ (x, u x)).1) a) ((1 - (c : ℝ)) * t) ⊆
          (fun x => (σ (x, u x)).1) '' U) ∧
      (∀ x ∈ U, ‖g ((fun x => (σ (x, u x)).1) x)‖ ≤
        2 * ‖u x‖ + (δ : ℝ) * r) ∧
      ∀ x ∈ U,
        let B := ‖u x‖ / r
        let S := ‖fderiv ℝ u x‖
        let J := r * ‖fderiv ℝ (fderiv ℝ u) x‖
        let K := (1 - (c : ℝ))⁻¹
        let V₁ := 2 * S + (M : ℝ) * B + c
        let H₂ := (c : ℝ) * (1 + J)
        let V₂ := 2 * J + 2 * (M : ℝ) * S + (M : ℝ) * (1 + J) * B + H₂
        ‖fderiv ℝ g ((fun x => (σ (x, u x)).1) x)‖ ≤ V₁ * K ∧
          r * ‖fderiv ℝ (fderiv ℝ g) ((fun x => (σ (x, u x)).1) x)‖ ≤ V₁ * H₂ * K ^ 3 + V₂ * K ^ 2
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hHfun] using hg
  · simpa only [hHfun, hσfun] using himage
  · intro x hx
    simpa only [hσpoint] using hparam x hx
  · intro x hx
    rw [hHfun]
    apply (hg1 x (hAU hx)).trans
    rw [hcoe, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hcore1 x hx) (inv_nonneg.mpr hpos.le)
  · intro x hx
    rw [hHfun]
    apply (hg2 x (hAU hx)).trans
    rw [hcoe]
    calc
      _ ≤ (c : ℝ) * (2 * (c : ℝ) / r) * ((1 - (c : ℝ))⁻¹) ^ 3 +
          (2 * (c : ℝ) / r) * ((1 - (c : ℝ))⁻¹) ^ 2 := by
        gcongr
        exacts [hcore1 x hx, hcoreH2 x hx, hcore2 x hx]
      _ = _ := by field_simp; ring
  · intro x hx
    rw [hHfun, hparam x (hAU hx), (hcore x hx).eq_of_nhds]
    exact (norm_snd_le (e (x, u x))).trans (he0 x (hAU hx))
  · intro x hx
    rw [hHfun]
    simp only [H, add_sub_cancel_left]
    exact (norm_fst_le (e (x, u x))).trans (he0 x hx)
  · simpa only [hHpoint] using hHl
  · intro x hx
    rw [dist_eq_norm]
    simp only [σ, add_sub_cancel_left]
    calc
      _ ≤ ∑ i ∈ s, ‖φ i (x, u x) • (L i (x, u x) + b i - (x, u x))‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, |φ i (x, u x)| * ‖L i (x, u x) + b i - (x, u x)‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ s, |φ i (x, u x)| * ((δ : ℝ) * r + ‖u x‖) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases ha : (x, u x) ∈ tsupport (φ i)
        · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply (norm_sub_le_norm_sub_add_norm_sub _ (x, 0) _).trans
          simpa only [Prod.mk_sub_mk, sub_self, zero_sub, Prod.norm_def, norm_zero,
            norm_neg, max_eq_right (norm_nonneg _)] using
            add_le_add (haffine x hx i hi ha) (le_refl ‖u x‖)
        · simp only [(hinactive x i ha).1, abs_zero, zero_mul, le_refl]
      _ = (∑ i ∈ s, |φ i (x, u x)|) * ((δ : ℝ) * r + ‖u x‖) := (Finset.sum_mul ..).symm
      _ ≤ 1 * ((δ : ℝ) * r + ‖u x‖) :=
        mul_le_mul_of_nonneg_right (hweight x hx) (by positivity)
      _ = _ := one_mul _
  · simpa only [hσfun] using hinj
  · rw [hHfun]
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
    exact Metric.mem_nhds_iff.mpr ⟨(1 - (c : ℝ)) * t, mul_pos hpos ht,
      Metric.ball_subset_closedBall.trans (hHl.closedBall_subset_image_of_sub_id ht.le hball)⟩
  · intro a t ht hball
    rw [hHfun]
    exact hHl.closedBall_subset_image_of_sub_id ht hball
  · intro x hx
    rw [hHfun, hparam x hx]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right (hθ0 x hx) (norm_nonneg _))
      ((norm_snd_le (e (x, u x))).trans (he0 x hx))
  · intro x hx
    dsimp only
    rw [hHpoint]
    constructor
    · apply (hg1 x hx).trans
      rw [hcoe]
      exact mul_le_mul_of_nonneg_right (hV1 x hx) (inv_nonneg.mpr hpos.le)
    · apply (mul_le_mul_of_nonneg_left (hg2 x hx) hr.le).trans
      rw [hcoe]
      calc
        _ ≤ r * ((2 * ‖fderiv ℝ u x‖ + (M : ℝ) * (‖u x‖ / r) + c) *
            ((c : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖) / r) *
            ((1 - (c : ℝ))⁻¹) ^ 3 +
            ((2 * (r * ‖fderiv ℝ (fderiv ℝ u) x‖) + 2 * (M : ℝ) * ‖fderiv ℝ u x‖ +
              (M : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖) * (‖u x‖ / r) +
              (c : ℝ) * (1 + r * ‖fderiv ℝ (fderiv ℝ u) x‖)) / r) *
            ((1 - (c : ℝ))⁻¹) ^ 2) := by
          gcongr
          exacts [hV1 x hx, hH2 x hx, hV2 x hx]
        _ = _ := by field_simp

/-- A finite weighted affine image of a local graph, with a genuine new graph and
uniform C² reset on the full-coverage parameter set. All cutoff and affine-error
bounds are imposed on the actual input graph. Products use their maximum norm. -/
theorem exists_contDiffOn_graph_weighted_affine_image
    (s : Finset ι) (φ : ι → E × F → ℝ)
    (L : ι → (E × F) →L[ℝ] E × F) (b : ι → E × F)
    {u : E → F} {U A : Set E} {δ M c : ℝ≥0}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hφ : ∀ i ∈ s, ContDiff ℝ 2 (φ i))
    (hc : c < 1) (hbudget : (1 + 3 * M) * δ ≤ c)
    (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hu2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1)
    (hweight : ∀ x ∈ U, ∑ i ∈ s, |φ i (x, u x)| ≤ 1)
    (hcut₁ : ∀ x ∈ U, ∑ i ∈ s, ‖fderiv ℝ (φ i) (x, u x)‖ ≤ M)
    (hcut₂ : ∀ x ∈ U, ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (φ i)) (x, u x)‖ ≤ M)
    (hlinear : ∀ i ∈ s,
      ‖L i - (ContinuousLinearMap.fst ℝ E F).prod 0‖ ≤ δ)
    (haffine : ∀ x ∈ U, ∀ i ∈ s, ‖L i (x, u x) + b i - (x, 0)‖ ≤ δ)
    (hcover : ∀ x ∈ A, ∀ᶠ z in nhds (x, u x), ∑ i ∈ s, φ i z = 1) :
    let σ := fun z : E × F => z + ∑ i ∈ s, φ i z • (L i z + b i - z)
    let H := fun x => (σ (x, u x)).1
    ∃ g : E → F, ContDiffOn ℝ 2 g (H '' U) ∧
      (fun x => σ (x, u x)) '' U = (H '' U).graphOn g ∧
      (∀ x ∈ U, g (H x) = (σ (x, u x)).2) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      (∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
        2 * (c : ℝ) / (1 - (c : ℝ)) ^ 3) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ δ) ∧
      (∀ x ∈ U, ‖H x - x‖ ≤ δ) ∧
      LipschitzOnWith c (fun x => H x - x) U ∧
      ∀ x ∈ U, dist (σ (x, u x)) (x, u x) ≤ (δ : ℝ) + ‖u x‖ := by
  obtain ⟨g, hg, himage, hparam, hg1, hg2, hheight, hshift, hlip, hmove, _⟩ :=
    exists_contDiffOn_graph_weighted_affine_image_at_scale s φ L b (r := 1) (by norm_num)
      hU hUc hAU hu hφ hc hbudget hu1 (by simpa only [div_one] using hu2) hweight
      (by simpa only [one_mul] using hcut₁)
      (by simpa only [one_pow, one_mul] using hcut₂)
      (fun _ _ i hi _ => hlinear i hi)
      (by simpa only [mul_one] using fun x hx i hi _ => haffine x hx i hi) hcover
  refine ⟨g, hg, himage, hparam, hg1, ?_, ?_, ?_, hlip, ?_⟩
  · simpa only [one_mul] using hg2
  · simpa only [mul_one] using hheight
  · simpa only [mul_one] using hshift
  · simpa only [mul_one] using hmove
