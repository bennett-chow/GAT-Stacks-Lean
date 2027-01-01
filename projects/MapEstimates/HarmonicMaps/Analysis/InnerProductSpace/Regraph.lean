/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.InnerProductSpace.NearbyProjectionEquiv
import HarmonicMaps.Analysis.LinearGraphTransport

/-!
# Regraphing over nearby complete affine planes

The new graph lies over the actual orthogonal projection of the old patch.
The change of base is constructed, and height, slope, and curvature estimates
retain the plane gap, old slope, old curvature, and inverse-domain factors.
-/
open Set ContinuousLinearMap
open scoped NNReal
noncomputable section
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P Q : Submodule ℝ E) [CompleteSpace P] [CompleteSpace Q]

local instance : NormedSpace ℝ P := P.normedSpace
local instance : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace
local instance : NormedSpace ℝ Q := Q.normedSpace
local instance : NormedSpace ℝ Qᗮ := Qᗮ.normedSpace

/-- A local C^n graph over `a + P` becomes a graph over `b + Q`,
with first-order bounds on its actual projected domain. Additional C² data
upgrades the same graph; the first-order construction has no second-jet input. -/
theorem exists_regraph_over_nearby_affine_planes_with_fderiv_bound (a b : E)
    {u : P → Pᗮ} {U : Set P} {δ ε c : ℝ≥0} {n : WithTop ℕ∞}
    (hU : IsOpen U) (hu : ContDiffOn ℝ n u U) (hn : 1 ≤ n)
    (hul : LipschitzOnWith ε u U)
    (hgap : ‖P.starProjection - Q.starProjection‖ ≤ δ)
    (hδ : δ < 1) (hc : c < 1) (hbudget : δ * ε ≤ c * (1 - δ)) :
    let H : P → Q := fun x => Q.orthogonalProjectionOnto (a - b + (x : E) + (u x : E))
    let K : ℝ≥0 := (1 - c)⁻¹ * (1 - δ)⁻¹
    ∃ g : Q → Qᗮ, ContDiffOn ℝ n g (H '' U) ∧
      (fun x : P => a + (x : E) + (u x : E)) '' U =
        (fun y : Q => b + (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Qᗮ.orthogonalProjectionOnto (a - b + (x : E) + (u x : E))) ∧
      (∀ x ∈ U, ‖g (H x)‖ ≤ ‖Qᗮ.orthogonalProjectionOnto (a - b)‖ + (δ : ℝ) * ‖x‖ + ‖u x‖) ∧
      (∀ x ∈ U, ‖fderiv ℝ g (H x)‖ ≤ ((δ + ε) * K : ℝ≥0)) ∧
      IsOpen (H '' U) ∧
      (∀ (a : P) (r : ℝ), 0 ≤ r → Metric.closedBall a r ⊆ U →
        Metric.closedBall (H a) ((1 - (c : ℝ)) * (1 - (δ : ℝ)) * r) ⊆ H '' U) ∧
      (∀ {κ : ℝ≥0}, ContDiffOn ℝ 2 u U →
        (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ κ) →
          ContDiffOn ℝ 2 g (H '' U) ∧
            ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
              ((δ + ε) * δ * κ * K ^ 3 + κ * K ^ 2 : ℝ≥0)) := by
  have hn0 : n ≠ 0 := by intro h; subst n; norm_num at hn
  obtain ⟨e, he, _, hei⟩ := P.exists_projection_continuousLinearEquiv Q (hgap.trans_lt hδ)
  have hδR : 0 < 1 - (δ : ℝ) := sub_pos.mpr hδ
  have heinv : ‖(e.symm : Q →L[ℝ] P)‖ ≤ (1 - (δ : ℝ))⁻¹ := by
    apply hei.trans
    apply (inv_le_inv₀ (a := 1 - ‖P.starProjection - Q.starProjection‖)
      (b := 1 - (δ : ℝ)) (sub_pos.mpr (hgap.trans_lt hδ)) hδR).mpr
    exact sub_le_sub_left hgap 1
  let B : Pᗮ →L[ℝ] Q := Q.orthogonalProjectionOnto.comp Pᗮ.subtypeL
  let C : P →L[ℝ] Qᗮ := Qᗮ.orthogonalProjectionOnto.comp P.subtypeL
  let N : Pᗮ →L[ℝ] Qᗮ := Qᗮ.orthogonalProjectionOnto.comp Pᗮ.subtypeL
  have hB : ‖B‖ ≤ δ := by
    apply opNorm_le_bound _ δ.coe_nonneg
    intro x
    have h := Q.norm_starProjection_of_mem_orthogonal_le P x.property
    change ‖Q.starProjection (x : E)‖ ≤ (δ : ℝ) * ‖x‖
    apply h.trans
    simpa only [norm_sub_rev, Submodule.norm_coe] using
      mul_le_mul_of_nonneg_right hgap (norm_nonneg (x : E))
  have hC : ‖C‖ ≤ δ := by
    apply opNorm_le_bound _ δ.coe_nonneg
    intro x
    change ‖Qᗮ.starProjection (x : E)‖ ≤ (δ : ℝ) * ‖x‖
    rw [Q.starProjection_orthogonal_val]
    have hp : P.starProjection (x : E) = x := P.starProjection_eq_self_iff.mpr x.property
    have h := le_opNorm (P.starProjection - Q.starProjection) (x : E)
    simp only [sub_apply, hp] at h
    exact h.trans (by simpa only [Submodule.norm_coe] using
      mul_le_mul_of_nonneg_right hgap (norm_nonneg (x : E)))
  have hN : ‖N‖ ≤ 1 := by
    apply opNorm_le_bound _ (by norm_num)
    intro x
    change ‖Qᗮ.orthogonalProjectionOnto (x : E)‖ ≤ 1 * ‖x‖
    simpa only [one_mul, Submodule.norm_coe] using
      Qᗮ.norm_orthogonalProjectionOnto_apply_le (x : E)
  let H : P → Q := fun x => Q.orthogonalProjectionOnto (a - b + (x : E) + (u x : E))
  let V : P → Qᗮ := fun x => Qᗮ.orthogonalProjectionOnto (a - b + (x : E) + (u x : E))
  have hH (x : P) : H x = Q.orthogonalProjectionOnto (a - b) + (e x + B (u x)) := by
    simp only [H, map_add, he, add_assoc]
    rfl
  have hV (x : P) : V x = Qᗮ.orthogonalProjectionOnto (a - b) + (C x + N (u x)) := by
    simp only [V, map_add, add_assoc]
    rfl
  have hHc : ContDiffOn ℝ n H U := by
    rw [funext hH]
    exact contDiffOn_const.add (e.contDiff.contDiffOn.add (B.contDiff.comp_contDiffOn hu))
  have hVc : ContDiffOn ℝ n V U := by
    rw [funext hV]
    exact contDiffOn_const.add (C.contDiff.contDiffOn.add (N.contDiff.comp_contDiffOn hu))
  let A : Pᗮ →L[ℝ] P := (e.symm : Q →L[ℝ] P).comp B
  have hAnorm : ‖A‖ * (ε : ℝ) ≤ c := by
    have hb : (δ : ℝ) * (ε : ℝ) ≤ (c : ℝ) * (1 - (δ : ℝ)) := by
      have h := NNReal.coe_le_coe.mpr hbudget
      simpa only [NNReal.coe_mul, NNReal.coe_sub hδ.le, NNReal.coe_one] using h
    calc
      _ ≤ (‖(e.symm : Q →L[ℝ] P)‖ * ‖B‖) * (ε : ℝ) := by
        gcongr
        exact opNorm_comp_le _ _
      _ ≤ ((1 - (δ : ℝ))⁻¹ * (δ : ℝ)) * (ε : ℝ) := by gcongr
      _ ≤ (1 - (δ : ℝ))⁻¹ * ((c : ℝ) * (1 - (δ : ℝ))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hδR.le)
      _ = c := by field_simp
  have heq (x : P) : e.symm (H x) - x =
      e.symm (Q.orthogonalProjectionOnto (a - b)) + A (u x) := by
    rw [hH, map_add, map_add, e.symm_apply_apply]
    change _ + (x + A (u x)) - x = _
    abel
  have hhlip : LipschitzOnWith c (fun x => e.symm (H x) - x) U := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [heq, heq, dist_add_left, dist_eq_norm, ← map_sub]
    calc
      _ ≤ ‖A‖ * ‖u x - u y‖ := le_opNorm _ _
      _ ≤ ‖A‖ * ((ε : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hul.norm_sub_le hx hy) (norm_nonneg A)
      _ ≤ (c : ℝ) * dist x y := by
        rw [← mul_assoc, dist_eq_norm]
        exact mul_le_mul_of_nonneg_right hAnorm (norm_nonneg _)
  have hua (x : P) (hx : x ∈ U) : ContDiffAt ℝ n u x := hu.contDiffAt (hU.mem_nhds hx)
  have hu1 (x : P) (hx : x ∈ U) : ‖fderiv ℝ u x‖ ≤ ε :=
    norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hx) hul
  have hHD : fderiv ℝ H = fderiv ℝ (fun x => e x + B (u x)) := by
    funext x
    rw [funext hH, fderiv_const_add]
  have hVD : fderiv ℝ V = fderiv ℝ (fun x => C x + N (u x)) := by
    funext x
    rw [funext hV, fderiv_const_add]
  have hV1 (x : P) (hx : x ∈ U) : ‖fderiv ℝ V x‖ ≤ (δ : ℝ) + ε := by
    rw [hVD]
    have hdN : DifferentiableAt ℝ (fun y => N (u y)) x :=
      N.differentiableAt.comp x ((hua x hx).differentiableAt hn0)
    rw [fderiv_fun_add C.differentiableAt hdN, C.fderiv,
      fderiv_fun_comp x N.differentiableAt ((hua x hx).differentiableAt hn0), N.fderiv]
    calc
      _ ≤ ‖C‖ + ‖N.comp (fderiv ℝ u x)‖ := norm_add_le _ _
      _ ≤ ‖C‖ + ‖N‖ * ‖fderiv ℝ u x‖ := add_le_add le_rfl (opNorm_comp_le _ _)
      _ ≤ (δ : ℝ) + 1 * ε := by gcongr; exact hu1 x hx
      _ = _ := by ring
  obtain ⟨g, hg, _, hparam, hg1, _hinj, hopen, hupgrade⟩ :=
    exists_contDiffOn_graph_with_fderiv_bound_of_linearEquiv e hU
      (hHc.prodMk hVc) hn hhlip hc
  have hK : (((1 - c)⁻¹ * ‖(e.symm : Q →L[ℝ] P)‖₊ : ℝ≥0) : ℝ) ≤
      (((1 - c)⁻¹ * (1 - δ)⁻¹ : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_mul, coe_nnnorm, NNReal.coe_inv,
      NNReal.coe_sub hδ.le, NNReal.coe_one]
    gcongr
  change ∃ g : Q → Qᗮ, ContDiffOn ℝ n g (H '' U) ∧
    (fun x : P => a + (x : E) + (u x : E)) '' U =
      (fun y : Q => b + (y : E) + (g y : E)) '' (H '' U) ∧
    (∀ x ∈ U, g (H x) = V x) ∧
    (∀ x ∈ U, ‖g (H x)‖ ≤ ‖Qᗮ.orthogonalProjectionOnto (a - b)‖ + (δ : ℝ) * ‖x‖ + ‖u x‖) ∧
    (∀ x ∈ U, ‖fderiv ℝ g (H x)‖ ≤
      ((δ + ε) * ((1 - c)⁻¹ * (1 - δ)⁻¹) : ℝ≥0)) ∧
    IsOpen (H '' U) ∧
    (∀ (a : P) (r : ℝ), 0 ≤ r → Metric.closedBall a r ⊆ U →
      Metric.closedBall (H a) ((1 - (c : ℝ)) * (1 - (δ : ℝ)) * r) ⊆ H '' U) ∧
    (∀ {κ : ℝ≥0}, ContDiffOn ℝ 2 u U →
      (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ κ) →
        ContDiffOn ℝ 2 g (H '' U) ∧
          ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
            ((δ + ε) * δ * κ * ((1 - c)⁻¹ * (1 - δ)⁻¹) ^ 3 +
              κ * ((1 - c)⁻¹ * (1 - δ)⁻¹) ^ 2 : ℝ≥0))
  refine ⟨g, hg, ?_, hparam, ?_, ?_, hopen, ?_, ?_⟩
  · have hdecomp (x : P) (hx : x ∈ U) :
        b + (H x : E) + (g (H x) : E) = a + (x : E) + (u x : E) := by
      have hp : (H x : E) + (g (H x) : E) = a - b + (x : E) + (u x : E) := by
        rw [hparam x hx]
        exact Q.starProjection_add_starProjection_orthogonal _
      rw [add_assoc, hp]
      abel
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨H x, ⟨x, hx, rfl⟩, hdecomp x hx⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hdecomp x hx).symm⟩
  · intro x hx
    rw [hparam x hx, hV]
    calc
      _ ≤ ‖Qᗮ.orthogonalProjectionOnto (a - b)‖ + (‖C x‖ + ‖N (u x)‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ ‖Qᗮ.orthogonalProjectionOnto (a - b)‖ + ((δ : ℝ) * ‖x‖ + ‖u x‖) := by
        apply add_le_add_right
        exact add_le_add ((le_opNorm C x).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)))
          ((le_opNorm N (u x)).trans (by
            simpa using (mul_le_mul_of_nonneg_right hN (norm_nonneg (u x)))))
      _ = _ := by ring
  · intro x hx
    apply (hg1 x hx).trans
    simp only [NNReal.coe_mul, NNReal.coe_add]
    exact mul_le_mul (hV1 x hx) hK (by positivity) (by positivity)
  · intro a r hr hball
    apply hhlip.closedBall_subset_image_of_linearEquiv_sub e hr hball
    have hcR : 0 ≤ 1 - (c : ℝ) := sub_nonneg.mpr hc.le
    calc
      _ ≤ (1 - (δ : ℝ))⁻¹ * ((1 - (c : ℝ)) * (1 - (δ : ℝ)) * r) :=
        mul_le_mul_of_nonneg_right heinv (by positivity)
      _ = (1 - (c : ℝ)) * r := by field_simp
  · intro κ hu₂ hu2
    have hua₂ (x : P) (hx : x ∈ U) : ContDiffAt ℝ 2 u x :=
      hu₂.contDiffAt (hU.mem_nhds hx)
    have hHc₂ : ContDiffOn ℝ 2 H U := by
      rw [funext hH]
      exact contDiffOn_const.add (e.contDiff.contDiffOn.add (B.contDiff.comp_contDiffOn hu₂))
    have hVc₂ : ContDiffOn ℝ 2 V U := by
      rw [funext hV]
      exact contDiffOn_const.add (C.contDiff.contDiffOn.add (N.contDiff.comp_contDiffOn hu₂))
    obtain ⟨hg₂, hg2⟩ := hupgrade (hHc₂.prodMk hVc₂)
    have hH2 (x : P) (hx : x ∈ U) : ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ (δ : ℝ) * κ := by
      rw [hHD]
      have hb : ContDiffAt ℝ 2 (fun y => B (u y)) x :=
        B.contDiff.contDiffAt.comp x (hua₂ x hx)
      have heq2 := hb.fderiv_fderiv_clm_add (e : P →L[ℝ] Q)
      simp only [ContinuousLinearEquiv.coe_coe] at heq2
      rw [heq2]
      apply ((hua₂ x hx).norm_fderiv_fderiv_clm_comp_le B).trans
      exact mul_le_mul hB (hu2 x hx) (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)) δ.coe_nonneg
    have hV2 (x : P) (hx : x ∈ U) : ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ κ := by
      have hn : ContDiffAt ℝ 2 (fun y => N (u y)) x :=
        N.contDiff.contDiffAt.comp x (hua₂ x hx)
      rw [hVD, hn.fderiv_fderiv_clm_add C]
      apply ((hua₂ x hx).norm_fderiv_fderiv_clm_comp_le N).trans
      simpa using mul_le_mul hN (hu2 x hx)
        (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)) (by norm_num : (0 : ℝ) ≤ 1)
    refine ⟨hg₂, ?_⟩
    intro x hx
    let K : ℝ := (((1 - c)⁻¹ * (1 - δ)⁻¹ : ℝ≥0) : ℝ)
    calc
      _ ≤ ((δ : ℝ) + ε) * ((δ : ℝ) * κ) * K ^ 3 + (κ : ℝ) * K ^ 2 := by
        apply (hg2 x hx).trans
        apply add_le_add
        · apply mul_le_mul
          · exact mul_le_mul (hV1 x hx) (hH2 x hx)
              (norm_nonneg (fderiv ℝ (fderiv ℝ H) x)) (by positivity)
          · exact pow_le_pow_left₀ (by positivity) hK 3
          · positivity
          · positivity
        · exact mul_le_mul (hV2 x hx) (pow_le_pow_left₀ (by positivity) hK 2)
            (by positivity) κ.coe_nonneg
      _ = _ := by simp only [K, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow]; ring

/-- A local C² graph over `a + P` becomes a genuine graph over `b + Q`.
The actual projected domain includes the horizontal origin shift; the normal
origin shift is charged only in the height estimate. -/
theorem exists_regraph_over_nearby_affine_planes (a b : E)
    {u : P → Pᗮ} {U : Set P} {δ ε κ c : ℝ≥0}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hul : LipschitzOnWith ε u U)
    (hu2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ κ)
    (hgap : ‖P.starProjection - Q.starProjection‖ ≤ δ)
    (hδ : δ < 1) (hc : c < 1) (hbudget : δ * ε ≤ c * (1 - δ)) :
    let H : P → Q := fun x => Q.orthogonalProjectionOnto (a - b + (x : E) + (u x : E))
    let K : ℝ≥0 := (1 - c)⁻¹ * (1 - δ)⁻¹
    ∃ g : Q → Qᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
      (fun x : P => a + (x : E) + (u x : E)) '' U =
        (fun y : Q => b + (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Qᗮ.orthogonalProjectionOnto (a - b + (x : E) + (u x : E))) ∧
      (∀ x ∈ U, ‖g (H x)‖ ≤ ‖Qᗮ.orthogonalProjectionOnto (a - b)‖ + (δ : ℝ) * ‖x‖ + ‖u x‖) ∧
      (∀ x ∈ U, ‖fderiv ℝ g (H x)‖ ≤ ((δ + ε) * K : ℝ≥0)) ∧
      (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
        ((δ + ε) * δ * κ * K ^ 3 + κ * K ^ 2 : ℝ≥0)) ∧
      IsOpen (H '' U) ∧
      ∀ (a : P) (r : ℝ), 0 ≤ r → Metric.closedBall a r ⊆ U →
        Metric.closedBall (H a) ((1 - (c : ℝ)) * (1 - (δ : ℝ)) * r) ⊆ H '' U := by
  obtain ⟨g, hg, himage, hparam, hheight, hfirst, hopen, hcover, hupgrade⟩ :=
    P.exists_regraph_over_nearby_affine_planes_with_fderiv_bound Q a b
      hU hu (by norm_num) hul hgap hδ hc hbudget
  exact ⟨g, hg, himage, hparam, hheight, hfirst, (hupgrade hu hu2).2, hopen, hcover⟩

/-- The first-order nearby-subspace regraph is the zero-origin specialization
of the affine construction, with the same optional C² upgrade. -/
theorem exists_regraph_over_nearby_subspace_with_fderiv_bound
    {u : P → Pᗮ} {U : Set P} {δ ε c : ℝ≥0} {n : WithTop ℕ∞}
    (hU : IsOpen U) (hu : ContDiffOn ℝ n u U) (hn : 1 ≤ n)
    (hul : LipschitzOnWith ε u U)
    (hgap : ‖P.starProjection - Q.starProjection‖ ≤ δ)
    (hδ : δ < 1) (hc : c < 1) (hbudget : δ * ε ≤ c * (1 - δ)) :
    let H : P → Q := fun x => Q.orthogonalProjectionOnto ((x : E) + (u x : E))
    let K : ℝ≥0 := (1 - c)⁻¹ * (1 - δ)⁻¹
    ∃ g : Q → Qᗮ, ContDiffOn ℝ n g (H '' U) ∧
      (fun x : P => (x : E) + (u x : E)) '' U =
        (fun y : Q => (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Qᗮ.orthogonalProjectionOnto ((x : E) + (u x : E))) ∧
      (∀ x ∈ U, ‖g (H x)‖ ≤ (δ : ℝ) * ‖x‖ + ‖u x‖) ∧
      (∀ x ∈ U, ‖fderiv ℝ g (H x)‖ ≤ ((δ + ε) * K : ℝ≥0)) ∧
      IsOpen (H '' U) ∧
      (∀ (a : P) (r : ℝ), 0 ≤ r → Metric.closedBall a r ⊆ U →
        Metric.closedBall (H a) ((1 - (c : ℝ)) * (1 - (δ : ℝ)) * r) ⊆ H '' U) ∧
      (∀ {κ : ℝ≥0}, ContDiffOn ℝ 2 u U →
        (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ κ) →
          ContDiffOn ℝ 2 g (H '' U) ∧
            ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
              ((δ + ε) * δ * κ * K ^ 3 + κ * K ^ 2 : ℝ≥0)) := by
  simpa only [sub_self, zero_add, map_zero, norm_zero] using
    P.exists_regraph_over_nearby_affine_planes_with_fderiv_bound Q (0 : E) (0 : E)
      hU hu hn hul hgap hδ hc hbudget

/-- A local C² graph over `P` becomes a genuine local graph over a nearby `Q`.
Only the old graph's Lipschitz bound on its actual open domain is required;
no extension or global inverse is assumed. -/
theorem exists_regraph_over_nearby_subspace
    {u : P → Pᗮ} {U : Set P} {δ ε κ c : ℝ≥0}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hul : LipschitzOnWith ε u U)
    (hu2 : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ κ)
    (hgap : ‖P.starProjection - Q.starProjection‖ ≤ δ)
    (hδ : δ < 1) (hc : c < 1) (hbudget : δ * ε ≤ c * (1 - δ)) :
    let H : P → Q := fun x => Q.orthogonalProjectionOnto ((x : E) + (u x : E))
    let K : ℝ≥0 := (1 - c)⁻¹ * (1 - δ)⁻¹
    ∃ g : Q → Qᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
      (fun x : P => (x : E) + (u x : E)) '' U =
        (fun y : Q => (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Qᗮ.orthogonalProjectionOnto ((x : E) + (u x : E))) ∧
      (∀ x ∈ U, ‖g (H x)‖ ≤ (δ : ℝ) * ‖x‖ + ‖u x‖) ∧
      (∀ x ∈ U, ‖fderiv ℝ g (H x)‖ ≤ ((δ + ε) * K : ℝ≥0)) ∧
      (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
        ((δ + ε) * δ * κ * K ^ 3 + κ * K ^ 2 : ℝ≥0)) ∧
      IsOpen (H '' U) ∧
      ∀ (a : P) (r : ℝ), 0 ≤ r → Metric.closedBall a r ⊆ U →
        Metric.closedBall (H a) ((1 - (c : ℝ)) * (1 - (δ : ℝ)) * r) ⊆ H '' U := by
  simpa only [sub_self, zero_add, map_zero, norm_zero] using
    P.exists_regraph_over_nearby_affine_planes Q (0 : E) (0 : E)
      hU hu hul hu2 hgap hδ hc hbudget

end Submodule
