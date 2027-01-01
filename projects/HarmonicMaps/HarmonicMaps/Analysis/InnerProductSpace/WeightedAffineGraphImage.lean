/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.WeightedAffineGraphImage
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Weighted affine graph images in orthogonal coordinates

The actual ambient map is `σ(z) = z + Σ φᵢ(z)(Lᵢz+bᵢ-z)`. Orthogonal
coordinates transfer the support-aware scaled graph engine to an affine plane
`a + P`. The same graph has reset bounds on full coverage and rough bounds
through the transition region. The chart costs at most two in first
derivatives and four in second derivatives; no new inverse is constructed.
-/
open Set ContinuousLinearMap
open scoped NNReal
noncomputable section
namespace Submodule
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Submodule ℝ E) [CompleteSpace P]

local instance weightedGraphImageNormedSpace : NormedSpace ℝ P := P.normedSpace
local instance weightedGraphImageOrthogonalNormedSpace : NormedSpace ℝ Pᗮ := Pᗮ.normedSpace

/-- An actual finite weighted affine image of a graph over `a + P` is a graph
over its exact orthogonal horizontal image. Plane comparisons are imposed only
on closed active supports. One graph witness carries both the full-coverage
reset and the transition-region bounds. -/
theorem exists_contDiffOn_graph_weighted_affine_image_at_scale
    (a : E) (s : Finset ι) (φ : ι → E → ℝ) (L : ι → E →L[ℝ] E) (b : ι → E)
    {u : P → Pᗮ} {U A : Set P} {ε M₁ M₂ c : ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hφ : ∀ i ∈ s, ContDiff ℝ 2 (φ i))
    (hc : c < 1) (hbudget : (1 + 3 * (2 * M₁ + 4 * M₂)) * (2 * ε) ≤ c)
    (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hu2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 / r)
    (hweight : ∀ x ∈ U, ∑ i ∈ s, |φ i (a + (x : E) + (u x : E))| ≤ 1)
    (hcut₁ : ∀ x ∈ U,
      r * ∑ i ∈ s, ‖fderiv ℝ (φ i) (a + (x : E) + (u x : E))‖ ≤ M₁)
    (hcut₂ : ∀ x ∈ U,
      r ^ 2 * ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (φ i)) (a + (x : E) + (u x : E))‖ ≤ M₂)
    (hlinear : ∀ x ∈ U, ∀ i ∈ s, a + (x : E) + (u x : E) ∈ tsupport (φ i) →
      ‖L i - P.starProjection‖ ≤ ε)
    (haffine : ∀ x ∈ U, ∀ i ∈ s, a + (x : E) + (u x : E) ∈ tsupport (φ i) →
      ‖L i (a + (x : E) + (u x : E)) + b i - (a + (x : E))‖ ≤ (ε : ℝ) * r)
    (hcover : ∀ x ∈ A, ∀ᶠ z in nhds (a + (x : E) + (u x : E)), ∑ i ∈ s, φ i z = 1) :
    let R : P → E := fun x => a + (x : E) + (u x : E)
    let σ : E → E := fun z => z + ∑ i ∈ s, φ i z • (L i z + b i - z)
    let H : P → P := fun x => P.orthogonalProjectionOnto (σ (R x) - a)
    let M : ℝ≥0 := 2 * M₁ + 4 * M₂
    ∃ g : P → Pᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
      (σ ∘ R) '' U = (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Pᗮ.orthogonalProjectionOnto (σ (R x) - a)) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      (∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
        2 * (c : ℝ) / (r * (1 - (c : ℝ)) ^ 3)) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ 2 * (ε : ℝ) * r) ∧
      (∀ x ∈ U, ‖H x - x‖ ≤ 2 * (ε : ℝ) * r) ∧
      LipschitzOnWith c (fun x => H x - x) U ∧
      (∀ x ∈ U, dist (σ (R x)) (R x) ≤ (ε : ℝ) * r + ‖u x‖) ∧
      InjOn (σ ∘ R) U ∧ IsOpen (H '' U) ∧
      (∀ (q : P) (t : ℝ), 0 ≤ t → Metric.closedBall q t ⊆ U →
        Metric.closedBall (H q) ((1 - (c : ℝ)) * t) ⊆ H '' U) ∧
      (∀ x ∈ U, ‖g (H x)‖ ≤ 2 * ‖u x‖ + 2 * (ε : ℝ) * r) ∧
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
  let C : P × Pᗮ →L[ℝ] E := P.subtypeL.coprod Pᗮ.subtypeL
  let B : E →L[ℝ] P × Pᗮ := P.orthogonalProjectionOnto.prod Pᗮ.orthogonalProjectionOnto
  let T : P × Pᗮ → E := fun w => a + C w
  let R : P → E := fun x => a + (x : E) + (u x : E)
  let σ : E → E := fun z => z + ∑ i ∈ s, φ i z • (L i z + b i - z)
  let H : P → P := fun x => P.orthogonalProjectionOnto (σ (R x) - a)
  let M : ℝ≥0 := 2 * M₁ + 4 * M₂
  have hT : ContDiff ℝ 2 T := contDiff_const.add C.contDiff
  have hC : ‖C‖ ≤ 2 := by
    apply opNorm_le_bound _ (by norm_num)
    intro w
    change ‖(w.1 : E) + (w.2 : E)‖ ≤ 2 * ‖w‖
    apply (norm_add_le _ _).trans
    simp only [Submodule.norm_coe, Prod.norm_def]
    linarith [le_max_left ‖w.1‖ ‖w.2‖, le_max_right ‖w.1‖ ‖w.2‖]
  have hBapply (z : E) : ‖B z‖ ≤ ‖z‖ := by
    change max ‖P.orthogonalProjectionOnto z‖ ‖Pᗮ.orthogonalProjectionOnto z‖ ≤ ‖z‖
    exact max_le (P.norm_orthogonalProjectionOnto_apply_le z)
      (Pᗮ.norm_orthogonalProjectionOnto_apply_le z)
  have hB : ‖B‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    simpa only [one_mul] using hBapply
  have hBC (w : P × Pᗮ) : B (C w) = w := by
    apply Prod.ext
    · change P.orthogonalProjectionOnto ((w.1 : E) + (w.2 : E)) = w.1
      rw [map_add, P.orthogonalProjectionOnto_mem_subspace_eq_self,
        P.orthogonalProjectionOnto_apply_of_mem_orthogonal w.2.property, add_zero]
    · change Pᗮ.orthogonalProjectionOnto ((w.1 : E) + (w.2 : E)) = w.2
      rw [map_add, Pᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (P.le_orthogonal_orthogonal w.1.property),
        Pᗮ.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
  have hBP (x : P) : B (x : E) = (x, 0) := by
    simpa only [C, coprod_apply, Submodule.subtypeL_apply, ZeroMemClass.coe_zero,
      add_zero] using hBC (x, 0)
  have hBPC (w : P × Pᗮ) : B (P.starProjection (C w)) = (w.1, 0) := by
    have hp : P.starProjection (C w) = w.1 := by
      change P.starProjection ((w.1 : E) + (w.2 : E)) = w.1
      rw [map_add, P.starProjection_mem_subspace_eq_self,
        P.starProjection_apply_eq_zero_iff.mpr w.2.property, add_zero]
    rw [hp, hBP]
  have hDT : fderiv ℝ T = fun _ => C := by
    funext w
    exact (C.hasFDerivAt.const_add a).fderiv
  have hTgraph (x : P) : T (x, u x) = R x := by
    simp only [T, C, coprod_apply, Submodule.subtypeL_apply, R, add_assoc]
  let ψ : ι → P × Pᗮ → ℝ := fun i => φ i ∘ T
  let L' : ι → (P × Pᗮ) →L[ℝ] P × Pᗮ := fun i => B.comp ((L i).comp C)
  let b' : ι → P × Pᗮ := fun i => B (L i a + b i - a)
  let σ' : P × Pᗮ → P × Pᗮ :=
    fun w => w + ∑ i ∈ s, ψ i w • (L' i w + b' i - w)
  have hψ (i : ι) (hi : i ∈ s) : ContDiff ℝ 2 (ψ i) := (hφ i hi).comp hT
  have hψval (x : P) (i : ι) : ψ i (x, u x) = φ i (R x) := by
    change φ i (T (x, u x)) = _
    rw [hTgraph]
  have hactive (x : P) (i : ι) (hx : (x, u x) ∈ tsupport (ψ i)) :
      R x ∈ tsupport (φ i) := by
    rw [← hTgraph]
    exact tsupport_comp_subset_preimage (φ i) hT.continuous hx
  have hψ1 (w : P × Pᗮ) (i : ι) (hi : i ∈ s) :
      ‖fderiv ℝ (ψ i) w‖ ≤ 2 * ‖fderiv ℝ (φ i) (T w)‖ := by
    rw [fderiv_comp _ ((hφ i hi).differentiable (by norm_num) _)
      (hT.differentiable (by norm_num) _), hDT]
    apply (opNorm_comp_le _ _).trans
    simpa only [mul_comm (2 : ℝ)] using
      mul_le_mul_of_nonneg_left hC (norm_nonneg (fderiv ℝ (φ i) (T w)))
  have hψ2 (w : P × Pᗮ) (i : ι) (hi : i ∈ s) :
      ‖fderiv ℝ (fderiv ℝ (ψ i)) w‖ ≤ 4 * ‖fderiv ℝ (fderiv ℝ (φ i)) (T w)‖ := by
    have h := (hT.contDiffAt (x := w)).norm_fderiv_fderiv_comp_le (hφ i hi).contDiffAt
    rw [hDT, fderiv_const_apply, ContinuousLinearMap.opNorm_zero, mul_zero, zero_add] at h
    apply h.trans
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ (φ i)) (T w)‖ * 2 ^ 2 := by gcongr
      _ = _ := by ring
  have hweight' (x : P) (hx : x ∈ U) : ∑ i ∈ s, |ψ i (x, u x)| ≤ 1 := by
    simp only [hψval]
    exact hweight x hx
  have hcut1' (x : P) (hx : x ∈ U) :
      r * ∑ i ∈ s, ‖fderiv ℝ (ψ i) (x, u x)‖ ≤ M := by
    change _ ≤ 2 * (M₁ : ℝ) + 4 * (M₂ : ℝ)
    calc
      _ ≤ r * ∑ i ∈ s, 2 * ‖fderiv ℝ (φ i) (R x)‖ := by
        apply mul_le_mul_of_nonneg_left _ hr.le
        exact Finset.sum_le_sum fun i hi => by simpa only [hTgraph] using hψ1 (x, u x) i hi
      _ = 2 * (r * ∑ i ∈ s, ‖fderiv ℝ (φ i) (R x)‖) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ 2 * (M₁ : ℝ) := mul_le_mul_of_nonneg_left (hcut₁ x hx) (by norm_num)
      _ ≤ _ := by nlinarith [M₂.coe_nonneg]
  have hcut2' (x : P) (hx : x ∈ U) :
      r ^ 2 * ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (ψ i)) (x, u x)‖ ≤ M := by
    change _ ≤ 2 * (M₁ : ℝ) + 4 * (M₂ : ℝ)
    calc
      _ ≤ r ^ 2 * ∑ i ∈ s, 4 * ‖fderiv ℝ (fderiv ℝ (φ i)) (R x)‖ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
        exact Finset.sum_le_sum fun i hi => by simpa only [hTgraph] using hψ2 (x, u x) i hi
      _ = 4 * (r ^ 2 * ∑ i ∈ s, ‖fderiv ℝ (fderiv ℝ (φ i)) (R x)‖) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ 4 * (M₂ : ℝ) := mul_le_mul_of_nonneg_left (hcut₂ x hx) (by norm_num)
      _ ≤ _ := by nlinarith [M₁.coe_nonneg]
  have hLval (i : ι) (w : P × Pᗮ) : L' i w + b' i = B (L i (T w) + b i - a) := by
    change B (L i (C w)) + B (L i a + b i - a) = B (L i (a + C w) + b i - a)
    rw [← map_add, map_add (L i)]
    congr 1
    abel
  have hlinear' (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ s)
      (ha : (x, u x) ∈ tsupport (ψ i)) :
      ‖L' i - (ContinuousLinearMap.fst ℝ P Pᗮ).prod 0‖ ≤ (2 * ε : ℝ≥0) := by
    have heq : L' i - (ContinuousLinearMap.fst ℝ P Pᗮ).prod 0 =
        B.comp ((L i - P.starProjection).comp C) := by
      apply ContinuousLinearMap.ext
      intro w
      change B (L i (C w)) - (w.1, 0) = B ((L i - P.starProjection) (C w))
      rw [sub_apply, map_sub, hBPC]
    rw [heq]
    calc
      _ ≤ ‖B‖ * (‖L i - P.starProjection‖ * ‖C‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg B))
      _ ≤ 1 * ((ε : ℝ) * 2) := by
        gcongr
        exact hlinear x hx i hi (hactive x i ha)
      _ = _ := by simp only [one_mul, NNReal.coe_mul, NNReal.coe_ofNat]; ring
  have haffine' (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ s)
      (ha : (x, u x) ∈ tsupport (ψ i)) :
      ‖L' i (x, u x) + b' i - (x, 0)‖ ≤ ((2 * ε : ℝ≥0) : ℝ) * r := by
    have heq : L' i (x, u x) + b' i - (x, 0) =
        B (L i (R x) + b i - (a + (x : E))) := by
      rw [hLval, hTgraph, ← hBP x, ← map_sub]
      congr 1
      abel
    rw [heq]
    apply (hBapply _).trans
    apply (haffine x hx i hi (hactive x i ha)).trans
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    nlinarith [ε.coe_nonneg]
  have hcover' (x : P) (hx : x ∈ A) :
      ∀ᶠ w in nhds (x, u x), ∑ i ∈ s, ψ i w = 1 := by
    have h := hcover x hx
    change ∀ᶠ z in nhds (R x), ∑ i ∈ s, φ i z = 1 at h
    rw [← hTgraph] at h
    exact hT.continuous.continuousAt.eventually h
  have hdiff (i : ι) (w : P × Pᗮ) :
      L' i w + b' i - w = B (L i (T w) + b i - T w) := by
    calc
      _ = B (L i (T w) + b i - a) - B (C w) := by rw [hLval, hBC]
      _ = B ((L i (T w) + b i - a) - C w) := (map_sub B _ _).symm
      _ = _ := by
        congr 1
        dsimp only [T]
        abel
  have hconj (w : P × Pᗮ) : σ' w = B (σ (T w) - a) := by
    have hbase : B (T w - a) = w := by simp only [T, add_sub_cancel_left, hBC]
    calc
      σ' w = w + ∑ i ∈ s, φ i (T w) • B (L i (T w) + b i - T w) := by
        simp only [σ', ψ, Function.comp_apply, hdiff]
      _ = B ((T w - a) + ∑ i ∈ s, φ i (T w) • (L i (T w) + b i - T w)) := by
        simp only [map_add, map_sum, map_smul, hbase]
      _ = B (σ (T w) - a) := by
        congr 1
        dsimp only [σ]
        abel
  have hH (x : P) : (σ' (x, u x)).1 = H x := by
    rw [hconj, hTgraph]
    rfl
  have hV (x : P) : (σ' (x, u x)).2 = Pᗮ.orthogonalProjectionOnto (σ (R x) - a) := by
    rw [hconj, hTgraph]
    rfl
  obtain ⟨g, hg, _, hparam, hg1, hg2, hheight, hshift, hlip, _, hinj, hopen, hball, hrough0,
      hrough⟩ :=
    _root_.exists_contDiffOn_graph_weighted_affine_image_at_scale s ψ L' b'
      (δ := 2 * ε) (M := M) (c := c) hr hU hUc hAU hu hψ hc hbudget hu1 hu2
      hweight' hcut1' hcut2' hlinear' haffine' hcover'
  have hHpoint (x : P) :
      ((x, u x) + ∑ i ∈ s, ψ i (x, u x) • (L' i (x, u x) + b' i - (x, u x))).1 = H x := hH x
  have hHfun : (fun x =>
      ((x, u x) + ∑ i ∈ s, ψ i (x, u x) • (L' i (x, u x) + b' i - (x, u x))).1) = H :=
    funext hHpoint
  have hparam' (x : P) (hx : x ∈ U) :
      g (H x) = Pᗮ.orthogonalProjectionOnto (σ (R x) - a) := by
    simpa only [← hH, ← hV] using hparam x hx
  have himage : (σ ∘ R) '' U =
      (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) := by
    have heq (x : P) (hx : x ∈ U) : a + (H x : E) + (g (H x) : E) = σ (R x) := by
      rw [hparam' x hx]
      change a + P.starProjection (σ (R x) - a) + Pᗮ.starProjection (σ (R x) - a) = _
      rw [add_assoc, P.starProjection_add_starProjection_orthogonal]
      abel
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨H x, ⟨x, hx, rfl⟩, heq x hx⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (heq x hx).symm⟩
  have hmove (x : P) (hx : x ∈ U) : dist (σ (R x)) (R x) ≤ (ε : ℝ) * r + ‖u x‖ := by
    rw [dist_eq_norm]
    simp only [σ, add_sub_cancel_left]
    calc
      _ ≤ ∑ i ∈ s, ‖φ i (R x) • (L i (R x) + b i - R x)‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, |φ i (R x)| * ‖L i (R x) + b i - R x‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ s, |φ i (R x)| * ((ε : ℝ) * r + ‖u x‖) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases ha : R x ∈ tsupport (φ i)
        · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply (norm_sub_le_norm_sub_add_norm_sub _ (a + (x : E)) _).trans
          have hn : ‖a + (x : E) - R x‖ = ‖u x‖ := by
            simp only [R, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, Submodule.norm_coe]
          rw [hn]
          exact add_le_add (haffine x hx i hi ha) le_rfl
        · simp only [image_eq_zero_of_notMem_tsupport ha, abs_zero, zero_mul, le_refl]
      _ = (∑ i ∈ s, |φ i (R x)|) * ((ε : ℝ) * r + ‖u x‖) := (Finset.sum_mul ..).symm
      _ ≤ 1 * ((ε : ℝ) * r + ‖u x‖) :=
        mul_le_mul_of_nonneg_right (hweight x hx) (by positivity)
      _ = _ := one_mul _
  have hinj' : InjOn (σ ∘ R) U := by
    intro x hx y hy hxy
    apply hinj hx hy
    change σ' (x, u x) = σ' (y, u y)
    rw [hconj, hconj, hTgraph, hTgraph]
    exact congrArg (fun z => B (z - a)) hxy
  change ∃ g : P → Pᗮ, ContDiffOn ℝ 2 g (H '' U) ∧
    (σ ∘ R) '' U = (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) ∧
    (∀ x ∈ U, g (H x) = Pᗮ.orthogonalProjectionOnto (σ (R x) - a)) ∧
    (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
    (∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤
      2 * (c : ℝ) / (r * (1 - (c : ℝ)) ^ 3)) ∧
    (∀ x ∈ A, ‖g (H x)‖ ≤ 2 * (ε : ℝ) * r) ∧
    (∀ x ∈ U, ‖H x - x‖ ≤ 2 * (ε : ℝ) * r) ∧
    LipschitzOnWith c (fun x => H x - x) U ∧
    (∀ x ∈ U, dist (σ (R x)) (R x) ≤ (ε : ℝ) * r + ‖u x‖) ∧
    InjOn (σ ∘ R) U ∧ IsOpen (H '' U) ∧
    (∀ (q : P) (t : ℝ), 0 ≤ t → Metric.closedBall q t ⊆ U →
      Metric.closedBall (H q) ((1 - (c : ℝ)) * t) ⊆ H '' U) ∧
    (∀ x ∈ U, ‖g (H x)‖ ≤ 2 * ‖u x‖ + 2 * (ε : ℝ) * r) ∧
    ∀ x ∈ U,
      let B := ‖u x‖ / r
      let S := ‖fderiv ℝ u x‖
      let J := r * ‖fderiv ℝ (fderiv ℝ u) x‖
      let K := (1 - (c : ℝ))⁻¹
      let V₁ := 2 * S + (M : ℝ) * B + c
      let H₂ := (c : ℝ) * (1 + J)
      let V₂ := 2 * J + 2 * (M : ℝ) * S + (M : ℝ) * (1 + J) * B + H₂
      ‖fderiv ℝ g (H x)‖ ≤ V₁ * K ∧
        r * ‖fderiv ℝ (fderiv ℝ g) (H x)‖ ≤ V₁ * H₂ * K ^ 3 + V₂ * K ^ 2
  refine ⟨g, ?_, himage, hparam', ?_, ?_, ?_, ?_, ?_, hmove, hinj', ?_, ?_, ?_, ?_⟩
  · simpa only [hHfun] using hg
  · simpa only [hHpoint] using hg1
  · simpa only [hHpoint] using hg2
  · simpa only [hHpoint, NNReal.coe_mul, NNReal.coe_ofNat] using hheight
  · simpa only [hHpoint, NNReal.coe_mul, NNReal.coe_ofNat] using hshift
  · simpa only [hHpoint] using hlip
  · simpa only [hHfun] using hopen
  · simpa only [hHfun, hHpoint] using hball
  · simpa only [hHpoint, NNReal.coe_mul, NNReal.coe_ofNat] using hrough0
  · simpa only [hHpoint] using hrough

end Submodule
