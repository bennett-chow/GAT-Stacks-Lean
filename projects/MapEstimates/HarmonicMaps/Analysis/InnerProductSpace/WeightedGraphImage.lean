/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic
import HarmonicMaps.Analysis.WeightedGraphImage

/-! # Orthogonal weighted graph recurrence for the same image

The product norm comparison preserves values and gives the explicit factor
two in derivative errors and the cutoff budget. A single graph has both the
coverage reset and partial-coverage recurrence. Former public statements keep
their exact hypotheses and conclusions.

Source: Chow--Jiang--Naber, Chapter6, c:reifenberg:intrinsic_graph_partial_coverage,
working revision V195.
-/

open Set Metric ContinuousLinearMap
open scoped NNReal Topology
noncomputable section

private theorem contDiffAt_finite_weighted_update
    {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Finset κ) (φ : κ → V → ℝ) (p : κ → V → V) (x : V) {r M : ℝ}
    (hr : 0 < r) (hφ : ∀ i ∈ I, ContDiffAt ℝ 1 (φ i) x)
    (hp : ∀ i ∈ I, x ∈ tsupport (φ i) → ContDiffAt ℝ 1 (p i) x)
    (hweight : ∀ i ∈ I, 0 ≤ φ i x) (hsum : ∑ i ∈ I, φ i x ≤ 1)
    (hcut : ∑ i ∈ I, ‖fderiv ℝ (φ i) x‖ ≤ M / r) :
    ContDiffAt ℝ 1 (fun z => z + ∑ i ∈ I, φ i z • (p i z - z)) x := by
  exact (weighted_map_perturbation_bounds I φ p p x (a := 0) (b := 0) hr
    (le_refl 0) (le_refl 0) hφ hweight hsum hcut hp hp
    (fun _ _ _ => by simp only [sub_self, norm_zero, zero_mul, le_refl])
    (fun _ _ _ => by simp only [sub_self, norm_zero, le_refl])).1

namespace Submodule

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : Submodule ℝ E) [CompleteSpace P]

local instance weightedFirstOrderGraphNormedSpace : NormedSpace ℝ P := P.normedSpace
local instance weightedFirstOrderGraphOrthogonalNormedSpace : NormedSpace ℝ Pᗮ :=
  Pᗮ.normedSpace

/-- The same actual ambient image has reset bounds on full coverage and a
partial-coverage recurrence at every point of the old graph. The height and
slope parameters are quantified after the single new graph witness. Orthogonal
coordinates preserve the old height and slope; the cutoff budget becomes `2 * M`.
All maps, weights, the anchor and exact weighted coordinate conjugacy are retained. -/
theorem exists_contDiffOn_graph_perturbed_weighted_image_with_recurrence
    (a : E) (I : Finset ι) (φ : ι → E → ℝ) (p : ι → E → E) (S : E → E)
    {u : P → Pᗮ} {U A : Set P} {δ₀ δ₁ M e₀ e₁ : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hc : 2 * δ₁ + 2 * M * δ₀ + 2 * e₁ < 1)
    (hφ : ∀ x ∈ U, ∀ i ∈ I,
      ContDiffAt ℝ 1 (φ i) (a + (x : E) + (u x : E)))
    (hp : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ContDiffAt ℝ 1 (p i) (a + (x : E) + (u x : E)))
    (hweight : ∀ x ∈ U, ∀ i ∈ I, 0 ≤ φ i (a + (x : E) + (u x : E)))
    (hsum : ∀ x ∈ U, ∑ i ∈ I, φ i (a + (x : E) + (u x : E)) ≤ 1)
    (hcut : ∀ x ∈ U,
      ∑ i ∈ I, ‖fderiv ℝ (φ i) (a + (x : E) + (u x : E))‖ ≤ (M : ℝ) / r)
    (hvalue : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ‖p i (a + (x : E) + (u x : E)) - (a + (x : E))‖ ≤ (δ₀ : ℝ) * r)
    (hderiv : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ‖fderiv ℝ (p i) (a + (x : E) + (u x : E)) - P.starProjection‖ ≤ δ₁)
    (hcover : ∀ x ∈ A, ∀ᶠ z in nhds (a + (x : E) + (u x : E)),
      ∑ i ∈ I, φ i z = 1)
    (hS : ∀ x ∈ U, ContDiffAt ℝ 1 S (a + (x : E) + (u x : E)))
    (hSvalue : ∀ x ∈ U,
      ‖S (a + (x : E) + (u x : E)) -
        (fun z => z + ∑ i ∈ I, φ i z • (p i z - z)) (a + (x : E) + (u x : E))‖ ≤
          (e₀ : ℝ) * r)
    (hSderiv : ∀ x ∈ U,
      ‖fderiv ℝ S (a + (x : E) + (u x : E)) -
        fderiv ℝ (fun z => z + ∑ i ∈ I, φ i z • (p i z - z))
          (a + (x : E) + (u x : E))‖ ≤ e₁) :
    let C : P × Pᗮ →L[ℝ] E := P.subtypeL.coprod Pᗮ.subtypeL
    let B : E →L[ℝ] P × Pᗮ :=
      P.orthogonalProjectionOnto.prod Pᗮ.orthogonalProjectionOnto
    let T : P × Pᗮ → E := fun w => a + C w
    let R : P → E := fun x => a + (x : E) + (u x : E)
    let σ : E → E := fun z => z + ∑ i ∈ I, φ i z • (p i z - z)
    let σ' : P × Pᗮ → P × Pᗮ := fun w =>
      w + ∑ i ∈ I, φ i (T w) • (B (p i (T w) - a) - w)
    let H : P → P := fun x => P.orthogonalProjectionOnto (S (R x) - a)
    let c : ℝ≥0 := 2 * δ₁ + 2 * M * δ₀ + 2 * e₁
    ∃ g : P → Pᗮ, ContDiffOn ℝ 1 g (H '' U) ∧
      (S ∘ R) '' U = (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Pᗮ.orthogonalProjectionOnto (S (R x) - a)) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ ((δ₀ + e₀ : ℝ≥0) : ℝ) * r) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      InjOn (S ∘ R) U ∧ IsOpen (H '' U) ∧
      LipschitzOnWith c (fun x => H x - x) U ∧
      (∀ x ∈ U, ∀ (h ε : ℝ), ‖u x‖ ≤ h * r → ‖fderiv ℝ u x‖ ≤ ε →
        ‖g (H x)‖ ≤ (h + (δ₀ : ℝ) + (e₀ : ℝ)) * r ∧
        ‖fderiv ℝ g (H x)‖ ≤
          (ε + 2 * (M : ℝ) * h + (c : ℝ)) / (1 - (c : ℝ))) ∧
      (∀ (q : P) (t : ℝ), 0 ≤ t → closedBall q t ⊆ U →
        closedBall q ((1 - (c : ℝ)) * t - ((δ₀ + e₀ : ℝ≥0) : ℝ) * r) ⊆ H '' U) ∧
      ∀ w : P × Pᗮ, σ' w = B (σ (T w) - a) := by
  let C : P × Pᗮ →L[ℝ] E := P.subtypeL.coprod Pᗮ.subtypeL
  let B : E →L[ℝ] P × Pᗮ :=
    P.orthogonalProjectionOnto.prod Pᗮ.orthogonalProjectionOnto
  let T : P × Pᗮ → E := fun w => a + C w
  let R : P → E := fun x => a + (x : E) + (u x : E)
  let σ : E → E := fun z => z + ∑ i ∈ I, φ i z • (p i z - z)
  let ψ : ι → P × Pᗮ → ℝ := fun i => φ i ∘ T
  let p' : ι → P × Pᗮ → P × Pᗮ := fun i w => B (p i (T w) - a)
  let σ' : P × Pᗮ → P × Pᗮ := fun w => w + ∑ i ∈ I, ψ i w • (p' i w - w)
  let S' : P × Pᗮ → P × Pᗮ := fun w => B (S (T w) - a)
  let H : P → P := fun x => P.orthogonalProjectionOnto (S (R x) - a)
  let c : ℝ≥0 := 2 * δ₁ + 2 * M * δ₀ + 2 * e₁
  have hT : ContDiff ℝ 1 T := contDiff_const.add C.contDiff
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
    have hpC : P.starProjection (C w) = w.1 := by
      change P.starProjection ((w.1 : E) + (w.2 : E)) = w.1
      rw [map_add, P.starProjection_mem_subspace_eq_self,
        P.starProjection_apply_eq_zero_iff.mpr w.2.property, add_zero]
    rw [hpC, hBP]
  have hDT : fderiv ℝ T = fun _ => C := by
    funext w
    exact (C.hasFDerivAt.const_add a).fderiv
  have hTgraph (x : P) : T (x, u x) = R x := by
    simp only [T, C, coprod_apply, Submodule.subtypeL_apply, R, add_assoc]
  have hψval (x : P) (i : ι) : ψ i (x, u x) = φ i (R x) := by
    change φ i (T (x, u x)) = _
    rw [hTgraph]
  have hactive (x : P) (i : ι) (hx : (x, u x) ∈ tsupport (ψ i)) :
      R x ∈ tsupport (φ i) := by
    rw [← hTgraph]
    exact tsupport_comp_subset_preimage (φ i) hT.continuous hx
  have hφT (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I) :
      ContDiffAt ℝ 1 (φ i) (T (x, u x)) := by
    rw [hTgraph]
    exact hφ x hx i hi
  have hψ (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I) :
      ContDiffAt ℝ 1 (ψ i) (x, u x) :=
    (hφT x hx i hi).comp _ hT.contDiffAt
  have hpT (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I)
      (ha : (x, u x) ∈ tsupport (ψ i)) :
      ContDiffAt ℝ 1 (p i) (T (x, u x)) := by
    rw [hTgraph]
    exact hp x hx i hi (hactive x i ha)
  have hpreg (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I)
      (ha : (x, u x) ∈ tsupport (ψ i)) :
      ContDiffAt ℝ 1 (p' i) (x, u x) := by
    exact B.contDiff.contDiffAt.comp _
      (((hpT x hx i hi ha).comp _ hT.contDiffAt).sub contDiffAt_const)
  have hψ1 (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I) :
      ‖fderiv ℝ (ψ i) (x, u x)‖ ≤ 2 * ‖fderiv ℝ (φ i) (R x)‖ := by
    rw [fderiv_comp _ ((hφT x hx i hi).differentiableAt (by norm_num))
      (hT.differentiable (by norm_num) _), hDT, hTgraph]
    apply (opNorm_comp_le _ _).trans
    simpa only [mul_comm (2 : ℝ)] using
      mul_le_mul_of_nonneg_left hC (norm_nonneg (fderiv ℝ (φ i) (R x)))
  have hweight' (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I) :
      0 ≤ ψ i (x, u x) := by
    rw [hψval]
    exact hweight x hx i hi
  have hsum' (x : P) (hx : x ∈ U) : ∑ i ∈ I, ψ i (x, u x) ≤ 1 := by
    simp only [hψval]
    exact hsum x hx
  have hcut' (x : P) (hx : x ∈ U) :
      ∑ i ∈ I, ‖fderiv ℝ (ψ i) (x, u x)‖ ≤ ((2 * M : ℝ≥0) : ℝ) / r := by
    calc
      _ ≤ ∑ i ∈ I, 2 * ‖fderiv ℝ (φ i) (R x)‖ :=
        Finset.sum_le_sum fun i hi => hψ1 x hx i hi
      _ = 2 * ∑ i ∈ I, ‖fderiv ℝ (φ i) (R x)‖ := (Finset.mul_sum ..).symm
      _ ≤ 2 * ((M : ℝ) / r) := mul_le_mul_of_nonneg_left (hcut x hx) (by norm_num)
      _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring
  have hvalue' (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I)
      (ha : (x, u x) ∈ tsupport (ψ i)) :
      ‖p' i (x, u x) - (x, 0)‖ ≤ (δ₀ : ℝ) * r := by
    have heq : p' i (x, u x) - (x, 0) = B (p i (R x) - (a + (x : E))) := by
      dsimp only [p']
      rw [hTgraph, ← hBP x, ← map_sub]
      congr 1
      abel
    rw [heq]
    exact (hBapply _).trans (hvalue x hx i hi (hactive x i ha))
  have hderiv' (x : P) (hx : x ∈ U) (i : ι) (hi : i ∈ I)
      (ha : (x, u x) ∈ tsupport (ψ i)) :
      ‖fderiv ℝ (p' i) (x, u x) - (ContinuousLinearMap.fst ℝ P Pᗮ).prod 0‖ ≤
        (2 * δ₁ : ℝ≥0) := by
    have hdp : HasFDerivAt (p' i)
        (B.comp ((fderiv ℝ (p i) (T (x, u x))).comp C)) (x, u x) :=
      B.hasFDerivAt.comp _
        ((((hpT x hx i hi ha).differentiableAt (by norm_num)).hasFDerivAt.comp _
          (C.hasFDerivAt.const_add a)).sub_const a)
    rw [hdp.fderiv, hTgraph]
    have heq : B.comp ((fderiv ℝ (p i) (R x)).comp C) -
        (ContinuousLinearMap.fst ℝ P Pᗮ).prod 0 =
          B.comp ((fderiv ℝ (p i) (R x) - P.starProjection).comp C) := by
      apply ContinuousLinearMap.ext
      intro w
      change B (fderiv ℝ (p i) (R x) (C w)) - (w.1, 0) =
        B ((fderiv ℝ (p i) (R x) - P.starProjection) (C w))
      rw [sub_apply, map_sub, hBPC]
    rw [heq]
    calc
      _ ≤ ‖B‖ * (‖fderiv ℝ (p i) (R x) - P.starProjection‖ * ‖C‖) :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg B))
      _ ≤ 1 * ((δ₁ : ℝ) * 2) := by
        gcongr
        exact hderiv x hx i hi (hactive x i ha)
      _ = _ := by simp only [one_mul, NNReal.coe_mul, NNReal.coe_ofNat]; ring
  have hcover' (x : P) (hx : x ∈ A) :
      ∀ᶠ w in nhds (x, u x), ∑ i ∈ I, ψ i w = 1 := by
    have h := hcover x hx
    change ∀ᶠ z in nhds (R x), ∑ i ∈ I, φ i z = 1 at h
    rw [← hTgraph] at h
    exact hT.continuous.continuousAt.eventually h
  have hdiff (i : ι) (w : P × Pᗮ) : p' i w - w = B (p i (T w) - T w) := by
    calc
      _ = B (p i (T w) - a) - B (C w) := by rw [hBC]
      _ = B ((p i (T w) - a) - C w) := (map_sub B _ _).symm
      _ = _ := by
        congr 1
        dsimp only [T]
        abel
  have hconj (w : P × Pᗮ) : σ' w = B (σ (T w) - a) := by
    have hbase : B (T w - a) = w := by simp only [T, add_sub_cancel_left, hBC]
    calc
      σ' w = w + ∑ i ∈ I, φ i (T w) • B (p i (T w) - T w) := by
        simp only [σ', ψ, Function.comp_apply, hdiff]
      _ = B ((T w - a) + ∑ i ∈ I, φ i (T w) • (p i (T w) - T w)) := by
        simp only [map_add, map_sum, map_smul, hbase]
      _ = B (σ (T w) - a) := by
        congr 1
        dsimp only [σ]
        abel
  have hST (x : P) (hx : x ∈ U) : ContDiffAt ℝ 1 S (T (x, u x)) := by
    rw [hTgraph]
    exact hS x hx
  have hσT (x : P) (hx : x ∈ U) : ContDiffAt ℝ 1 σ (T (x, u x)) := by
    rw [hTgraph]
    exact contDiffAt_finite_weighted_update I φ p (R x) hr
      (hφ x hx) (hp x hx) (hweight x hx) (hsum x hx) (hcut x hx)
  have hSreg (x : P) (hx : x ∈ U) : ContDiffAt ℝ 1 S' (x, u x) :=
    B.contDiff.contDiffAt.comp _
      (((hST x hx).comp _ hT.contDiffAt).sub contDiffAt_const)
  have hSvalue' (x : P) (hx : x ∈ U) :
      ‖S' (x, u x) - σ' (x, u x)‖ ≤ (e₀ : ℝ) * r := by
    have heq : S' (x, u x) - σ' (x, u x) = B (S (R x) - σ (R x)) := by
      dsimp only [S']
      rw [hconj, hTgraph, ← map_sub]
      congr 1
      abel
    rw [heq]
    exact (hBapply _).trans (hSvalue x hx)
  have hSderiv' (x : P) (hx : x ∈ U) :
      ‖fderiv ℝ S' (x, u x) - fderiv ℝ σ' (x, u x)‖ ≤ (2 * e₁ : ℝ≥0) := by
    have hdS : HasFDerivAt S'
        (B.comp ((fderiv ℝ S (T (x, u x))).comp C)) (x, u x) :=
      B.hasFDerivAt.comp _
        ((((hST x hx).differentiableAt (by norm_num)).hasFDerivAt.comp _
          (C.hasFDerivAt.const_add a)).sub_const a)
    have hdσ : HasFDerivAt σ'
        (B.comp ((fderiv ℝ σ (T (x, u x))).comp C)) (x, u x) := by
      rw [show σ' = (fun w => B (σ (T w) - a)) from funext hconj]
      exact B.hasFDerivAt.comp _
        ((((hσT x hx).differentiableAt (by norm_num)).hasFDerivAt.comp _
          (C.hasFDerivAt.const_add a)).sub_const a)
    rw [hdS.fderiv, hdσ.fderiv, hTgraph]
    have heq : B.comp ((fderiv ℝ S (R x)).comp C) -
        B.comp ((fderiv ℝ σ (R x)).comp C) =
          B.comp ((fderiv ℝ S (R x) - fderiv ℝ σ (R x)).comp C) := by
      apply ContinuousLinearMap.ext
      intro w
      change B (fderiv ℝ S (R x) (C w)) - B (fderiv ℝ σ (R x) (C w)) =
        B ((fderiv ℝ S (R x) - fderiv ℝ σ (R x)) (C w))
      rw [sub_apply, map_sub]
    rw [heq]
    calc
      _ ≤ ‖B‖ * (‖fderiv ℝ S (R x) - fderiv ℝ σ (R x)‖ * ‖C‖) :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg B))
      _ ≤ 1 * ((e₁ : ℝ) * 2) := by
        gcongr
        exact hSderiv x hx
      _ = _ := by simp only [one_mul, NNReal.coe_mul, NNReal.coe_ofNat]; ring
  have hH (x : P) : (S' (x, u x)).1 = H x := by
    dsimp only [S']
    rw [hTgraph]
    rfl
  have hV (x : P) : (S' (x, u x)).2 = Pᗮ.orthogonalProjectionOnto (S (R x) - a) := by
    dsimp only [S']
    rw [hTgraph]
    rfl
  obtain ⟨g, hg, _hi, hparam, hheight, hslope, hinj, hopen, hlip, hrec, hball⟩ :=
    _root_.exists_contDiffOn_graph_perturbed_weighted_image_with_recurrence I ψ p' S'
      (δ₀ := δ₀) (δ₁ := 2 * δ₁) (M := 2 * M) (e₀ := e₀) (e₁ := 2 * e₁)
      hr hU hUc hAU hu hu1 hc hψ hpreg hweight' hsum' hcut' hvalue' hderiv' hcover'
      hSreg hSvalue' hSderiv'
  have hHfun : (fun x => (S' (x, u x)).1) = H := funext hH
  have hparam' (x : P) (hx : x ∈ U) :
      g (H x) = Pᗮ.orthogonalProjectionOnto (S (R x) - a) := by
    simpa only [← hH, ← hV] using hparam x hx
  have himage : (S ∘ R) '' U =
      (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) := by
    have heq (x : P) (hx : x ∈ U) : a + (H x : E) + (g (H x) : E) = S (R x) := by
      rw [hparam' x hx]
      change a + P.starProjection (S (R x) - a) + Pᗮ.starProjection (S (R x) - a) = _
      rw [add_assoc, P.starProjection_add_starProjection_orthogonal]
      abel
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨H x, ⟨x, hx, rfl⟩, heq x hx⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (heq x hx).symm⟩
  have hinj' : InjOn (S ∘ R) U := by
    intro x hx y hy hxy
    apply hinj hx hy
    change B (S (T (x, u x)) - a) = B (S (T (y, u y)) - a)
    rw [hTgraph, hTgraph]
    exact congrArg (fun z => B (z - a)) hxy
  change ∃ g : P → Pᗮ, ContDiffOn ℝ 1 g (H '' U) ∧
    (S ∘ R) '' U = (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) ∧
    (∀ x ∈ U, g (H x) = Pᗮ.orthogonalProjectionOnto (S (R x) - a)) ∧
    (∀ x ∈ A, ‖g (H x)‖ ≤ ((δ₀ + e₀ : ℝ≥0) : ℝ) * r) ∧
    (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
    InjOn (S ∘ R) U ∧ IsOpen (H '' U) ∧
    LipschitzOnWith c (fun x => H x - x) U ∧
    (∀ x ∈ U, ∀ (h ε : ℝ), ‖u x‖ ≤ h * r → ‖fderiv ℝ u x‖ ≤ ε →
      ‖g (H x)‖ ≤ (h + (δ₀ : ℝ) + (e₀ : ℝ)) * r ∧
      ‖fderiv ℝ g (H x)‖ ≤
        (ε + 2 * (M : ℝ) * h + (c : ℝ)) / (1 - (c : ℝ))) ∧
    (∀ (q : P) (t : ℝ), 0 ≤ t → closedBall q t ⊆ U →
      closedBall q ((1 - (c : ℝ)) * t - ((δ₀ + e₀ : ℝ≥0) : ℝ) * r) ⊆ H '' U) ∧
    ∀ w : P × Pᗮ, σ' w = B (σ (T w) - a)
  refine ⟨g, ?_, himage, hparam', ?_, ?_, hinj', ?_, ?_, ?_, ?_, hconj⟩
  · simpa only [hHfun] using hg
  · simpa only [hH] using hheight
  · simpa only [hH, c] using hslope
  · simpa only [hHfun] using hopen
  · simpa only [hH, c] using hlip
  · intro x hx h ε hh hdu
    simpa only [hH, c, NNReal.coe_mul, NNReal.coe_ofNat] using hrec x hx h ε hh hdu
  · simpa only [hHfun, c] using hball

/-- An actual C¹ ambient perturbation of the same weighted map sends the graph
to the exact graph over its own horizontal image. Orthogonal decomposition does
not enlarge value errors; recombination charges a factor of two in ambient
operator and cutoff bounds. All maps, weights, planes and the affine anchor are
retained, as is the exact weighted coordinate-conjugacy identity. -/
theorem exists_contDiffOn_graph_perturbed_weighted_image_of_projection_bounds
    (a : E) (I : Finset ι) (φ : ι → E → ℝ) (p : ι → E → E) (S : E → E)
    {u : P → Pᗮ} {U A : Set P} {δ₀ δ₁ M e₀ e₁ : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hc : 2 * δ₁ + 2 * M * δ₀ + 2 * e₁ < 1)
    (hφ : ∀ x ∈ U, ∀ i ∈ I,
      ContDiffAt ℝ 1 (φ i) (a + (x : E) + (u x : E)))
    (hp : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ContDiffAt ℝ 1 (p i) (a + (x : E) + (u x : E)))
    (hweight : ∀ x ∈ U, ∀ i ∈ I, 0 ≤ φ i (a + (x : E) + (u x : E)))
    (hsum : ∀ x ∈ U, ∑ i ∈ I, φ i (a + (x : E) + (u x : E)) ≤ 1)
    (hcut : ∀ x ∈ U,
      ∑ i ∈ I, ‖fderiv ℝ (φ i) (a + (x : E) + (u x : E))‖ ≤ (M : ℝ) / r)
    (hvalue : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ‖p i (a + (x : E) + (u x : E)) - (a + (x : E))‖ ≤ (δ₀ : ℝ) * r)
    (hderiv : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ‖fderiv ℝ (p i) (a + (x : E) + (u x : E)) - P.starProjection‖ ≤ δ₁)
    (hcover : ∀ x ∈ A, ∀ᶠ z in nhds (a + (x : E) + (u x : E)),
      ∑ i ∈ I, φ i z = 1)
    (hS : ∀ x ∈ U, ContDiffAt ℝ 1 S (a + (x : E) + (u x : E)))
    (hSvalue : ∀ x ∈ U,
      ‖S (a + (x : E) + (u x : E)) -
        (fun z => z + ∑ i ∈ I, φ i z • (p i z - z)) (a + (x : E) + (u x : E))‖ ≤
          (e₀ : ℝ) * r)
    (hSderiv : ∀ x ∈ U,
      ‖fderiv ℝ S (a + (x : E) + (u x : E)) -
        fderiv ℝ (fun z => z + ∑ i ∈ I, φ i z • (p i z - z))
          (a + (x : E) + (u x : E))‖ ≤ e₁) :
    let C : P × Pᗮ →L[ℝ] E := P.subtypeL.coprod Pᗮ.subtypeL
    let B : E →L[ℝ] P × Pᗮ :=
      P.orthogonalProjectionOnto.prod Pᗮ.orthogonalProjectionOnto
    let T : P × Pᗮ → E := fun w => a + C w
    let R : P → E := fun x => a + (x : E) + (u x : E)
    let σ : E → E := fun z => z + ∑ i ∈ I, φ i z • (p i z - z)
    let σ' : P × Pᗮ → P × Pᗮ := fun w =>
      w + ∑ i ∈ I, φ i (T w) • (B (p i (T w) - a) - w)
    let H : P → P := fun x => P.orthogonalProjectionOnto (S (R x) - a)
    let c : ℝ≥0 := 2 * δ₁ + 2 * M * δ₀ + 2 * e₁
    ∃ g : P → Pᗮ, ContDiffOn ℝ 1 g (H '' U) ∧
      (S ∘ R) '' U = (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Pᗮ.orthogonalProjectionOnto (S (R x) - a)) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ ((δ₀ + e₀ : ℝ≥0) : ℝ) * r) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      InjOn (S ∘ R) U ∧ IsOpen (H '' U) ∧
      LipschitzOnWith c (fun x => H x - x) U ∧
      (∀ (q : P) (t : ℝ), 0 ≤ t → closedBall q t ⊆ U →
        closedBall q ((1 - (c : ℝ)) * t - ((δ₀ + e₀ : ℝ≥0) : ℝ) * r) ⊆ H '' U) ∧
      ∀ w : P × Pᗮ, σ' w = B (σ (T w) - a) := by
  obtain ⟨g, hg, hi, hpv, hh, hd, hinj, hopen, hlip, _hrec, hball, hconj⟩ :=
    P.exists_contDiffOn_graph_perturbed_weighted_image_with_recurrence a I φ p S
      hr hU hUc hAU hu hu1 hc hφ hp hweight hsum hcut hvalue hderiv hcover
      hS hSvalue hSderiv
  exact ⟨g, hg, hi, hpv, hh, hd, hinj, hopen, hlip, hball, hconj⟩

/-- A finite weighted ambient image of a C¹ graph over `a + P` is a graph over
its actual orthogonal horizontal image. The same witness has reset height and
slope on full coverage. The affine-coordinate conjugacy is retained explicitly.
Only value and first-derivative projection errors on closed active supports are
required. -/
theorem exists_contDiffOn_graph_weighted_image_of_projection_bounds
    (a : E) (I : Finset ι) (φ : ι → E → ℝ) (p : ι → E → E)
    {u : P → Pᗮ} {U A : Set P} {δ₀ δ₁ M : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 1 u U) (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hc : 2 * δ₁ + 2 * M * δ₀ < 1)
    (hφ : ∀ x ∈ U, ∀ i ∈ I,
      ContDiffAt ℝ 1 (φ i) (a + (x : E) + (u x : E)))
    (hp : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ContDiffAt ℝ 1 (p i) (a + (x : E) + (u x : E)))
    (hweight : ∀ x ∈ U, ∀ i ∈ I, 0 ≤ φ i (a + (x : E) + (u x : E)))
    (hsum : ∀ x ∈ U, ∑ i ∈ I, φ i (a + (x : E) + (u x : E)) ≤ 1)
    (hcut : ∀ x ∈ U,
      ∑ i ∈ I, ‖fderiv ℝ (φ i) (a + (x : E) + (u x : E))‖ ≤ (M : ℝ) / r)
    (hvalue : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ‖p i (a + (x : E) + (u x : E)) - (a + (x : E))‖ ≤ (δ₀ : ℝ) * r)
    (hderiv : ∀ x ∈ U, ∀ i ∈ I,
      a + (x : E) + (u x : E) ∈ tsupport (φ i) →
        ‖fderiv ℝ (p i) (a + (x : E) + (u x : E)) - P.starProjection‖ ≤ δ₁)
    (hcover : ∀ x ∈ A, ∀ᶠ z in nhds (a + (x : E) + (u x : E)),
      ∑ i ∈ I, φ i z = 1) :
    let C : P × Pᗮ →L[ℝ] E := P.subtypeL.coprod Pᗮ.subtypeL
    let B : E →L[ℝ] P × Pᗮ :=
      P.orthogonalProjectionOnto.prod Pᗮ.orthogonalProjectionOnto
    let T : P × Pᗮ → E := fun w => a + C w
    let R : P → E := fun x => a + (x : E) + (u x : E)
    let σ : E → E := fun z => z + ∑ i ∈ I, φ i z • (p i z - z)
    let σ' : P × Pᗮ → P × Pᗮ := fun w =>
      w + ∑ i ∈ I, φ i (T w) • (B (p i (T w) - a) - w)
    let H : P → P := fun x => P.orthogonalProjectionOnto (σ (R x) - a)
    let c : ℝ≥0 := 2 * δ₁ + 2 * M * δ₀
    ∃ g : P → Pᗮ, ContDiffOn ℝ 1 g (H '' U) ∧
      (σ ∘ R) '' U = (fun y : P => a + (y : E) + (g y : E)) '' (H '' U) ∧
      (∀ x ∈ U, g (H x) = Pᗮ.orthogonalProjectionOnto (σ (R x) - a)) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ (δ₀ : ℝ) * r) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤ (c : ℝ) / (1 - (c : ℝ))) ∧
      InjOn (σ ∘ R) U ∧ IsOpen (H '' U) ∧
      LipschitzOnWith c (fun x => H x - x) U ∧
      (∀ (q : P) (t : ℝ), 0 ≤ t → closedBall q t ⊆ U →
        closedBall q ((1 - (c : ℝ)) * t - (δ₀ : ℝ) * r) ⊆ H '' U) ∧
      ∀ w : P × Pᗮ, σ' w = B (σ (T w) - a) := by
  let σ : E → E := fun z => z + ∑ i ∈ I, φ i z • (p i z - z)
  have hσ (x : P) (hx : x ∈ U) :
      ContDiffAt ℝ 1 σ (a + (x : E) + (u x : E)) :=
    contDiffAt_finite_weighted_update I φ p (a + (x : E) + (u x : E)) hr
      (hφ x hx) (hp x hx) (hweight x hx) (hsum x hx) (hcut x hx)
  simpa only [σ, add_zero, mul_zero, NNReal.coe_zero, zero_mul] using
    P.exists_contDiffOn_graph_perturbed_weighted_image_of_projection_bounds a I φ p σ
      (e₀ := 0) (e₁ := 0) hr hU hUc hAU hu hu1
      (by simpa only [mul_zero, add_zero] using hc)
      hφ hp hweight hsum hcut hvalue hderiv hcover hσ
      (fun x _hx => by
        change ‖σ (a + (x : E) + (u x : E)) - σ (a + (x : E) + (u x : E))‖ ≤
          (0 : ℝ) * r
        simp only [sub_self, norm_zero, zero_mul, le_refl])
      (fun x _hx => by
        change ‖fderiv ℝ σ (a + (x : E) + (u x : E)) -
          fderiv ℝ σ (a + (x : E) + (u x : E))‖ ≤ (0 : ℝ)
        simp only [sub_self, norm_zero, le_refl])

end Submodule
end
