/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-! # Spatial `C^r` bounds for a time shift `H(σ, ·) - H(0, ·)`

For `H : ℝ × V → G` smooth on an open set `U` containing the segment `[0, σ] × {y}`, the
`r`-th derivative in the second variable of `z ↦ H(σ, z) - H(0, z)` at `y` is bounded by
`|σ| · sup_{τ ∈ [0, σ]} ‖D^{r+1} H(τ, y)‖` (mean value theorem in `σ` for `D^r H(·, y)`).

* `iteratedFDeriv_slice_eq`: the iterated derivative of a slice `z ↦ H(τ, z)` is the iterated
  derivative of `H` restricted to the second factor.
* `norm_iteratedFDeriv_slice_sub_le`: the bound above.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace RicciFlow.Analysis.Calculus

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The inclusion `inr : V → ℝ × V` has norm at most one. -/
theorem norm_inr_le_one : ‖ContinuousLinearMap.inr ℝ ℝ V‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [ContinuousLinearMap.inr_apply, Prod.norm_mk, norm_zero, one_mul,
    max_eq_right (norm_nonneg v)]

/-- The iterated derivative of the slice `z ↦ f(0, z)` is that of `f` restricted to `inr`. -/
theorem iteratedFDeriv_comp_inr_eq (f : ℝ × V → G) (y : V) (r : ℕ)
    (hf : ContDiffAt ℝ r f ((0 : ℝ), y)) :
    iteratedFDeriv ℝ r (fun z => f ((0 : ℝ), z)) y =
      (iteratedFDeriv ℝ r f ((0 : ℝ), y)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ ℝ V := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := r) le_rfl (by simp)
  have hs : IsOpen (interior u) := isOpen_interior
  have hxs : ((0 : ℝ), y) ∈ interior u := mem_interior_iff_mem_nhds.2 hu
  have hfs : ContDiffOn ℝ r f (interior u) := hfu.mono interior_subset
  set g : V →L[ℝ] ℝ × V := ContinuousLinearMap.inr ℝ ℝ V with hg
  have hgs : IsOpen (g ⁻¹' interior u) := hs.preimage g.continuous
  have hxg : y ∈ g ⁻¹' interior u := hxs
  have h := g.iteratedFDerivWithin_comp_right hfs hs.uniqueDiffOn hgs.uniqueDiffOn hxg
    (i := r) le_rfl
  have hxs' : g y ∈ interior u := hxs
  rw [iteratedFDerivWithin_of_isOpen r hgs hxg,
    iteratedFDerivWithin_of_isOpen r hs hxs'] at h
  exact h

/-- The iterated derivative of the slice `z ↦ f(τ, z)` is that of `f` restricted to `inr`. -/
theorem iteratedFDeriv_slice_eq (f : ℝ × V → G) (τ : ℝ) (y : V) (r : ℕ)
    (hf : ContDiffAt ℝ r f (τ, y)) :
    iteratedFDeriv ℝ r (fun z => f (τ, z)) y =
      (iteratedFDeriv ℝ r f (τ, y)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ ℝ V := by
  set f' : ℝ × V → G := fun w => f ((τ, 0) + w) with hf'
  have hfun : (fun z => f (τ, z)) = fun z => f' ((0 : ℝ), z) := by
    funext z
    simp [hf']
  have hpt : ((τ, (0 : V)) + ((0 : ℝ), y)) = (τ, y) := by simp
  have hf'c : ContDiffAt ℝ r f' ((0 : ℝ), y) := by
    rw [← hpt] at hf
    exact hf.comp _ (contDiffAt_const.add contDiffAt_id)
  rw [hfun, iteratedFDeriv_comp_inr_eq f' y r hf'c, hf', iteratedFDeriv_comp_add_left, hpt]

/-- **Spatial `C^r` bound for a time shift.** If `H` is smooth on the open set `U` containing
`[0, σ] × {y}` and `‖D^{r+1} H(τ, y)‖ ≤ B` for `τ ∈ [0, σ]`, then
`‖D^r_z (H(σ, z) - H(0, z))(y)‖ ≤ B |σ|`. -/
theorem norm_iteratedFDeriv_slice_sub_le {U : Set (ℝ × V)} {H : ℝ × V → G} (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ H U) {σ : ℝ} {y : V} {B : ℝ} (r : ℕ)
    (hseg : ∀ τ ∈ uIcc 0 σ, (τ, y) ∈ U)
    (hB : ∀ τ ∈ uIcc 0 σ, ‖iteratedFDeriv ℝ (r + 1) H (τ, y)‖ ≤ B) :
    ‖iteratedFDeriv ℝ r (fun z => H (σ, z) - H ((0 : ℝ), z)) y‖ ≤ B * |σ| := by
  have hat : ∀ τ ∈ uIcc 0 σ, ContDiffAt ℝ ∞ H (τ, y) := fun τ hτ =>
    hH.contDiffAt (hU.mem_nhds (hseg τ hτ))
  set Φ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ × V) G :=
    fun τ => iteratedFDeriv ℝ r H (τ, y) with hΦ
  have hd : ∀ τ ∈ uIcc 0 σ, HasDerivAt Φ
      (fderiv ℝ (iteratedFDeriv ℝ r H) (τ, y) ((1 : ℝ), (0 : V))) τ := by
    intro τ hτ
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ r H) (τ, y) :=
      ((hat τ hτ).of_le (m := ((r + 1 : ℕ) : WithTop ℕ∞)) (mod_cast le_top)
        ).differentiableAt_iteratedFDeriv (Nat.cast_lt.2 r.lt_succ_self)
    have hl : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : V)) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)
    exact hdiff.hasFDerivAt.comp_hasDerivAt τ hl
  have hdn : ∀ τ ∈ uIcc 0 σ,
      ‖fderiv ℝ (iteratedFDeriv ℝ r H) (τ, y) ((1 : ℝ), (0 : V))‖ ≤ B := by
    intro τ hτ
    calc ‖fderiv ℝ (iteratedFDeriv ℝ r H) (τ, y) ((1 : ℝ), (0 : V))‖
        ≤ ‖fderiv ℝ (iteratedFDeriv ℝ r H) (τ, y)‖ * ‖((1 : ℝ), (0 : V))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ (r + 1) H (τ, y)‖ := by
          rw [norm_fderiv_iteratedFDeriv, Prod.norm_mk, norm_zero, norm_one,
            max_eq_left zero_le_one, mul_one]
      _ ≤ B := hB τ hτ
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Φ) (s := uIcc 0 σ) (C := B)
    (fun s hs => (hd s hs).hasDerivWithinAt) hdn (convex_uIcc 0 σ) left_mem_uIcc
    right_mem_uIcc
  have hσ : ContDiffAt ℝ r (fun z => H (σ, z)) y :=
    ContDiffAt.comp (g := H) (f := fun z : V => (σ, z)) y
      ((hat σ right_mem_uIcc).of_le (mod_cast le_top))
      (contDiffAt_const.prodMk contDiffAt_id)
  have h0 : ContDiffAt ℝ r (fun z => H ((0 : ℝ), z)) y :=
    ContDiffAt.comp (g := H) (f := fun z : V => ((0 : ℝ), z)) y
      ((hat 0 left_mem_uIcc).of_le (mod_cast le_top))
      (contDiffAt_const.prodMk contDiffAt_id)
  have hsub : iteratedFDeriv ℝ r (fun z => H (σ, z) - H ((0 : ℝ), z)) y =
      (Φ σ - Φ 0).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ V := by
    change iteratedFDeriv ℝ r ((fun z => H (σ, z)) - fun z => H ((0 : ℝ), z)) y = _
    rw [iteratedFDeriv_sub_apply hσ h0,
      iteratedFDeriv_slice_eq H σ y r ((hat σ right_mem_uIcc).of_le (mod_cast le_top)),
      iteratedFDeriv_slice_eq H 0 y r ((hat 0 left_mem_uIcc).of_le (mod_cast le_top))]
    ext m
    simp [hΦ]
  rw [hsub]
  calc ‖(Φ σ - Φ 0).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ V‖
      ≤ ‖Φ σ - Φ 0‖ * ∏ _ : Fin r, ‖ContinuousLinearMap.inr ℝ ℝ V‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖Φ σ - Φ 0‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) norm_inr_le_one
    _ ≤ B * |σ| := by
        rw [mul_one]
        simpa [Real.norm_eq_abs] using hmv

end RicciFlow.Analysis.Calculus
