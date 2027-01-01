/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # A smooth family of strictly convex functions has a smooth minimiser

Euclidean calculus used by the parametrised centre of mass (`CenterOfMassParamSmooth.lean`).

* `eq_of_fderiv_eq_zero_of_hessian_pos`: on a convex set where the Hessian is positive
  definite, a `C²` function has at most one critical point.
* `taylor_lower_of_hessian`: a `C²` function vanishing to first order at `p`, with Hessian
  `≥ k`, is `≥ (k / 2) ‖y - p‖²`.
* `exists_smooth_argmin`: a jointly smooth family `F z` of functions on an open convex `B`,
  with positive definite Hessian for `z` in an open `N`, whose members for `z ∈ S ⊆ N` have a
  minimiser on `B`, has a minimiser map smooth at each point of `S`. The proof is the implicit
  function theorem for `fderiv (F z) y = 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold.ParamCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `f` along a line. -/
theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {a v : E} {t : ℝ} (hf : DifferentiableAt ℝ f (a + t • v)) :
    HasDerivAt (fun t : ℝ => f (a + t • v)) (fderiv ℝ f (a + t • v) v) t := by
  have hl : HasDerivAt (fun t : ℝ => a + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  exact hf.hasFDerivAt.comp_hasDerivAt t hl

/-- The second derivative of `f` along a line, as the derivative of `t ↦ f' (a + t v) v`. -/
theorem hasDerivAt_line_fderiv {f : E → ℝ} {a v : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) (a + t • v)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (a + t • v) v)
      (fderiv ℝ (fderiv ℝ f) (a + t • v) v v) t := by
  have h := hasDerivAt_line (a := a) (v := v) (t := t) hf
  have h2 := h.clm_apply (hasDerivAt_const t v)
  simpa using h2

/-- A `C²` function with positive definite Hessian on a convex set has at most one
critical point there. -/
theorem eq_of_fderiv_eq_zero_of_hessian_pos {f : E → ℝ} {B : Set E} (hBc : Convex ℝ B)
    (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y)
    (hH : ∀ y ∈ B, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) y v v)
    {y₁ y₂ : E} (h₁ : y₁ ∈ B) (h₂ : y₂ ∈ B) (hc₁ : fderiv ℝ f y₁ = 0)
    (hc₂ : fderiv ℝ f y₂ = 0) : y₁ = y₂ := by
  by_contra hne
  set v := y₁ - y₂ with hv_def
  have hv : v ≠ 0 := sub_ne_zero.2 hne
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y₂ + t • v ∈ B := fun t ht => hBc.add_smul_sub_mem h₂ h₁ ht
  have hdiff : ∀ y ∈ B, DifferentiableAt ℝ (fderiv ℝ f) y := fun y hy =>
    ((hf y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => fderiv ℝ f (y₂ + t • v) v)
      (fderiv ℝ (fderiv ℝ f) (y₂ + t • v) v v) t := fun t ht =>
    hasDerivAt_line_fderiv (hdiff _ (hseg t ht))
  have hmono : StrictMonoOn (fun t : ℝ => fderiv ℝ f (y₂ + t • v) v) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hder t (Ioo_subset_Icc_self ht)).deriv]
    exact hH _ (hseg t (Ioo_subset_Icc_self ht)) v hv
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have hy₁ : y₂ + v = y₁ := by rw [hv_def]; abel
  simp [hy₁, hc₁, hc₂] at h01

/-- **Lower Taylor bound.** If `f p = 0`, `f' p = 0` and the Hessian is `≥ k ‖v‖²` on an open
convex set containing `p` and `y`, then `(k / 2) ‖y - p‖² ≤ f y`. -/
theorem taylor_lower_of_hessian {f : E → ℝ} {B : Set E} (hBc : Convex ℝ B)
    (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y) {k : ℝ}
    (hH : ∀ y ∈ B, ∀ v : E, k * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) y v v)
    {p y : E} (hp : p ∈ B) (hy : y ∈ B) (h0 : f p = 0) (h1 : fderiv ℝ f p = 0) :
    k / 2 * ‖y - p‖ ^ 2 ≤ f y := by
  set v := y - p with hv_def
  set c := k * ‖v‖ ^ 2 with hc_def
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • v ∈ B := fun t ht => hBc.add_smul_sub_mem hp hy ht
  have hdiff1 : ∀ y ∈ B, DifferentiableAt ℝ f y := fun y hy =>
    (hf y hy).differentiableAt (by norm_num)
  have hdiff : ∀ y ∈ B, DifferentiableAt ℝ (fderiv ℝ f) y := fun y hy =>
    ((hf y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set g : ℝ → ℝ := fun t => fderiv ℝ f (p + t • v) v with hg_def
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (fderiv ℝ (fderiv ℝ f) (p + t • v) v v) t :=
    fun t ht => hasDerivAt_line_fderiv (hdiff _ (hseg t ht))
  have hg0 : g 0 = 0 := by simp [hg_def, h1]
  have hgl : ∀ t ∈ Icc (0 : ℝ) 1, c * t ≤ g t := by
    intro t ht
    have := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (f := g) (C := c)
      (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hgd t (interior_subset ht)).deriv]
        exact hH _ (hseg t (interior_subset ht)) v)
      0 (left_mem_Icc.2 zero_le_one) t ht ht.1
    simpa [hg0] using this
  set ψ : ℝ → ℝ := fun t => f (p + t • v) - c / 2 * (t * t) with hψ_def
  have hψd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (g t - c / 2 * (1 * t + t * 1)) t := by
    intro t ht
    exact (hasDerivAt_line (hdiff1 _ (hseg t ht))).sub
      (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul (c / 2))
  have := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (f := ψ) (C := 0)
    (fun t ht => (hψd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hψd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hψd t (interior_subset ht)).deriv]
      have := hgl t (interior_subset ht)
      linarith)
    0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) zero_le_one
  have hp1 : p + (1 : ℝ) • v = y := by rw [one_smul, hv_def]; abel
  simp only [hψ_def, zero_smul, add_zero, h0, hp1] at this
  linarith [hc_def]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ Z] in
/-- A positive definite bilinear form, as a map `E → E*`, is invertible. -/
theorem isInvertible_of_pos (L : E →L[ℝ] E →L[ℝ] ℝ) (hL : ∀ v : E, v ≠ 0 → 0 < L v v) :
    L.IsInvertible := by
  have hinj : Function.Injective (L : E →ₗ[ℝ] E →L[ℝ] ℝ) := by
    intro a b hab
    by_contra hne
    have h := hL (a - b) (sub_ne_zero.2 hne)
    have hab' : L a = L b := hab
    have h0 : L (a - b) = 0 := by rw [map_sub, hab', sub_self]
    rw [h0] at h
    simp at h
  have hrank : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj
  refine ⟨(LinearEquiv.ofBijective (L : E →ₗ[ℝ] E →L[ℝ] ℝ)
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

/-- **A smooth minimiser map.** Let `F z` be a jointly `C^∞` family of functions on an open
convex `B`, with positive definite Hessian for `z` in an open `N`. If `F z` has a minimiser on
`B` for each `z ∈ S ⊆ N`, there is a map `cm`, smooth at each point of `S`, that is there the
unique minimiser on `B`. -/
theorem exists_smooth_argmin (F : Z → E → ℝ) {N : Set Z} (hN : IsOpen N) {B : Set E}
    (hB : IsOpen B) (hBc : Convex ℝ B)
    (hF : ContDiffOn ℝ ∞ (fun u : Z × E => F u.1 u.2) (N ×ˢ B))
    (hH : ∀ z ∈ N, ∀ y ∈ B, ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (F z)) y v v)
    {S : Set Z} (hSN : S ⊆ N) (hex : ∀ z ∈ S, ∃ y ∈ B, IsMinOn (F z) B y) :
    ∃ cm : Z → E, ∀ z ∈ S, cm z ∈ B ∧ (∀ y ∈ B, IsMinOn (F z) B y ↔ y = cm z) ∧
      ContDiffAt ℝ ∞ cm z := by
  classical
  have : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hFat : ∀ z ∈ N, ∀ y ∈ B, ContDiffAt ℝ ∞ (fun u : Z × E => F u.1 u.2) (z, y) :=
    fun z hz y hy => hF.contDiffAt ((hN.prod hB).mem_nhds ⟨hz, hy⟩)
  have hFz : ∀ z ∈ N, ∀ y ∈ B, ContDiffAt ℝ ∞ (F z) y := fun z hz y hy =>
    (hFat z hz y hy).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have uniq : ∀ z ∈ N, ∀ y₁ ∈ B, ∀ y₂ ∈ B, fderiv ℝ (F z) y₁ = 0 → fderiv ℝ (F z) y₂ = 0 →
      y₁ = y₂ := fun z hz y₁ h₁ y₂ h₂ hc₁ hc₂ =>
    eq_of_fderiv_eq_zero_of_hessian_pos hBc
      (fun y hy => (hFz z hz y hy).of_le (by simp)) (hH z hz) h₁ h₂ hc₁ hc₂
  have hcrit : ∀ z y, y ∈ B → IsMinOn (F z) B y → fderiv ℝ (F z) y = 0 :=
    fun z y hy hmin => (hmin.isLocalMin (hB.mem_nhds hy)).fderiv_eq_zero
  let cm : Z → E := fun z =>
    if h : ∃ y ∈ B, fderiv ℝ (F z) y = 0 then h.choose else 0
  have hcm_spec : ∀ z ∈ N, ∀ y ∈ B, fderiv ℝ (F z) y = 0 → cm z = y := by
    intro z hz y hy hc
    have h : ∃ y ∈ B, fderiv ℝ (F z) y = 0 := ⟨y, hy, hc⟩
    have hc' : cm z = h.choose := by
      simp only [cm]
      split_ifs
      rfl
    rw [hc']
    exact uniq z hz _ h.choose_spec.1 y hy h.choose_spec.2 hc
  refine ⟨cm, fun z hzS => ?_⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hex z hzS
  have hz := hSN hzS
  have hc0 := hcrit z y₀ hy₀ hmin
  have hcmz : cm z = y₀ := hcm_spec z hz y₀ hy₀ hc0
  refine ⟨hcmz ▸ hy₀, fun y hy => ⟨fun hy' => ?_, fun h => ?_⟩, ?_⟩
  · rw [hcmz]; exact uniq z hz y hy y₀ hy₀ (hcrit z y hy hy') hc0
  · rw [h, hcmz]; exact hmin
  -- the implicit function theorem for the critical-point equation
  let Ψ : Z × E → E →L[ℝ] ℝ := fun u => fderiv ℝ (F u.1) u.2
  have hΨ : ContDiffAt ℝ ∞ Ψ (z, y₀) := by
    have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (u : Z × E) (y : E) => F u.1 y)
        ((z, y₀), y₀) :=
      (hFat z hz y₀ hy₀).comp ((z, y₀), y₀)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact ContDiffAt.fderiv (f := fun (u : Z × E) (y : E) => F u.1 y) (g := Prod.snd)
      (m := ∞) hf contDiffAt_snd (by simp)
  have hd : HasFDerivAt (fun y => Ψ (z, y))
      ((fderiv ℝ Ψ (z, y₀)).comp (ContinuousLinearMap.inr ℝ Z E)) y₀ :=
    (hΨ.differentiableAt (by simp)).hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right z y₀)
  have hL : (fderiv ℝ Ψ (z, y₀)).comp (ContinuousLinearMap.inr ℝ Z E) =
      fderiv ℝ (fderiv ℝ (F z)) y₀ := hd.fderiv.symm
  have hinv : ((fderiv ℝ Ψ (z, y₀)).comp (ContinuousLinearMap.inr ℝ Z E)).IsInvertible := by
    rw [hL]; exact isInvertible_of_pos _ (hH z hz y₀ hy₀)
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 := hΨ.implicitFunction_apply_self pn hinv
  have h2 := hΨ.eventually_apply_implicitFunction pn hinv
  have h3 := hΨ.contDiffAt_implicitFunction pn hinv
  set ψ := hΨ.implicitFunction pn hinv
  have hψz : ψ z = y₀ := h1
  have h3' : ContDiffAt ℝ ∞ ψ z := h3
  have hB' : ∀ᶠ x in 𝓝 z, ψ x ∈ B :=
    h3'.continuousAt.preimage_mem_nhds (hB.mem_nhds (hψz ▸ hy₀))
  have hev : cm =ᶠ[𝓝 z] ψ := by
    filter_upwards [h2, hB', hN.mem_nhds hz] with x hx hxB hxN
    have hc : fderiv ℝ (F x) (ψ x) = 0 := by
      have : Ψ (z, y₀) = 0 := hc0
      rw [this] at hx; exact hx
    exact hcm_spec x hxN _ hxB hc
  exact h3'.congr_of_eventuallyEq hev

end RicciFlow.Analysis.Manifold.ParamCalculus
