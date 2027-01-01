/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic

/-! # `C^p` bounds for the time variation `H(σ, y) - H(0, y)` from its time derivative

For a function `H : ℝ × V → G`, smooth on an open set `U`, whose partial derivative in the
first variable is `Q` on `U`, the iterated derivatives of `g(σ, y) = H(σ, y) - H(0, y)` are
controlled by those of `Q` along the segment `{(τ, y) : τ ∈ [0, σ]}`:

`‖D^r g(σ, y)‖ ≤ (|σ| + r) · sup_{τ, j ≤ r} ‖D^j Q(τ, y)‖`.

* `norm_iteratedFDeriv_sub_slice_le`: this bound, by induction on `r`. The derivative of `g`
  is `ds ⊗ Q + (K - K(0, ·)) ∘ snd` with `K = DH(·) ∘ inr`; by the symmetry of second
  derivatives `∂_σ K = DQ(·) ∘ inr`, so `K` is again of the same form, one order up. The base
  case is the mean value theorem in `σ`.
* `MapCPConvergenceOn.sub_slice_of_hasDerivAt`: if `∂_σ H_i = c · R_i` on open sets containing
  `[-η, η] × S` and `R_i → 0` in `C^p` on `[-η, η] × S`, then `H_i(σ, ·) - H_i(0, ·) → 0` in
  `C^p` on `[-η, η] × S`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
open DifferentialGeometry.CheegerGromovCompactness

namespace RicciFlow.Analysis.Calculus

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Maps

variable (V) (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Precomposition with `snd : ℝ × V → V`. -/
def sliceSndL : (V →L[ℝ] G) →L[ℝ] (ℝ × V →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ (ℝ × V) V G).flip (ContinuousLinearMap.snd ℝ ℝ V)

/-- Precomposition with `inr : V → ℝ × V`. -/
def sliceInrL : (ℝ × V →L[ℝ] G) →L[ℝ] (V →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ V (ℝ × V) G).flip (ContinuousLinearMap.inr ℝ ℝ V)

/-- `c ↦ (s, v) ↦ s • c`. -/
def sliceFstL : G →L[ℝ] (ℝ × V →L[ℝ] G) :=
  ContinuousLinearMap.smulRightL ℝ (ℝ × V) G (ContinuousLinearMap.fst ℝ ℝ V)

variable {V G}

theorem sliceSndL_apply (f : V →L[ℝ] G) (x : ℝ × V) : sliceSndL V G f x = f x.2 := rfl

theorem sliceInrL_apply (f : ℝ × V →L[ℝ] G) (v : V) : sliceInrL V G f v = f (0, v) := rfl

theorem sliceFstL_apply (c : G) (x : ℝ × V) : sliceFstL V G c x = x.1 • c := rfl

theorem norm_sliceSndL_le : ‖sliceSndL V G‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [sliceSndL_apply, one_mul]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _))

theorem norm_sliceInrL_le : ‖sliceInrL V G‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [sliceInrL_apply, one_mul]
  refine (f.le_opNorm _).trans (le_of_eq ?_)
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v)]

theorem norm_sliceFstL_le : ‖sliceFstL V G‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [sliceFstL_apply, one_mul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg _)

end Maps

section Slice

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set (ℝ × V)}
  {H Q : ℝ × V → G}

/-- On `U` the given partial derivative is `DH(·)(1, 0)`. -/
theorem slice_deriv_eq (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hQ : ∀ q ∈ U, HasDerivAt (fun s => H (s, q.2)) (Q q) q.1) {q : ℝ × V} (hq : q ∈ U) :
    Q q = fderiv ℝ H q ((1 : ℝ), (0 : V)) := by
  obtain ⟨s, z⟩ := q
  have hd : DifferentiableAt ℝ H (s, z) :=
    (hH.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)
  have hl : HasDerivAt (fun t : ℝ => (t, z)) ((1 : ℝ), (0 : V)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
  exact (hQ _ hq).unique (hd.hasFDerivAt.comp_hasDerivAt s hl)

/-- The derivative `DH` is smooth on `U`. -/
theorem contDiffOn_fderiv_slice (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) :
    ContDiffOn ℝ ∞ (fderiv ℝ H) U :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hH).2

/-- The partial derivative `Q` is smooth on `U`. -/
theorem contDiffOn_slice_deriv (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hQ : ∀ q ∈ U, HasDerivAt (fun s => H (s, q.2)) (Q q) q.1) : ContDiffOn ℝ ∞ Q U := by
  have h := (contDiffOn_fderiv_slice hU hH).clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : V))))
  exact h.congr fun q hq => slice_deriv_eq hU hH hQ hq

/-- **Symmetry step.** The partial `σ`-derivative of `K = DH(·) ∘ inr` is `DQ(·) ∘ inr`. -/
theorem hasDerivAt_slice_inr (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U)
    (hQ : ∀ q ∈ U, HasDerivAt (fun s => H (s, q.2)) (Q q) q.1) {q : ℝ × V} (hq : q ∈ U) :
    HasDerivAt (fun s => (sliceInrL V G ∘ fderiv ℝ H) (s, q.2))
      ((sliceInrL V G ∘ fderiv ℝ Q) q) q.1 := by
  obtain ⟨s, z⟩ := q
  have hF := contDiffOn_fderiv_slice hU hH
  have hdF : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) (s, z)) (s, z) :=
    ((hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq)).hasFDerivAt
  have hK := ((sliceInrL V G).hasFDerivAt.comp (s, z) hdF)
  have hl : HasDerivAt (fun t : ℝ => (t, z)) ((1 : ℝ), (0 : V)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
  refine (hK.comp_hasDerivAt s hl).congr_deriv ?_
  -- `DQ(s, z)(0, v) = D²H(s, z)(1, 0)(0, v)`
  have hQeq : Q =ᶠ[𝓝 (s, z)] fun q => fderiv ℝ H q ((1 : ℝ), (0 : V)) := by
    filter_upwards [hU.mem_nhds hq] with q hq'
    exact slice_deriv_eq hU hH hQ hq'
  have hA : HasFDerivAt (fun q => fderiv ℝ H q ((1 : ℝ), (0 : V)))
      ((fderiv ℝ H (s, z)).comp (0 : ℝ × V →L[ℝ] ℝ × V) +
        (fderiv ℝ (fderiv ℝ H) (s, z)).flip ((1 : ℝ), (0 : V))) (s, z) :=
    hdF.clm_apply (hasFDerivAt_const _ _)
  have hDQ : fderiv ℝ Q (s, z) = (fderiv ℝ H (s, z)).comp (0 : ℝ × V →L[ℝ] ℝ × V) +
      (fderiv ℝ (fderiv ℝ H) (s, z)).flip ((1 : ℝ), (0 : V)) := by
    rw [hQeq.fderiv_eq]
    exact hA.fderiv
  have hsymm : IsSymmSndFDerivAt ℝ H (s, z) :=
    (hH.contDiffAt (hU.mem_nhds hq)).isSymmSndFDerivAt (by simp)
  ext v
  simp only [Function.comp_apply, sliceInrL_apply, hDQ, add_apply,
    ContinuousLinearMap.comp_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hsymm _ _

/-- **The `C^r` bound for the time variation.** If `H` is smooth on the open set `U` with
`∂_σ H = Q` on `U`, and the segment `[0, σ] × {y}` lies in `U`, then
`‖D^r (H - H(0, ·))(σ, y)‖ ≤ (|σ| + r) ε` whenever `‖D^j Q‖ ≤ ε` on the segment for `j ≤ r`. -/
theorem norm_iteratedFDeriv_sub_slice_le (r : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set (ℝ × V)}
      {H Q : ℝ × V → G}, IsOpen U → ContDiffOn ℝ ∞ H U →
      (∀ q ∈ U, HasDerivAt (fun s => H (s, q.2)) (Q q) q.1) →
      ∀ {σ : ℝ} {y : V} {ε : ℝ}, (∀ τ ∈ uIcc 0 σ, (τ, y) ∈ U) →
      (∀ τ ∈ uIcc 0 σ, ∀ j ≤ r, ‖iteratedFDeriv ℝ j Q (τ, y)‖ ≤ ε) →
      ‖iteratedFDeriv ℝ r (fun q : ℝ × V => H q - H (0, q.2)) (σ, y)‖ ≤ (|σ| + r) * ε := by
  induction r with
  | zero =>
    intro G _ _ U H Q _ _ hQ σ y ε hseg hε
    rw [norm_iteratedFDeriv_zero]
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => H (s, y)) (f' := fun s => Q (s, y)) (s := uIcc 0 σ) (C := ε)
      (fun s hs => (hQ _ (hseg s hs)).hasDerivWithinAt)
      (fun s hs => by simpa using hε s hs 0 le_rfl) (convex_uIcc 0 σ) left_mem_uIcc
      right_mem_uIcc
    simp only [sub_zero, Real.norm_eq_abs] at h
    simp only [Nat.cast_zero, add_zero]
    linarith [mul_comm ε |σ|]
  | succ r ih =>
    intro G _ _ U H Q hU hH hQ σ y ε hseg hε
    have hxU : (σ, y) ∈ U := hseg σ right_mem_uIcc
    have h0U : ((0 : ℝ), y) ∈ U := hseg 0 left_mem_uIcc
    have hQs := contDiffOn_slice_deriv hU hH hQ
    have hF := contDiffOn_fderiv_slice hU hH
    have hFQ := contDiffOn_fderiv_slice hU hQs
    set K : ℝ × V → (V →L[ℝ] G) := sliceInrL V G ∘ fderiv ℝ H with hKdef
    set Q' : ℝ × V → (V →L[ℝ] G) := sliceInrL V G ∘ fderiv ℝ Q with hQ'def
    have hKs : ContDiffOn ℝ ∞ K U := (sliceInrL V G).contDiff.comp_contDiffOn hF
    have hKQ : ∀ q ∈ U, HasDerivAt (fun s => K (s, q.2)) (Q' q) q.1 :=
      fun q hq => hasDerivAt_slice_inr hU hH hQ hq
    -- the induction hypothesis for `K`
    have hIH : ‖iteratedFDeriv ℝ r (fun q : ℝ × V => K q - K (0, q.2)) (σ, y)‖ ≤
        (|σ| + r) * ε := by
      refine ih hU hKs hKQ hseg fun τ hτ j hj => ?_
      have hτU := hseg τ hτ
      have hat : ContDiffAt ℝ ∞ (fderiv ℝ Q) (τ, y) := hFQ.contDiffAt (hU.mem_nhds hτU)
      calc ‖iteratedFDeriv ℝ j Q' (τ, y)‖
          ≤ ‖sliceInrL V G‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ Q) (τ, y)‖ :=
            (sliceInrL V G).norm_iteratedFDeriv_comp_left hat (mod_cast le_top)
        _ ≤ 1 * ‖iteratedFDeriv ℝ j (fderiv ℝ Q) (τ, y)‖ :=
            mul_le_mul_of_nonneg_right norm_sliceInrL_le (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ (j + 1) Q (τ, y)‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]
        _ ≤ ε := hε τ hτ (j + 1) (by omega)
    -- the derivative of `g` near `(σ, y)`
    set A : ℝ × V → (ℝ × V →L[ℝ] G) := sliceFstL V G ∘ Q with hAdef
    set B : ℝ × V → (ℝ × V →L[ℝ] G) :=
      sliceSndL V G ∘ (fun q : ℝ × V => K q - K (0, q.2)) with hBdef
    have hW : IsOpen (U ∩ {q : ℝ × V | ((0 : ℝ), q.2) ∈ U}) :=
      hU.inter (hU.preimage (continuous_const.prodMk continuous_snd))
    have hEq : fderiv ℝ (fun q : ℝ × V => H q - H (0, q.2)) =ᶠ[𝓝 (σ, y)] A + B := by
      filter_upwards [hW.mem_nhds ⟨hxU, h0U⟩] with q hq
      obtain ⟨s, z⟩ := q
      have hd1 : HasFDerivAt H (fderiv ℝ H (s, z)) (s, z) :=
        ((hH.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq.1)).hasFDerivAt
      have hq2 : ((0 : ℝ), z) ∈ U := hq.2
      have hd0 : HasFDerivAt H (fderiv ℝ H ((0 : ℝ), z)) ((0 : ℝ), z) :=
        ((hH.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hq2)).hasFDerivAt
      have hl0 : HasFDerivAt (fun q : ℝ × V => ((0 : ℝ), q.2))
          ((0 : ℝ × V →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ V)) (s, z) :=
        (hasFDerivAt_const (0 : ℝ) (s, z)).prodMk hasFDerivAt_snd
      have hd : HasFDerivAt (fun q : ℝ × V => H q - H (0, q.2))
          (fderiv ℝ H (s, z) - (fderiv ℝ H ((0 : ℝ), z)).comp
            ((0 : ℝ × V →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ V))) (s, z) :=
        hd1.sub (hd0.comp (s, z) hl0)
      rw [hd.fderiv]
      have hQq := slice_deriv_eq hU hH hQ hq.1
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨s', v'⟩ := w
      have hsplit : ((s', v') : ℝ × V) = s' • ((1 : ℝ), (0 : V)) + ((0 : ℝ), v') := by
        ext <;> simp
      simp only [Pi.add_apply, add_apply, hAdef, hBdef, hKdef,
        Function.comp_apply, sliceFstL_apply,
        sliceSndL_apply, sub_apply, sliceInrL_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.coe_snd', hQq]
      rw [hsplit, map_add, map_smul]
      abel
    have hiter := (hEq.iteratedFDeriv ℝ r).eq_of_nhds
    have hAat : ContDiffAt ℝ r A (σ, y) :=
      ((sliceFstL V G).contDiff.contDiffAt.comp (σ, y)
        (hQs.contDiffAt (hU.mem_nhds hxU))).of_le (mod_cast le_top)
    have hK0 : ContDiffAt ℝ ∞ (fun q : ℝ × V => K (0, q.2)) (σ, y) :=
      ContDiffAt.comp (g := K) (f := fun q : ℝ × V => ((0 : ℝ), q.2)) (σ, y)
        (hKs.contDiffAt (hU.mem_nhds h0U)) (contDiff_const.prodMk contDiff_snd).contDiffAt
    have hKK : ContDiffAt ℝ ∞ (fun q : ℝ × V => K q - K (0, q.2)) (σ, y) :=
      (hKs.contDiffAt (hU.mem_nhds hxU)).sub hK0
    have hBat : ContDiffAt ℝ r B (σ, y) :=
      ((sliceSndL V G).contDiff.contDiffAt.comp (σ, y) hKK).of_le (mod_cast le_top)
    have hAn : ‖iteratedFDeriv ℝ r A (σ, y)‖ ≤ ε := by
      calc ‖iteratedFDeriv ℝ r A (σ, y)‖
          ≤ ‖sliceFstL V G‖ * ‖iteratedFDeriv ℝ r Q (σ, y)‖ :=
            (sliceFstL V G).norm_iteratedFDeriv_comp_left (hQs.contDiffAt (hU.mem_nhds hxU))
              (mod_cast le_top)
        _ ≤ 1 * ‖iteratedFDeriv ℝ r Q (σ, y)‖ :=
            mul_le_mul_of_nonneg_right norm_sliceFstL_le (norm_nonneg _)
        _ ≤ ε := by rw [one_mul]; exact hε σ right_mem_uIcc r (by omega)
    have hBn : ‖iteratedFDeriv ℝ r B (σ, y)‖ ≤ (|σ| + r) * ε := by
      calc ‖iteratedFDeriv ℝ r B (σ, y)‖
          ≤ ‖sliceSndL V G‖ *
              ‖iteratedFDeriv ℝ r (fun q : ℝ × V => K q - K (0, q.2)) (σ, y)‖ :=
            (sliceSndL V G).norm_iteratedFDeriv_comp_left hKK (mod_cast le_top)
        _ ≤ 1 * ‖iteratedFDeriv ℝ r (fun q : ℝ × V => K q - K (0, q.2)) (σ, y)‖ :=
            mul_le_mul_of_nonneg_right norm_sliceSndL_le (norm_nonneg _)
        _ ≤ (|σ| + r) * ε := by rw [one_mul]; exact hIH
    rw [← norm_iteratedFDeriv_fderiv, hiter, iteratedFDeriv_add_apply hAat hBat]
    calc ‖iteratedFDeriv ℝ r A (σ, y) + iteratedFDeriv ℝ r B (σ, y)‖
        ≤ ‖iteratedFDeriv ℝ r A (σ, y)‖ + ‖iteratedFDeriv ℝ r B (σ, y)‖ := norm_add_le _ _
      _ ≤ ε + (|σ| + r) * ε := add_le_add hAn hBn
      _ = (|σ| + ((r + 1 : ℕ) : ℝ)) * ε := by push_cast; ring

end Slice

/-- **`C^p` convergence of the time variation from the `C^p` decay of its time derivative.**
If, eventually, `H_i` is smooth on an open set `U ⊇ [-η, η] × S` with `∂_σ H_i = c · R_i` on
`U` (`c ≠ 0`), and `R_i → 0` in `C^p` on `[-η, η] × S`, then
`H_i(σ, y) - H_i(0, y) → 0` in `C^p` on `[-η, η] × S`. -/
theorem MapCPConvergenceOn.sub_slice_of_hasDerivAt {G : Type u} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {S : Set V} {η : ℝ} {p : ℕ} {H R : ℕ → ℝ × V → G} {c : ℝ} (hc : c ≠ 0)
    (hU : ∀ᶠ i in atTop, ∃ U : Set (ℝ × V), IsOpen U ∧ Icc (-η) η ×ˢ S ⊆ U ∧
      ContDiffOn ℝ ∞ (H i) U ∧ ∀ q ∈ U, HasDerivAt (fun s => H i (s, q.2)) (c • R i q) q.1)
    (hR : MapCPConvergenceOn (Icc (-η) η ×ˢ S) p R (fun _ => 0)) :
    MapCPConvergenceOn (Icc (-η) η ×ˢ S) p (fun i q => H i q - H i (0, q.2)) (fun _ => 0) := by
  intro ε hε
  set ε' : ℝ := ε / ((|η| + p + 1) * (|c| + 1)) with hε'
  have hden : 0 < (|η| + p + 1) * (|c| + 1) := by positivity
  have hε'pos : 0 < ε' := div_pos hε hden
  obtain ⟨k0, hk0⟩ := hR ε' hε'pos
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 hU
  refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
  have hk0' : k0 ≤ k := le_of_max_le_left hk
  have hk1' : k1 ≤ k := le_of_max_le_right hk
  obtain ⟨U, hUo, hTU, hHU, hd⟩ := hk1 k hk1'
  obtain ⟨σ, y⟩ := x
  obtain ⟨hσ, hy⟩ := hx
  have hη : 0 ≤ η := by linarith [hσ.1, hσ.2]
  have hsub : uIcc 0 σ ⊆ Icc (-η) η :=
    uIcc_subset_Icc ⟨by linarith, hη⟩ hσ
  have hseg : ∀ τ ∈ uIcc 0 σ, (τ, y) ∈ U := fun τ hτ => hTU ⟨hsub hτ, hy⟩
  have hQs := contDiffOn_slice_deriv hUo hHU hd
  have hbound : ∀ τ ∈ uIcc 0 σ, ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j (fun q => c • R k q) (τ, y)‖ ≤ |c| * ε' := by
    intro τ hτ j hj
    have hτU := hseg τ hτ
    have hRat : ContDiffAt ℝ j (R k) (τ, y) := by
      have h1 : ContDiffAt ℝ ∞ (fun q => c⁻¹ • (c • R k q)) (τ, y) :=
        (hQs.contDiffAt (hUo.mem_nhds hτU)).const_smul c⁻¹
      have h2 : (fun q => c⁻¹ • (c • R k q)) = R k := by
        funext q
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h2] at h1
      exact h1.of_le (mod_cast le_top)
    have h3 := hk0 k hk0' j (hj.trans hr) (τ, y) ⟨hsub hτ, hy⟩
    simp only [mapDerivNorm, sub_zero] at h3
    rw [iteratedFDeriv_const_smul_apply' hRat, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
  have hmain := norm_iteratedFDeriv_sub_slice_le r hUo hHU hd hseg hbound
  simp only [mapDerivNorm, sub_zero]
  have hση : |σ| ≤ |η| := (abs_le.2 hσ).trans (le_abs_self η)
  have hrp : (r : ℝ) ≤ p := by exact_mod_cast hr
  calc ‖iteratedFDeriv ℝ r (fun q : ℝ × V => H k q - H k (0, q.2)) (σ, y)‖
      ≤ (|σ| + r) * (|c| * ε') := hmain
    _ ≤ (|η| + p + 1) * ((|c| + 1) * ε') :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) hε'pos.le)
          (by positivity) (by positivity)
    _ = ε := by
        rw [hε', ← mul_assoc]
        field_simp

end RicciFlow.Analysis.Calculus
