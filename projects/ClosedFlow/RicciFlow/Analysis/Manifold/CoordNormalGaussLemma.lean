/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CoordGeodesicMin
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The Gauss lemma in coordinates

`gauss_identity`: let `Ψ (t, w)` be a `C^∞` family of geodesics of a coordinate metric `g`
(in Euler–Lagrange form), with `Ψ (0, w) = p` and initial velocity `w`, for `t ∈ (-2, 2)` and
`w` in an open `W`. Then for `u ∈ W` and every `z`,
`g (Ψ (1, u)) (∂ₜ Ψ (1, u)) (∂_w Ψ (1, ·) (u) z) = g p u z`, and the speed is
`g (Ψ (1, u)) (∂ₜ Ψ) (∂ₜ Ψ) = g p u u`.

Proof: `h (t) = g (Ψ) (T, S)` with `T = ∂ₜ Ψ`, `S = ∂_w Ψ z` has
`h' = ½ ∂_z g (T, T) + g (T, ∂ₜ S) = ½ ∂_w (g (Ψ) (T, T)) z` by the Euler–Lagrange equation and
the symmetry `∂ₜ S = ∂_w T z` of second derivatives; the speed `g (Ψ) (T, T) = g p w w` is
constant in `t`, so `h' = g p u z`, and `h 0 = 0` since `Ψ (0, ·) = p`.

Also the Cauchy–Schwarz inequality for a positive semidefinite symmetric form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RicciFlow.Analysis.Manifold

namespace CoordNormalGauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Cauchy–Schwarz** for a positive semidefinite symmetric bilinear form. -/
theorem abs_le_sqrt_mul_sqrt (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ v w, B v w = B w v)
    (hpos : ∀ v, 0 ≤ B v v) (a b : E) : |B a b| ≤ Real.sqrt (B a a) * Real.sqrt (B b b) := by
  have hq : ∀ x : ℝ, 0 ≤ B b b * (x * x) + 2 * B a b * x + B a a := by
    intro x
    have h := hpos (a + x • b)
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul] at h
    rw [hsym b a] at h
    nlinarith [h]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  rw [← Real.sqrt_mul (hpos a)]
  exact Real.abs_le_sqrt (by nlinarith [hd])

/-- **The Gauss lemma in coordinates.** See the module docstring. -/
theorem gauss_identity {U : Set E} (hU : IsOpen U) {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (hsym : ∀ x ∈ U, ∀ v w : E, g x v w = g x w v)
    {W : Set E} (hW : IsOpen W) {Ψ Vl : ℝ × E → E} {p : E}
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-2) 2 ×ˢ W))
    (hΨU : ∀ y ∈ Ioo (-2 : ℝ) 2 ×ˢ W, Ψ y ∈ U)
    (hΨt : ∀ t ∈ Ioo (-2 : ℝ) 2, ∀ w ∈ W, HasDerivAt (fun t => Ψ (t, w)) (Vl (t, w)) t)
    (hacc : ∀ t ∈ Ioo (-2 : ℝ) 2, ∀ w ∈ W, ∃ a : E, HasDerivAt (fun t => Vl (t, w)) a t ∧
      ∀ z : E, fderiv ℝ g (Ψ (t, w)) (Vl (t, w)) (Vl (t, w)) z + g (Ψ (t, w)) a z =
        (1 / 2 : ℝ) * fderiv ℝ g (Ψ (t, w)) z (Vl (t, w)) (Vl (t, w)))
    (hΨ0 : ∀ w ∈ W, Ψ (0, w) = p) (hVl0 : ∀ w ∈ W, Vl (0, w) = w)
    {u : E} (hu : u ∈ W) :
    g (Ψ (1, u)) (Vl (1, u)) (Vl (1, u)) = g p u u ∧
      ∀ z : E, g (Ψ (1, u)) (Vl (1, u)) (fderiv ℝ (fun w => Ψ (1, w)) u z) = g p u z := by
  set N := Ioo (-2 : ℝ) 2 ×ˢ W with hN
  have hNo : IsOpen N := isOpen_Ioo.prod hW
  have hpU : p ∈ U := by
    rw [← hΨ0 u hu]; exact hΨU _ ⟨⟨by norm_num, by norm_num⟩, hu⟩
  have hsymp := hsym p hpU
  -- basic derivatives
  have hΨat : ∀ y ∈ N, ContDiffAt ℝ ∞ Ψ y := fun y hy => hΨ.contDiffAt (hNo.mem_nhds hy)
  have hΨd : ∀ y ∈ N, HasFDerivAt Ψ (fderiv ℝ Ψ y) y := fun y hy =>
    ((hΨat y hy).differentiableAt (by simp)).hasFDerivAt
  have hΨdd : ∀ y ∈ N, HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) y) y := fun y hy =>
    (((hΨat y hy).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hgd : ∀ y ∈ N, HasFDerivAt g (fderiv ℝ g (Ψ y)) (Ψ y) := fun y hy =>
    ((hg.contDiffAt (hU.mem_nhds (hΨU y hy))).differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ (t : ℝ) (w : E), HasDerivAt (fun t : ℝ => ((t, w) : ℝ × E)) (1, 0) t :=
    fun t w => (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
  -- `Vl = ∂ₜ Ψ`
  have hVlΨ : ∀ y ∈ N, Vl y = fderiv ℝ Ψ y (1, 0) := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    exact (hΨt t ht w hw).unique ((hΨd _ ⟨ht, hw⟩).comp_hasDerivAt t (hline t w))
  have hVlev : ∀ y ∈ N, Vl =ᶠ[𝓝 y] fun y' => fderiv ℝ Ψ y' (1, 0) := fun y hy => by
    filter_upwards [hNo.mem_nhds hy] with y' hy' using hVlΨ y' hy'
  set LV : ℝ × E → (ℝ × E) →L[ℝ] E := fun y => (fderiv ℝ (fderiv ℝ Ψ) y).flip (1, 0) with hLV
  have hVld : ∀ y ∈ N, HasFDerivAt Vl (LV y) y := by
    intro y hy
    have h := (hΨdd y hy).clm_apply (hasFDerivAt_const ((1, 0) : ℝ × E) y)
    simp only [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h.congr_of_eventuallyEq (hVlev y hy)
  -- speed conservation
  have hspeed : ∀ t ∈ Ioo (-2 : ℝ) 2, ∀ w ∈ W,
      g (Ψ (t, w)) (Vl (t, w)) (Vl (t, w)) = g p w w := by
    intro t ht w hw
    have hd : ∀ t' ∈ Ioo (-2 : ℝ) 2,
        HasDerivAt (fun t => g (Ψ (t, w)) (Vl (t, w)) (Vl (t, w))) 0 t' := by
      intro t' ht'
      obtain ⟨a, ha, hEL⟩ := hacc t' ht' w hw
      have h1 : HasDerivAt (fun t => g (Ψ (t, w))) (fderiv ℝ g (Ψ (t', w)) (Vl (t', w))) t' :=
        (hgd _ ⟨ht', hw⟩).comp_hasDerivAt t' (hΨt t' ht' w hw)
      have h3 := (h1.clm_apply ha).clm_apply ha
      convert h3 using 1
      have e := hEL (Vl (t', w))
      have s := hsym _ (hΨU (t', w) ⟨ht', hw⟩) (Vl (t', w)) a
      simp only [add_apply]
      linarith
    have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t' ht' => (hd t' ht').differentiableAt.differentiableWithinAt)
      (fun t' ht' => (hd t' ht').deriv) ht (show (0 : ℝ) ∈ Ioo (-2) 2 by norm_num)
    rw [h, hΨ0 w hw, hVl0 w hw]
  have hQev : ∀ y ∈ N, (fun y : ℝ × E => g (Ψ y) (Vl y) (Vl y)) =ᶠ[𝓝 y]
      fun y => g p y.2 y.2 := fun y hy => by
    filter_upwards [hNo.mem_nhds hy] with y' hy'
    exact hspeed y'.1 hy'.1 y'.2 hy'.2
  -- the `t`-derivative of `h`
  have hh : ∀ z : E, ∀ t ∈ Ioo (-2 : ℝ) 2,
      HasDerivAt (fun t => g (Ψ (t, u)) (Vl (t, u)) (fderiv ℝ Ψ (t, u) (0, z))) (g p u z) t := by
    intro z t ht
    set y : ℝ × E := (t, u) with hy_def
    have hy : y ∈ N := ⟨ht, hu⟩
    obtain ⟨a, ha, hEL⟩ := hacc t ht u hu
    have h1 : HasDerivAt (fun t => g (Ψ (t, u))) (fderiv ℝ g (Ψ y) (Vl y)) t :=
      (hgd y hy).comp_hasDerivAt t (hΨt t ht u hu)
    have hS : HasDerivAt (fun t => fderiv ℝ Ψ (t, u) (0, z))
        (fderiv ℝ (fderiv ℝ Ψ) y (1, 0) (0, z)) t := by
      have h := ((hΨdd y hy).comp_hasDerivAt t (hline t u)).clm_apply
        (hasDerivAt_const t ((0, z) : ℝ × E))
      simpa using h
    have h3 := (h1.clm_apply ha).clm_apply hS
    convert h3 using 1
    -- symmetry of second derivatives
    have hsymm := second_derivative_symmetric_of_eventually (f := Ψ) (f' := fderiv ℝ Ψ)
      (by filter_upwards [hNo.mem_nhds hy] with y' hy' using hΨd y' hy') (hΨdd y hy)
      ((1, 0) : ℝ × E) (0, z)
    -- the derivative of the speed in the direction `(0, z)`
    have hQ1 := ((hgd y hy).comp y (hΨd y hy)).clm_apply (hVld y hy) |>.clm_apply (hVld y hy)
    have hQ2 : HasFDerivAt (fun y : ℝ × E => g p y.2 y.2) _ y :=
      ((g p).hasFDerivAt.comp y hasFDerivAt_snd).clm_apply hasFDerivAt_snd
    have hQ := congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L (0, z))
      (hQ1.unique (hQ2.congr_of_eventuallyEq (hQev y hy)))
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, hLV, Function.comp_apply, ContinuousLinearMap.coe_snd']
      at hQ
    have e := hEL (fderiv ℝ Ψ y (0, z))
    have s1 := hsym _ (hΨU y hy) (fderiv ℝ (fderiv ℝ Ψ) y (0, z) (1, 0)) (Vl y)
    have s2 := hsymp z u
    simp only [add_apply]
    rw [hsymm]
    simp only [hy_def] at *
    linarith
  have hslice : ∀ t ∈ Ioo (-2 : ℝ) 2, ∀ z : E,
      fderiv ℝ (fun w => Ψ (t, w)) u z = fderiv ℝ Ψ (t, u) (0, z) := by
    intro t ht z
    have h := (hΨd (t, u) ⟨ht, hu⟩).comp u ((hasFDerivAt_const t u).prodMk (hasFDerivAt_id u))
    rw [show (fun w => Ψ (t, w)) = Ψ ∘ Prod.mk t from rfl, h.fderiv]
    simp
  refine ⟨hspeed 1 (by norm_num) u hu, fun z => ?_⟩
  have hk : ∀ t ∈ Ioo (-2 : ℝ) 2, HasDerivAt
      (fun t => g (Ψ (t, u)) (Vl (t, u)) (fderiv ℝ Ψ (t, u) (0, z)) - t * g p u z) 0 t := by
    intro t ht
    have := (hh z t ht).sub ((hasDerivAt_id t).mul_const (g p u z))
    simp only [id, one_mul, sub_self] at this
    exact this
  have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t' ht' => (hk t' ht').differentiableAt.differentiableWithinAt)
    (fun t' ht' => (hk t' ht').deriv) (show (1 : ℝ) ∈ Ioo (-2) 2 by norm_num)
    (show (0 : ℝ) ∈ Ioo (-2) 2 by norm_num)
  have h0 : fderiv ℝ Ψ (0, u) (0, z) = 0 := by
    rw [← hslice 0 (by norm_num) z]
    have hev : (fun w => Ψ (0, w)) =ᶠ[𝓝 u] fun _ => p := by
      filter_upwards [hW.mem_nhds hu] with w hw using hΨ0 w hw
    rw [hev.fderiv_eq]
    simp
  rw [hslice 1 (by norm_num) z]
  simp only [h0, map_zero, zero_mul, sub_zero, one_mul] at hc
  linarith

end CoordNormalGauss

end RicciFlow.Analysis.Manifold
