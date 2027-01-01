/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The Poincaré lemma for closed 2-forms on convex open sets

Source: DG Stacks, `differential-forms/#closed-exact-forms`.

Let `E` and `F` be real normed spaces, `F` complete, `U ⊆ E` open and convex, and `c ∈ U`.
A 2-form is a map `ω : E → E [⋀^Fin 2]→L[ℝ] F`; Mathlib's exterior derivative is normalized by
`dω(x; v₀, v₁, v₂) = Σᵢ (-1)ⁱ Dω(x)(vᵢ)(v without vᵢ)`.

**Theorem.** If `ω` is `C¹` on `U` and closed (`dω = 0` on `U`), then the 1-form
`η(x) = ∫₀¹ t · ω(c + t (x - c))(x - c, ·) dt` is differentiable on `U` and `dη = ω` on `U`.
So a closed 2-form on a convex open set is exact. We do not claim here that `η` is `C¹`
(expected when `ω` is `C²`; not proved here).

Proof. Write `y = x - c` and `p = c + t y`. Differentiating under the integral sign,
`dη(x)(u, w) = ∫₀¹ (2t ω(p)(u, w) + t² [Dω(p)(u)(y, w) - Dω(p)(w)(y, u)]) dt`.
Closedness at `p`, evaluated on `(y, u, w)`, turns the bracket into `Dω(p)(y)(u, w)`, so the
integrand is `d/dt [t² ω(p)(u, w)]` and the integral is `ω(x)(u, w)`.
Differentiation under the integral is justified by a uniform bound for `ω` and `Dω` on a
neighbourhood of the compact segment `[c, x]`.
-/

open Set
open scoped Interval

namespace RicciFlow.Analysis.PoincareLemmaTwoForms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `t`-integrand of the derivative of the radial integral. -/
noncomputable def radialDeriv (ω : E → E [⋀^Fin 2]→L[ℝ] F) (c x : E) (t : ℝ) :
    E →L[ℝ] E [⋀^Fin 1]→L[ℝ] F :=
  t • ((ω (c + t • (x - c))).curryLeft +
    ((ContinuousLinearMap.apply ℝ (E [⋀^Fin 1]→L[ℝ] F) (x - c)).comp
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := 1)
        ).toContinuousLinearMap).comp
      ((fderiv ℝ ω (c + t • (x - c))).comp (t • ContinuousLinearMap.id ℝ E)))

/-- Pointwise formula: `radialDeriv ω c x t v = t (ι_v ω(p) + t ι_{x-c} Dω(p)(v))`, where
`p = c + t (x - c)` and `ι_a` inserts `a` as the first argument. -/
theorem radialDeriv_apply (ω : E → E [⋀^Fin 2]→L[ℝ] F) (c x : E) (t : ℝ) (v : E) :
    radialDeriv ω c x t v = t • ((ω (c + t • (x - c))).curryLeft v +
      t • (fderiv ℝ ω (c + t • (x - c)) v).curryLeft (x - c)) := by
  simp [radialDeriv]

/-- Splitting off the first argument, `a ↦ ι a` with `(ι a) v = a(v, ·)`, is a bounded linear
map, so it is its own derivative. (Stated here with the normed-group instances that `HasFDerivAt`
uses; they agree with the instances in `curryLeftLI` only up to unfolding.) -/
theorem hasFDerivAt_curryLeft (a : E [⋀^Fin 2]→L[ℝ] F) :
    HasFDerivAt (fun b : E [⋀^Fin 2]→L[ℝ] F => b.curryLeft)
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := 1)
        ).toContinuousLinearMap a := by
  exact (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := 1)
        ).toContinuousLinearMap.hasFDerivAt

/-- Chain rule through `curryLeft`: if `f` has derivative `f'` at `x`, then
`y ↦ ι (f y)` has derivative `ι ∘ f'` at `x`. -/
theorem hasFDerivAt_curryLeft_comp {f : E → E [⋀^Fin 2]→L[ℝ] F}
    {f' : E →L[ℝ] E [⋀^Fin 2]→L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => (f y).curryLeft)
      ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := 1)
        ).toContinuousLinearMap.comp f') x := by
  have h := hasFDerivAt_curryLeft (f x)
  exact HasFDerivAt.comp (g := fun b : E [⋀^Fin 2]→L[ℝ] F => b.curryLeft) x h hf

/-- For fixed `t`, the integrand `x ↦ t ι_{x-c} ω(c + t (x - c))` has derivative
`radialDeriv ω c x t` at `x`, provided `ω` is differentiable at `c + t (x - c)`. -/
theorem hasFDerivAt_radial (ω : E → E [⋀^Fin 2]→L[ℝ] F) (c x : E) (t : ℝ)
    (hd : DifferentiableAt ℝ ω (c + t • (x - c))) :
    HasFDerivAt (fun x' => t • (ω (c + t • (x' - c))).curryLeft (x' - c))
      (radialDeriv ω c x t) x := by
  have hφ : HasFDerivAt (fun x' => c + t • (x' - c)) (t • ContinuousLinearMap.id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const c).const_smul t).const_add c
  have hA := hasFDerivAt_curryLeft_comp (hd.hasFDerivAt.comp x hφ)
  have hb : HasFDerivAt (fun x' : E => x' - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  have := (hA.clm_apply hb).const_smul t
  convert this using 1 <;> ext v m
  all_goals rfl

/-- Closedness at a point, in the form used for the radial formula. -/
theorem closed_cycle {ω : E → E [⋀^Fin 2]→L[ℝ] F} {p : E} (hd : DifferentiableAt ℝ ω p)
    (h0 : extDeriv ω p = 0) (y u w : E) :
    fderiv ℝ ω p u ![y, w] - fderiv ℝ ω p w ![y, u] = fderiv ℝ ω p y ![u, w] := by
  have h2 : extDeriv ω p ![y, u, w] = 0 := by rw [h0]; rfl
  rw [extDeriv_apply hd, Fin.sum_univ_three] at h2
  have e0 : Fin.removeNth 0 ![y, u, w] = ![u, w] := by ext i; fin_cases i <;> rfl
  have e1 : Fin.removeNth 1 ![y, u, w] = ![y, w] := by ext i; fin_cases i <;> rfl
  have e2 : Fin.removeNth 2 ![y, u, w] = ![y, u] := by ext i; fin_cases i <;> rfl
  rw [e0, e1, e2, fderiv_continuousAlternatingMap_apply_const_apply hd,
    fderiv_continuousAlternatingMap_apply_const_apply hd,
    fderiv_continuousAlternatingMap_apply_const_apply hd] at h2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_smul, pow_one, neg_smul,
    neg_one_sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h2
  rw [← sub_eq_zero, ← neg_eq_zero, ← h2]
  abel

/-- The antisymmetrized integrand, simplified with closedness at the point `c + t (x - c)`. -/
theorem radialDeriv_sub_eq {ω : E → E [⋀^Fin 2]→L[ℝ] F} {c x : E} {t : ℝ}
    (hd : DifferentiableAt ℝ ω (c + t • (x - c))) (h0 : extDeriv ω (c + t • (x - c)) = 0)
    (u w : E) :
    radialDeriv ω c x t u (fun _ => w) - radialDeriv ω c x t w (fun _ => u) =
      (2 * t) • ω (c + t • (x - c)) ![u, w] +
        t ^ 2 • fderiv ℝ ω (c + t • (x - c)) (x - c) ![u, w] := by
  set p := c + t • (x - c)
  have hcyc := closed_cycle hd h0 (x - c) u w
  have hv : ∀ a b : E, Matrix.vecCons a (fun _ : Fin 1 => b) = ![a, b] := by
    intro a b; ext i; fin_cases i <;> rfl
  have hs : ω p ![w, u] = -ω p ![u, w] := by
    have := (ω p).toAlternatingMap.map_swap ![u, w] (i := 0) (j := 1) (by decide)
    have hsw : ![u, w] ∘ Equiv.swap 0 1 = ![w, u] := by ext i; fin_cases i <;> rfl
    rw [hsw] at this
    exact this
  simp only [radialDeriv_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.curryLeft_apply_apply, hv]
  rw [hs, ← hcyc]
  module

/-- Continuity in `t` of the derivative integrand along a segment inside `U`. -/
theorem continuousOn_radialDeriv {U : Set E} {ω : E → E [⋀^Fin 2]→L[ℝ] F} {c x : E}
    (hUo : IsOpen U) (hω : ContDiffOn ℝ 1 ω U)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (x - c) ∈ U) :
    ContinuousOn (radialDeriv ω c x) (Icc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ => ω (c + t • (x - c))) (Icc 0 1) :=
    hω.continuousOn.comp (by fun_prop) hmem
  have h2 : ContinuousOn (fun t : ℝ => fderiv ℝ ω (c + t • (x - c))) (Icc 0 1) :=
    (hω.continuousOn_fderiv_of_isOpen hUo le_rfl).comp (by fun_prop) hmem
  have hL := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := 1)).continuous
  unfold radialDeriv
  refine continuousOn_id.smul (ContinuousOn.add (hL.comp_continuousOn h1) ?_)
  exact continuousOn_const.clm_comp (h2.clm_comp (continuousOn_id.smul continuousOn_const))

/-- The same continuity, for the topology of the operator norm. (The two topologies on this
space of operators agree, but not up to instance unfolding, so we restate it.) -/
theorem continuousOn_radialDeriv_norm {U : Set E} {ω : E → E [⋀^Fin 2]→L[ℝ] F} {c x : E}
    (hUo : IsOpen U) (hω : ContDiffOn ℝ 1 ω U)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (x - c) ∈ U) :
    @ContinuousOn ℝ (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] F) _
      (@NormedAddCommGroup.toSeminormedAddCommGroup (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] F)
        _).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (radialDeriv ω c x) (Icc 0 1) :=
  continuousOn_radialDeriv hUo hω hmem

/-- Differentiation under the integral sign for the radial integral. -/
theorem hasFDerivAt_radialIntegral {U : Set E} {c : E}
    {ω : E → E [⋀^Fin 2]→L[ℝ] F} (hUo : IsOpen U) (hUc : Convex ℝ U) (hc : c ∈ U)
    (hω : ContDiffOn ℝ 1 ω U) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, t • (ω (c + t • (x - c))).curryLeft (x - c))
      (∫ t in (0 : ℝ)..1, radialDeriv ω c x t) x := by
  have hmem : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, c + t • (x - c) ∈ U :=
    fun x hx t ht => hUc.add_smul_sub_mem hc hx ht
  set K := (fun t : ℝ => c + t • (x - c)) '' Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hKU : K ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmem x hx t ht
  have hfc : ContinuousOn (fun p => ‖ω p‖ + ‖fderiv ℝ ω p‖) U :=
    hω.continuousOn.norm.add (hω.continuousOn_fderiv_of_isOpen hUo le_rfl).norm
  obtain ⟨V, hKV, hVo, hVb⟩ :=
    Metric.exists_isOpen_isBounded_image_of_isCompact_of_continuousOn hKc hUo hKU hfc
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hVb
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_thickening_subset_open (hVo.inter hUo) (subset_inter hKV hKU)
  have hseg : ∀ x' ∈ Metric.ball x δ, ∀ t ∈ Icc (0 : ℝ) 1, c + t • (x' - c) ∈ V ∩ U := by
    intro x' hx' t ht
    apply hδV
    rw [Metric.mem_thickening_iff]
    refine ⟨c + t • (x - c), ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖x' - x‖ ≤ 1 * ‖x' - x‖ := by gcongr; exact ht.2
      _ < δ := by rw [one_mul, ← dist_eq_norm]; exact hx'
  have hballU : Metric.ball x δ ⊆ U := by
    intro x' hx'
    simpa using (hseg x' hx' 1 ⟨zero_le_one, le_rfl⟩).2
  have hC' : ∀ p ∈ V, ‖ω p‖ + ‖fderiv ℝ ω p‖ ≤ C := fun p hp =>
    (Real.le_norm_self _).trans (hC _ ⟨p, hp, rfl⟩)
  have hωC : ∀ p ∈ V, ‖ω p‖ ≤ C := fun p hp => by
    linarith [norm_nonneg (fderiv ℝ ω p), hC' p hp]
  have hDC : ∀ p ∈ V, ‖fderiv ℝ ω p‖ ≤ C := fun p hp => by
    linarith [norm_nonneg (ω p), hC' p hp]
  have hcontF : ∀ x' ∈ U, ContinuousOn
      (fun t : ℝ => t • (ω (c + t • (x' - c))).curryLeft (x' - c)) (Icc 0 1) := by
    intro x' hx'
    have h1 : ContinuousOn (fun t : ℝ => ω (c + t • (x' - c))) (Icc 0 1) :=
      hω.continuousOn.comp (by fun_prop) (hmem x' hx')
    have hL := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F)
      (n := 1)).continuous
    exact continuousOn_id.smul ((hL.comp_continuousOn h1).clm_apply continuousOn_const)
  have hIoc : Ι (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have hIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (bound := fun _ => C + C * (‖x - c‖ + δ)) (Metric.ball_mem_nhds x hδ) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds x hδ] with x' hx'
    rw [hIoc]
    exact ((hcontF x' (hballU hx')).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · exact (hcontF x hx).intervalIntegrable_of_Icc zero_le_one
  · rw [hIoc]
    exact ((continuousOn_radialDeriv_norm hUo hω (hmem x hx)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) zero_le_one).1.aestronglyMeasurable
  · rw [hIoc]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
    intro t ht x' hx'
    have hp := hseg x' hx' t (Ioc_subset_Icc_self ht)
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hωC _ hp.1)
    have hxc : ‖x' - c‖ ≤ ‖x - c‖ + δ := by
      calc ‖x' - c‖ = ‖(x' - x) + (x - c)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x' - x‖ + ‖x - c‖ := norm_add_le _ _
        _ ≤ δ + ‖x - c‖ := by gcongr; exact (mem_ball_iff_norm.mp hx').le
        _ = _ := add_comm _ _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [radialDeriv_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hA : ‖(ω (c + t • (x' - c))).curryLeft v‖ ≤ C * ‖v‖ :=
      ((ω _).curryLeft.le_opNorm v).trans (by
        rw [ContinuousAlternatingMap.norm_curryLeft]; gcongr; exact hωC _ hp.1)
    have hB : ‖t • (fderiv ℝ ω (c + t • (x' - c)) v).curryLeft (x' - c)‖ ≤
        C * (‖x - c‖ + δ) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      calc t * ‖(fderiv ℝ ω (c + t • (x' - c)) v).curryLeft (x' - c)‖
          ≤ 1 * (‖fderiv ℝ ω (c + t • (x' - c)) v‖ * ‖x' - c‖) := by
            gcongr
            exact ((fderiv ℝ ω _ v).curryLeft.le_opNorm _).trans
              (by rw [ContinuousAlternatingMap.norm_curryLeft])
        _ ≤ 1 * ((C * ‖v‖) * (‖x - c‖ + δ)) := by
            gcongr
            exact ((fderiv ℝ ω _).le_opNorm v).trans (by gcongr; exact hDC _ hp.1)
        _ = C * (‖x - c‖ + δ) * ‖v‖ := by ring
    calc t * ‖(ω (c + t • (x' - c))).curryLeft v +
          t • (fderiv ℝ ω (c + t • (x' - c)) v).curryLeft (x' - c)‖
        ≤ 1 * (C * ‖v‖ + C * (‖x - c‖ + δ) * ‖v‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add hA hB)
      _ = (C + C * (‖x - c‖ + δ)) * ‖v‖ := by ring
  · exact intervalIntegrable_const
  · rw [hIoc]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
    intro t ht x' hx'
    have hp := hseg x' hx' t (Ioc_subset_Icc_self ht)
    exact hasFDerivAt_radial ω c x' t
      ((hω.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hp.2))

/-- Evaluating the derivative integral at `a` and then at `m` commutes with the integral. -/
theorem radialIntegral_apply_apply [CompleteSpace F] {U : Set E} {ω : E → E [⋀^Fin 2]→L[ℝ] F}
    {c x : E} (hUo : IsOpen U) (hω : ContDiffOn ℝ 1 ω U)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, c + t • (x - c) ∈ U) (a : E) (m : Fin 1 → E) :
    (∫ t in (0 : ℝ)..1, radialDeriv ω c x t) a m = ∫ t in (0 : ℝ)..1, radialDeriv ω c x t a m := by
  have hi := (continuousOn_radialDeriv_norm hUo hω hmem).intervalIntegrable_of_Icc
    (μ := MeasureTheory.volume) zero_le_one
  rw [ContinuousLinearMap.intervalIntegral_apply hi a]
  exact ((ContinuousAlternatingMap.apply ℝ E F m).intervalIntegral_comp_comm
      (((continuousOn_radialDeriv hUo hω hmem).clm_apply continuousOn_const
        ).intervalIntegrable_of_Icc zero_le_one)).symm

/-- **Poincaré lemma for 2-forms on a convex open set.**

Let `U ⊆ E` be open and convex, `c ∈ U`, and let `ω` be a `C¹` 2-form on `U` which is closed,
`dω = 0` on `U`. Then the radial 1-form
`η(x) = ∫₀¹ t · ω(c + t (x - c))(x - c, ·) dt` is differentiable on `U` and `dη = ω` on `U`.

Hypotheses: convexity and `c ∈ U` keep each segment `[c, x]` in `U`; `C¹` gives the bound that
justifies differentiating under the integral sign and the continuity used in the fundamental
theorem of calculus; closedness converts the antisymmetrized integrand into the exact
`t`-derivative `d/dt [t² ω(c + t (x - c))]`; openness lets `extDerivWithin` agree with
`extDeriv`; completeness of `F` is needed for the Bochner integral. -/
theorem exact_of_closed_convex_two [CompleteSpace F] {U : Set E} {c : E}
    {ω : E → E [⋀^Fin 2]→L[ℝ] F}
    (hUo : IsOpen U) (hUc : Convex ℝ U) (hc : c ∈ U) (hω : ContDiffOn ℝ 1 ω U)
    (hclosed : ∀ x ∈ U, extDerivWithin ω U x = 0) :
    DifferentiableOn ℝ
        (fun x => ∫ t in (0 : ℝ)..1, t • (ω (c + t • (x - c))).curryLeft (x - c)) U ∧
      ∀ x ∈ U,
        extDerivWithin
          (fun x => ∫ t in (0 : ℝ)..1, t • (ω (c + t • (x - c))).curryLeft (x - c)) U x =
          ω x := by
  have hmem : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, c + t • (x - c) ∈ U :=
    fun x hx t ht => hUc.add_smul_sub_mem hc hx ht
  refine ⟨fun x hx => (hasFDerivAt_radialIntegral hUo hUc hc hω hx).differentiableAt
    |>.differentiableWithinAt, fun x hx => ?_⟩
  have hD := hasFDerivAt_radialIntegral hUo hUc hc hω hx
  have hωd : ∀ p ∈ U, DifferentiableAt ℝ ω p := fun p hp =>
    (hω.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hp)
  have hDc : ContinuousOn (fderiv ℝ ω) U := hω.continuousOn_fderiv_of_isOpen hUo le_rfl
  have h0 : ∀ p ∈ U, extDeriv ω p = 0 := by
    intro p hp
    rw [← hclosed p hp, extDerivWithin, extDeriv, fderivWithin_of_isOpen hUo hp]
  have hext : ∀ η : E → E [⋀^Fin 1]→L[ℝ] F, extDerivWithin η U x = extDeriv η x := by
    intro η
    rw [extDerivWithin, extDeriv, fderivWithin_of_isOpen hUo hx]
  rw [hext]
  ext v
  rw [extDeriv_apply hD.differentiableAt, Fin.sum_univ_two,
    fderiv_continuousAlternatingMap_apply_const_apply hD.differentiableAt,
    fderiv_continuousAlternatingMap_apply_const_apply hD.differentiableAt, hD.fderiv]
  have hRc := continuousOn_radialDeriv hUo hω (hmem x hx)
  have hRa : ∀ (a : E) (m : Fin 1 → E),
      IntervalIntegrable (fun t => radialDeriv ω c x t a m) MeasureTheory.volume 0 1 := by
    intro a m
    exact (((ContinuousAlternatingMap.apply ℝ E F m).continuous.comp_continuousOn
      (hRc.clm_apply continuousOn_const))).intervalIntegrable_of_Icc zero_le_one
  have hev : ∀ (a : E) (m : Fin 1 → E), (∫ t in (0 : ℝ)..1, radialDeriv ω c x t) a m =
      ∫ t in (0 : ℝ)..1, radialDeriv ω c x t a m :=
    radialIntegral_apply_apply hUo hω (hmem x hx)
  have e0 : Fin.removeNth 0 v = fun _ => v 1 := by
    funext i; fin_cases i; rfl
  have e1 : Fin.removeNth 1 v = fun _ => v 0 := by
    funext i; fin_cases i; rfl
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [e0, e1, hev, hev]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    ← sub_eq_add_neg]
  rw [← intervalIntegral.integral_sub (hRa _ _) (hRa _ _)]
  set u := v 0
  set w := v 1
  set y := x - c
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => (2 * t) • ω (c + t • y) ![u, w] +
      t ^ 2 • fderiv ℝ ω (c + t • y) y ![u, w]) (fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    exact radialDeriv_sub_eq (hωd _ (hmem x hx t ht)) (h0 _ (hmem x hx t ht)) u w)]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 2 • ω (c + t • y) ![u, w])
      ((2 * t) • ω (c + t • y) ![u, w] + t ^ 2 • fderiv ℝ ω (c + t • y) y ![u, w]) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hφ : HasDerivAt (fun t : ℝ => c + t • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add c
    have h1 := (ContinuousAlternatingMap.apply ℝ E F ![u, w]).hasFDerivAt.comp_hasDerivAt t
      ((hωd _ (hmem x hx t ht)).hasFDerivAt.comp_hasDerivAt t hφ)
    have h2 := (hasDerivAt_pow 2 t).smul h1
    convert h2 using 1
    all_goals first | rfl | (simp; done) | (simp; module)
  have hcont : ContinuousOn (fun t : ℝ => (2 * t) • ω (c + t • y) ![u, w] +
      t ^ 2 • fderiv ℝ ω (c + t • y) y ![u, w]) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have h1 : ContinuousOn (fun t : ℝ => ω (c + t • y)) (Icc 0 1) :=
      hω.continuousOn.comp (by fun_prop) (hmem x hx)
    have h2 : ContinuousOn (fun t : ℝ => fderiv ℝ ω (c + t • y)) (Icc 0 1) :=
      hDc.comp (by fun_prop) (hmem x hx)
    have ha := (ContinuousAlternatingMap.apply ℝ E F ![u, w]).continuous
    refine ContinuousOn.add ?_ ?_
    · exact (continuous_const.mul continuous_id).continuousOn.smul (ha.comp_continuousOn h1)
    · exact (continuous_pow 2).continuousOn.smul
        (ha.comp_continuousOn (h2.clm_apply continuousOn_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)]
  simp only [one_pow, one_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_smul, sub_zero, y, add_sub_cancel]
  rw [hv]

end RicciFlow.Analysis.PoincareLemmaTwoForms
