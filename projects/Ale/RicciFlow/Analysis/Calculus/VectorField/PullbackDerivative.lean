/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Differentiating transported vector fields

The derivative of a spatial derivative in a smooth parameter family is the
spatial derivative of its velocity. The hypotheses and conclusion are local.
-/

noncomputable section
open Filter ContinuousLinearMap
open scoped Topology ContDiff

namespace VectorField
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mixed differentiation for a vector-valued parameter family, as an equality
of continuous linear maps rather than only after scalar evaluation. -/
theorem hasDerivAt_fderiv_parameter {Φ : ℝ → E → F} {V : E → F} {t : ℝ} {x : E}
    (hΦ : ContDiffAt ℝ 2 (Function.uncurry Φ) (t, x))
    (hV : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => Φ s y) (V y) t) :
    HasDerivAt (fun s => fderiv ℝ (Φ s) x) (fderiv ℝ V x) t := by
  let D := fderiv ℝ (Function.uncurry Φ)
  let D₂ := fderiv ℝ D (t, x)
  have hD : DifferentiableAt ℝ D (t, x) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have ht : HasDerivAt (fun s => D (s, x)) (D₂ (1, 0)) t :=
    hD.hasFDerivAt.comp_hasDerivAt t hline
  have hpart := (((compL ℝ E (ℝ × E) F).flip (inr ℝ ℝ E)).hasFDerivAt).comp_hasDerivAt t ht
  have hspatial : (fun s => fderiv ℝ (Φ s) x) =ᶠ[𝓝 t]
      (fun s => (D (s, x)).comp (inr ℝ ℝ E)) := by
    have hev := ((continuousAt_id.prodMk continuousAt_const).eventually
      (hΦ.eventually (by norm_num))).mono fun s hs => hs.differentiableAt (by norm_num)
    filter_upwards [hev] with s hs
    have hc := hs.hasFDerivAt.comp x
      ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    convert hc.fderiv using 1 <;> ext v <;> rfl
  have hvel : V =ᶠ[𝓝 x] (fun y => D (t, y) (1, 0)) := by
    have hev := ((continuousAt_const.prodMk continuousAt_id).eventually
      (hΦ.eventually (by norm_num))).mono fun y hy => hy.differentiableAt (by norm_num)
    filter_upwards [hV, hev] with y hy hΦy
    have hliney : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    apply hy.unique
    simpa only [D, Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      hΦy.hasFDerivAt.comp_hasDerivAt t hliney
  have hvd := (hD.hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).clm_apply
      (hasFDerivAt_const (1, (0 : E)) x)
  have hswap : (D₂ (1, 0)).comp (inr ℝ ℝ E) = fderiv ℝ V x := by
    rw [hvel.fderiv_eq]
    have hveq := hvd.fderiv
    simp only [Function.comp_def] at hveq
    rw [hveq]
    ext v
    simpa only [D₂, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.inr_apply, map_zero, zero_add] using
      hΦ.isSymmSndFDerivAt (by norm_num) (1, 0) (0, v)
  rw [← hswap]
  exact hpart.congr_of_eventuallyEq hspatial

/-- Infinitesimal pullback, expressed by the actual transport equation. If
`DΦ_t(x) P(t) = W(Φ_t(x))` and `Φ_0` is locally the identity, then the derivative
of the transported vector is the Lie bracket of the velocity and `W`.
Differentiability of `P` suffices; no bracket identity is assumed. -/
theorem hasDerivAt_of_transport {Φ : ℝ → E → E} {V W : E → E}
    {P : ℝ → E} {x : E}
    (hΦ : ContDiffAt ℝ 2 (Function.uncurry Φ) (0, x))
    (hV : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => Φ s y) (V y) 0)
    (hzero : Φ 0 =ᶠ[𝓝 x] id) (hW : DifferentiableAt ℝ W x)
    (hP : DifferentiableAt ℝ P 0)
    (htransport : ∀ᶠ s in 𝓝 (0 : ℝ),
      fderiv ℝ (Φ s) x (P s) = W (Φ s x)) :
    HasDerivAt P (lieBracket ℝ V W x) 0 := by
  have hbase : Φ 0 x = x := hzero.self_of_nhds
  have hDzero : fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ E := by
    rw [hzero.fderiv_eq, fderiv_id]
  have hPzero : P 0 = W x := by
    simpa only [hDzero, hbase, ContinuousLinearMap.id_apply] using
      htransport.self_of_nhds
  have hleft := (hasDerivAt_fderiv_parameter hΦ hV).clm_apply hP.hasDerivAt
  have hright := hW.hasFDerivAt.comp_hasDerivAt_of_eq 0 hV.self_of_nhds hbase.symm
  have heq : (fun s => fderiv ℝ (Φ s) x (P s)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => W (Φ s x)) := htransport
  have he := (hleft.congr_of_eventuallyEq heq.symm).unique hright
  rw [hDzero, hPzero, ContinuousLinearMap.id_apply] at he
  have hd : deriv P 0 = lieBracket ℝ V W x := by
    unfold lieBracket
    exact (eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using he)
  exact hd ▸ hP.hasDerivAt

end VectorField
