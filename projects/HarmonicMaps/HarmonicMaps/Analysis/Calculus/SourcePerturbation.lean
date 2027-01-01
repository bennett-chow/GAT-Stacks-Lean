/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Logic.Equiv.Set
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Actual small source perturbations

For a Lipschitz vector field X and sufficiently small t, the literal map id+tX
is a global bi-Lipschitz homeomorphism fixing the complement of the support.
If X is C1, the same inverse is C1. The literal family identity also controls
inverse points and their parameter derivatives; continuity of DX suffices for
the derivative of DΦ_t evaluated at the inverse point.
-/

section
section

noncomputable section

open Function Set
open scoped NNReal

/-- A bijection fixing the complement of a set preserves that set. -/
theorem Equiv.image_eq_self_of_eqOn_compl {α : Type*} (e : α ≃ α) {s : Set α}
    (h : Set.EqOn e id sᶜ) : e '' s = s := by
  have hc := h.image_eq_self
  rw [e.image_compl] at hc
  simpa only [compl_compl] using congrArg (fun t : Set α => tᶜ) hc

namespace LipschitzWith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A globally small Lipschitz perturbation of the identity gives a literal
global homeomorphism with the standard forward and inverse constants. -/
theorem exists_homeomorph_add {X : E → E} {c : ℝ≥0}
    (hX : LipschitzWith c X) (hc : c < 1) :
    ∃ Φ : E ≃ₜ E, (∀ x, Φ x = x + X x) ∧
      LipschitzWith (1 + c) Φ ∧ LipschitzWith (1 - c)⁻¹ Φ.symm := by
  have happ : ApproximatesLinearOn (fun x => x + X x)
      ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) univ c := by
    intro x _ y _
    change ‖x + X x - (y + X y) - (x - y)‖ ≤ (c : ℝ) * ‖x - y‖
    rw [show x + X x - (y + X y) - (x - y) = X x - X y by abel]
    simpa only [dist_eq_norm] using hX.dist_le_mul x y
  have hthreshold : Subsingleton E ∨
      c < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · let : Nontrivial E := hE
      exact Or.inr (by simpa using hc)
  let Φ : E ≃ₜ E := happ.toHomeomorph (fun x => x + X x) hthreshold
  have hΦ : ∀ x, Φ x = x + X x := fun _ => rfl
  have hanti : AntilipschitzWith (1 - c)⁻¹ (fun x => x + X x) := by
    simpa only [inv_one, id_eq] using
      (AntilipschitzWith.id (α := E)).add_lipschitzWith hX (by simpa using hc)
  have hantiΦ : AntilipschitzWith (1 - c)⁻¹ Φ := hanti
  refine ⟨Φ, hΦ, ?_, hantiΦ.to_rightInverse Φ.apply_symm_apply⟩
  exact (LipschitzWith.id : LipschitzWith 1 (id : E → E)).add hX

/-- The actual map `x ↦ x + t • X x` is globally bi-Lipschitz when
`‖t‖ * L < 1`. Its inverse fixes every zero of `X`, and every set containing
the support of `X` is preserved in both image and preimage. -/
theorem exists_homeomorph_add_smul {X : E → E} {L : ℝ≥0}
    (hX : LipschitzWith L X) (t : ℝ) (ht : ‖t‖₊ * L < 1) :
    ∃ Φ : E ≃ₜ E, (∀ x, Φ x = x + t • X x) ∧
      LipschitzWith (1 + ‖t‖₊ * L) Φ ∧
      LipschitzWith (1 - ‖t‖₊ * L)⁻¹ Φ.symm ∧
      (∀ x ∉ Function.support X, Φ x = x ∧ Φ.symm x = x) ∧
      (∀ Ω : Set E, Function.support X ⊆ Ω → Φ '' Ω = Ω ∧ Φ ⁻¹' Ω = Ω) := by
  have hscaled : LipschitzWith (‖t‖₊ * L) (fun x => t • X x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm]
    calc
      ‖t‖ * ‖X x - X y‖ ≤ ‖t‖ * ((L : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [dist_eq_norm] using hX.dist_le_mul x y) (norm_nonneg t)
      _ = (‖t‖ * (L : ℝ)) * ‖x - y‖ := (mul_assoc _ _ _).symm
  obtain ⟨Φ, hΦ, hLip, hInv⟩ := hscaled.exists_homeomorph_add ht
  have hfixed : ∀ x ∉ Function.support X, Φ x = x := by
    intro x hx
    have hz : X x = 0 := by
      by_contra hne
      exact hx hne
    rw [hΦ, hz, smul_zero, add_zero]
  refine ⟨Φ, hΦ, hLip, hInv, ?_, ?_⟩
  · intro x hx
    refine ⟨hfixed x hx, ?_⟩
    apply Φ.injective
    rw [Φ.apply_symm_apply, hfixed x hx]
  · intro Ω hΩ
    have hcompl : Set.EqOn Φ id Ωᶜ := by
      intro x hx
      exact hfixed x (fun hs => hx (hΩ hs))
    have himage : Φ '' Ω = Ω := Φ.toEquiv.image_eq_self_of_eqOn_compl hcompl
    refine ⟨himage, ?_⟩
    calc
      Φ ⁻¹' Ω = Φ ⁻¹' (Φ '' Ω) := congrArg (fun s : Set E => Φ ⁻¹' s) himage.symm
      _ = Ω := Φ.injective.preimage_image Ω

end LipschitzWith

end

end

section

noncomputable section

open Function Set
open scoped ContDiff NNReal

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A small C1 Lipschitz perturbation of the identity has a C1 inverse on the
same global homeomorphism. The forward derivative, inverse derivative, and
both global derivative bounds follow from the actual field and smallness. -/
theorem contDiff_symm_of_eq_add_smul
    (Φ : E ≃ₜ E) {X : E → E} {L : ℝ≥0} (t : ℝ)
    (hΦ : ∀ x, Φ x = x + t • X x) (hX : ContDiff ℝ 1 X)
    (hLipX : LipschitzWith L X) (ht : ‖t‖₊ * L < 1) :
    ContDiff ℝ 1 (Φ : E → E) ∧ ContDiff ℝ 1 (Φ.symm : E → E) ∧
      (∀ x, HasFDerivAt Φ (ContinuousLinearMap.id ℝ E + t • fderiv ℝ X x) x) ∧
      (∀ y, HasFDerivAt Φ.symm
        (ContinuousLinearMap.inverse
          (ContinuousLinearMap.id ℝ E + t • fderiv ℝ X (Φ.symm y))) y) ∧
      (∀ x, ‖fderiv ℝ (Φ : E → E) x‖ ≤ (1 + ‖t‖₊ * L : ℝ≥0)) ∧
      (∀ y, ‖fderiv ℝ (Φ.symm : E → E) y‖ ≤ ((1 - ‖t‖₊ * L)⁻¹ : ℝ≥0)) := by
  have hΦfun : (Φ : E → E) = fun x => x + t • X x := funext hΦ
  have hforward : ContDiff ℝ 1 (Φ : E → E) := by
    rw [hΦfun]
    exact contDiff_id.add (contDiff_const.smul hX)
  have hderiv (x : E) :
      HasFDerivAt Φ (ContinuousLinearMap.id ℝ E + t • fderiv ℝ X x) x := by
    rw [hΦfun]
    exact (hasFDerivAt_id x).add ((hX.differentiable_one x).hasFDerivAt.const_smul t)
  have htReal : ‖t‖ * (L : ℝ) < 1 := by
    exact_mod_cast ht
  have hsmall (x : E) : ‖-(t • fderiv ℝ X x)‖ < 1 := by
    rw [norm_neg, norm_smul]
    exact (mul_le_mul_of_nonneg_left
      (norm_fderiv_le_of_lipschitz ℝ hLipX) (norm_nonneg t)).trans_lt htReal
  let A (x : E) : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofUnit (Units.oneSub (-(t • fderiv ℝ X x)) (hsmall x))
  have hA (x : E) :
      (A x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + t • fderiv ℝ X x := by
    ext v
    change v - -(t • fderiv ℝ X x v) = v + t • fderiv ℝ X x v
    exact sub_neg_eq_add _ _
  have hderivA (x : E) : HasFDerivAt Φ (A x : E →L[ℝ] E) x := by
    rw [hA]
    exact hderiv x
  have hinverse : ContDiff ℝ 1 (Φ.symm : E → E) :=
    Φ.contDiff_symm hderivA hforward
  have hinverseDeriv (y : E) : HasFDerivAt Φ.symm
      (ContinuousLinearMap.inverse
        (ContinuousLinearMap.id ℝ E + t • fderiv ℝ X (Φ.symm y))) y := by
    rw [← hA (Φ.symm y), ContinuousLinearMap.inverse_equiv]
    exact Φ.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ y) (hderivA (Φ.symm y))
  have hscaled : LipschitzWith (‖t‖₊ * L) (fun x => t • X x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnnorm]
    calc
      ‖t‖ * ‖X x - X y‖ ≤ ‖t‖ * ((L : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [dist_eq_norm] using hLipX.dist_le_mul x y) (norm_nonneg t)
      _ = (‖t‖ * (L : ℝ)) * ‖x - y‖ := (mul_assoc _ _ _).symm
  have hLip : LipschitzWith (1 + ‖t‖₊ * L) Φ := by
    rw [hΦfun]
    exact (LipschitzWith.id : LipschitzWith 1 (id : E → E)).add hscaled
  have hanti : AntilipschitzWith (1 - ‖t‖₊ * L)⁻¹ Φ := by
    rw [hΦfun]
    simpa only [inv_one, id_eq] using
      (AntilipschitzWith.id (α := E)).add_lipschitzWith hscaled (by simpa using ht)
  have hInvLip : LipschitzWith (1 - ‖t‖₊ * L)⁻¹ Φ.symm :=
    hanti.to_rightInverse Φ.apply_symm_apply
  exact ⟨hforward, hinverse, hderiv, hinverseDeriv,
    fun _ => norm_fderiv_le_of_lipschitz ℝ hLip,
    fun _ => norm_fderiv_le_of_lipschitz ℝ hInvLip⟩

end Homeomorph

end

end

end

section
noncomputable section

open Filter Function Set
open scoped ContDiff NNReal Topology

/-- Multiplication by the parameter makes a convergent vector coefficient
first-order differentiable at zero. No derivative of that coefficient is needed. -/
theorem hasDerivAt_id_smul_of_tendsto_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {a : F} (hg : Tendsto g (𝓝 0) (𝓝 a)) :
    HasDerivAt (fun t => t • g t) a 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hg.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using ht
  simp only [slope_def_module, sub_zero, zero_smul, inv_smul_smul₀ ht0]

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A literal Lipschitz perturbation near parameter zero controls the SAME
inverse points uniformly in the spatial point. No family continuity is assumed. -/
theorem eventually_norm_symm_sub_le_of_eq_add_smul
    (Φ : ℝ → E ≃ₜ E) {X : E → E} {L : ℝ≥0}
    (hΦ : ∀ᶠ t in 𝓝 0, ∀ x, Φ t x = x + t • X x)
    (hX : LipschitzWith L X) :
    ∀ᶠ t in 𝓝 0, ∀ y, ‖(Φ t).symm y - y‖ ≤ 2 * ‖t‖ * ‖X y‖ := by
  have htend : Tendsto (fun t : ℝ => ‖t‖ * (L : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, norm_zero, zero_mul] using
      (tendsto_id.norm.mul_const (L : ℝ) :
        Tendsto (fun t : ℝ => ‖t‖ * (L : ℝ)) (𝓝 0) (𝓝 (‖(0 : ℝ)‖ * L)))
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ * (L : ℝ) < 1 / 2 :=
    htend.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [hΦ, hsmall] with t hmap ht
  intro y
  let z := (Φ t).symm y
  have heq : y = z + t • X z := by
    simpa only [z, (Φ t).apply_symm_apply] using hmap z
  have hdiff : z - y = -(t • X z) := by
    calc
      z - y = z - (z + t • X z) := congrArg (fun w => z - w) heq
      _ = -(t • X z) := by abel
  have hnorm : ‖z - y‖ = ‖t‖ * ‖X z‖ := by
    rw [hdiff, norm_neg, norm_smul]
  have hLip : ‖X z - X y‖ ≤ (L : ℝ) * ‖z - y‖ := by
    simpa only [dist_eq_norm] using hX.dist_le_mul z y
  have hXbound : ‖X z‖ ≤ ‖X y‖ + (L : ℝ) * ‖z - y‖ :=
    (norm_le_norm_add_norm_sub' (X z) (X y)).trans (add_le_add le_rfl hLip)
  have hmul := mul_le_mul_of_nonneg_left hXbound (norm_nonneg t)
  have habsorb := mul_le_mul_of_nonneg_right ht.le (norm_nonneg (z - y))
  change ‖z - y‖ ≤ 2 * ‖t‖ * ‖X y‖
  nlinarith

/-- The actual inverse points of a Lipschitz identity perturbation tend to the
original point as the parameter tends to zero. -/
theorem tendsto_symm_of_eventually_eq_add_smul
    (Φ : ℝ → E ≃ₜ E) {X : E → E} {L : ℝ≥0}
    (hΦ : ∀ᶠ t in 𝓝 0, ∀ x, Φ t x = x + t • X x)
    (hX : LipschitzWith L X) (y : E) :
    Tendsto (fun t => (Φ t).symm y) (𝓝 0) (𝓝 y) := by
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm'
    ((eventually_norm_symm_sub_le_of_eq_add_smul Φ hΦ hX).mono fun t ht => ht y) ?_
  simpa only [id_eq, norm_zero, mul_zero, zero_mul] using
    ((tendsto_const_nhds.mul tendsto_id.norm).mul_const ‖X y‖ :
      Tendsto (fun t : ℝ => 2 * ‖t‖ * ‖X y‖) (𝓝 0) (𝓝 (2 * ‖(0 : ℝ)‖ * ‖X y‖)))

/-- The inverse point has parameter derivative minus the original vector
field. Lipschitz regularity suffices; no spatial derivative of X is used. -/
theorem hasDerivAt_symm_of_eventually_eq_add_smul
    (Φ : ℝ → E ≃ₜ E) {X : E → E} {L : ℝ≥0}
    (hΦ : ∀ᶠ t in 𝓝 0, ∀ x, Φ t x = x + t • X x)
    (hX : LipschitzWith L X) (y : E) :
    HasDerivAt (fun t => (Φ t).symm y) (-X y) 0 := by
  have hcoef : Tendsto (fun t => -X ((Φ t).symm y)) (𝓝 0) (𝓝 (-X y)) :=
    (hX.continuous.continuousAt.tendsto.comp
      (tendsto_symm_of_eventually_eq_add_smul Φ hΦ hX y)).neg
  have hderiv := (hasDerivAt_id_smul_of_tendsto_zero hcoef).const_add y
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [hΦ] with t ht
  have heq : y = (Φ t).symm y + t • X ((Φ t).symm y) := by
    simpa only [(Φ t).apply_symm_apply] using ht ((Φ t).symm y)
  have hz : (Φ t).symm y = y - t • X ((Φ t).symm y) :=
    eq_sub_iff_add_eq.mpr heq.symm
  simpa only [sub_eq_add_neg, smul_neg] using hz

/-- The coefficient `I+t DX(Φ_t⁻¹ y)` has derivative DX(y) at zero.
Only continuity of DX from C1 is used, not a derivative of DX. -/
theorem hasDerivAt_id_add_smul_fderiv_symm
    (Φ : ℝ → E ≃ₜ E) {X : E → E} {L : ℝ≥0}
    (hΦ : ∀ᶠ t in 𝓝 0, ∀ x, Φ t x = x + t • X x)
    (hLipX : LipschitzWith L X) (hX : ContDiff ℝ 1 X) (y : E) :
    HasDerivAt
      (fun t => ContinuousLinearMap.id ℝ E + t • fderiv ℝ X ((Φ t).symm y))
      (fderiv ℝ X y) 0 := by
  have hcoef : Tendsto (fun t => fderiv ℝ X ((Φ t).symm y))
      (𝓝 0) (𝓝 (fderiv ℝ X y)) :=
    (hX.continuous_fderiv one_ne_zero).continuousAt.tendsto.comp
      (tendsto_symm_of_eventually_eq_add_smul Φ hΦ hLipX y)
  exact (hasDerivAt_id_smul_of_tendsto_zero hcoef).const_add (ContinuousLinearMap.id ℝ E)

/-- The actual spatial derivative of Φ_t evaluated at the SAME inverse point
has parameter derivative DX(y) at zero. The exact spatial derivative formula
is derived from the literal family identity rather than supplied as a premise. -/
theorem hasDerivAt_fderiv_at_symm_of_eventually_eq_add_smul
    (Φ : ℝ → E ≃ₜ E) {X : E → E} {L : ℝ≥0}
    (hΦ : ∀ᶠ t in 𝓝 0, ∀ x, Φ t x = x + t • X x)
    (hLipX : LipschitzWith L X) (hX : ContDiff ℝ 1 X) (y : E) :
    HasDerivAt (fun t => fderiv ℝ (Φ t : E → E) ((Φ t).symm y))
      (fderiv ℝ X y) 0 := by
  apply (hasDerivAt_id_add_smul_fderiv_symm Φ hΦ hLipX hX y).congr_of_eventuallyEq
  filter_upwards [hΦ] with t ht
  have hfun : (Φ t : E → E) = fun x => x + t • X x := funext ht
  rw [hfun]
  exact ((hasFDerivAt_id ((Φ t).symm y)).add
    ((hX.differentiable_one ((Φ t).symm y)).hasFDerivAt.const_smul t)).fderiv

end Homeomorph

end

end
