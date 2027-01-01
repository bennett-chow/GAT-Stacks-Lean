/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeMovingTrace

/-! # Commutation at a parallel affine contact -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The trace of the derivative along V at z for a function
satisfying the full affine product identity near z. -/
def nativeAffineCommutationContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
    nativeFrameCover U G → ∀ z ∈ U, ∀ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
    Matrix.of (fun i j => G z (e i) (e j)) = 1 →
    let Γ := nativeKahlerGamma G
    ∀ (u w V : E → E) (A D C : E →L[ℝ] E) (f F : E → ℝ),
      nativeAffineJet u A → nativeAffineJet w D → nativeAffineJet V C →
      A = -Γ z (u z) → D = -Γ z (w z) → C = -Γ z (V z) →
      ContDiffAt ℝ ∞ f z →
      (∀ p ∈ U, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
        Matrix.of (fun i j => G p (d i) (d j)) = 1 →
        nativeMetricTrace d p f = F p -
          2 * ∑ i, G p (A (d i) + Γ p (u p) (d i)) (D (d i) + Γ p (w p) (d i))) →
      nativeMetricTrace e z (fun p => fderiv ℝ f p (V p)) = fderiv ℝ F z (V z)

open private affine_regular from RicciFlow.Geometry.Flow.RicciFlow.NativeAffineProduct
open private metric_derivative from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection

section Contact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "B" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "EndR" => (E →L[ℝ] E)

private theorem third_swap (f : E → ℝ) (z : E) (h : ContDiffAt ℝ ∞ f z) (v a : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z a a v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z v a a := by
  let H := fderiv ℝ (fderiv ℝ f)
  have hd := h.fderiv_right (m := ∞) (by simp)
  have he : (fun p => H p a v) =ᶠ[𝓝 z] (fun p => H p v a) := by
    filter_upwards [(h.of_le (m := 2) (by simp)).eventually (by simp)] with p hp
    exact hp.isSymmSndFDerivAt (by simp) a v
  have h₁ := metric_derivative H z
    ((hd.fderiv_right (m := 1) (by simp)).differentiableAt_one) a
  change fderiv ℝ H z a a v = _
  rw [← h₁ a v, he.fderiv_eq, h₁ v a]
  exact congrArg (fun L => L a) (hd.isSymmSndFDerivAt (by simp) a v)

private theorem direction_hessian (f : E → ℝ) (z : E) (h : ContDiffAt ℝ ∞ f z)
    (V : E → E) (C : EndR) (hv : nativeAffineJet V C) (a : E) :
    fderiv ℝ (fderiv ℝ (fun p => fderiv ℝ f p (V p))) z a a =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (V z) a a +
      fderiv ℝ (fderiv ℝ f) z (C a) a + fderiv ℝ (fderiv ℝ f) z a (C a) := by
  let k := fun p => fderiv ℝ f p (V p)
  let H := fderiv ℝ (fderiv ℝ f)
  have hd := h.fderiv_right (m := ∞) (by simp)
  have hk : ContDiffAt ℝ ∞ k z := hd.clm_apply (affine_regular V C hv.1).contDiffAt
  have he : (fun p => fderiv ℝ k p a) =ᶠ[𝓝 z]
      fun p => fderiv ℝ f p (C a) + H p a (V p) := by
    filter_upwards [(hd.of_le (m := 1) (by simp)).eventually (by simp)] with p hp
    unfold k
    rw [(hp.differentiableAt_one.hasFDerivAt.clm_apply (hv.1 p)).fderiv]
    rfl
  have h₁ := (hd.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (C a) z)
  have h₂ := ((hd.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) a z)).clm_apply (hv.1 z)
  have hx := congrArg (fun L => L a) (he.fderiv_eq.trans (h₁.fun_add h₂).fderiv)
  rw [fderiv_clm_apply ((hk.fderiv_right (m := 1) (by simp)).differentiableAt_one)
    (differentiableAt_const a)] at hx
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, zero_add] at hx
  unfold k at hx
  rw [hx, third_swap f z h, h.isSymmSndFDerivAt (by simp) (C a) a]
  ring

private def productError (G : E → B) (R S : E → EndR) (p : E) : B :=
  ((G p).comp (R p)).flip.comp (S p)

private theorem product_vanish (G : E → B) (R S : E → EndR) (z : E)
    (hg : DifferentiableAt ℝ G z) (hr : DifferentiableAt ℝ R z)
    (hs : DifferentiableAt ℝ S z) (hr₀ : R z = 0) (hs₀ : S z = 0) :
    productError G R S z = 0 ∧ HasFDerivAt (productError G R S) (0 : E →L[ℝ] B) z := by
  let K := fun p => ((G p).comp (R p)).flip
  have hk : DifferentiableAt ℝ K z :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).differentiableAt.comp z (hg.clm_comp hr)
  have h₀ : K z = 0 := by
    ext u w
    simp [K, hr₀]
  have hx := hk.hasFDerivAt.clm_comp hs.hasFDerivAt
  constructor
  · ext u w
    simp [productError, hs₀]
  · refine hx.congr_fderiv ?_
    ext v u w
    simp [h₀, hs₀]

variable [FiniteDimensional ℂ E]

private theorem correction_regular (G : E → B) (z : E)
    (hg : ContDiffAt ℝ ∞ G z) (hi : (G z).IsInvertible) (u : E → E) (A : EndR)
    (hu : nativeAffineJet u A) :
    DifferentiableAt ℝ (fun p => A + nativeKahlerGamma G p (u p)) z := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let I : EndR := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  have hinv : DifferentiableAt ℝ (fun p => (G p).inverse) z :=
    ((hi.contDiffAt_map_inverse (n := 1)).comp z (hg.of_le (by simp))).differentiableAt_one
  have hd := (hg.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have du := (hu.1 z).differentiableAt
  have hj := I.differentiableAt.comp z du
  have hd₁ := (hd.clm_apply hj).clm_comp (differentiableAt_const I)
  exact (differentiableAt_const A).add (hinv.clm_comp
    (((hd.clm_apply du).sub hd₁).const_smul (2 : ℝ)⁻¹))

end Contact

/-- Differentiate the entire tensor before tracing. The two
error factors vanish at contact, so the error contributes
neither to the value nor to the derivative. -/
theorem native_affine_commutation : nativeAffineCommutationContract := by
  intro E _ _ _ U G h hcov z hz e he Γ u w V A D C f F hu hw hv ha hd hc hf hp
  let R := fun p => A + Γ p (u p)
  let S := fun p => D + Γ p (w p)
  have hr : R z = 0 := by unfold R; rw [ha, neg_add_cancel]
  have hs : S z = 0 := by unfold S; rw [hd, neg_add_cancel]
  have hg := (h.2 z hz).1
  have hi := (native_kahler_connection E U G h z hz).1
  have hr₁ : DifferentiableAt ℝ R z := correction_regular G z hg hi u A hu
  have hs₁ : DifferentiableAt ℝ S z := correction_regular G z hg hi w D hw
  obtain ⟨h₀, h₁⟩ := product_vanish G R S z (hg.differentiableAt (by simp)) hr₁ hs₁ hr hs
  let H := fderiv ℝ (fderiv ℝ f)
  let Q := fun p => (2 : ℝ) • productError G R S p - H p
  have hQ : Q z = -H z := by simp [Q, h₀]
  have dh : DifferentiableAt ℝ H z :=
    ((hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hQ₁ : HasFDerivAt Q (-fderiv ℝ H z) z := by
    refine ((h₁.const_smul (2 : ℝ)).sub dh.hasFDerivAt).congr_fderiv ?_
    simp
  have ht (p) (hp' : p ∈ U) (d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
      (hd' : Matrix.of (fun i j => G p (d i) (d j)) = 1) :
      F p = ∑ i, Q p (d i) (d i) := by
    have ht₀ := hp p hp' d hd'
    have h₂ (a : E) : Q p a a =
        2 * G p (A a + Γ p (u p) a) (D a + Γ p (w p) a) - H p a a := rfl
    simp only [h₂, Finset.sum_sub_distrib, ← Finset.mul_sum]
    unfold nativeMetricTrace at ht₀
    unfold H
    linarith only [ht₀]
  have htr := (native_moving_trace E U G h hcov z hz e Q F he hQ₁.differentiableAt ht).2 (V z)
  rw [htr, hQ₁.fderiv, hQ]
  unfold nativeMetricTrace
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [direction_hessian f z hf V C hv, hc]
  simp only [neg_apply, map_neg, H, Γ]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
