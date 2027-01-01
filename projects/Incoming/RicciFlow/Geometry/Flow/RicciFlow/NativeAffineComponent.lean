/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineCommutation

/-! # Scalar connection component on parallel affine fields -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Real lowered connection in three varying slots. -/
def nativeConnectionComponent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (u w V : E → E) (p : E) : ℝ :=
  G p (nativeKahlerGamma G p (V p) (w p)) (u p)

/-- At contact only the spatial derivatives of the forcing with
fixed arguments remain in the scalar component equation. -/
def nativeAffineComponentContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
    nativeFrameCover U G → ∀ z ∈ U, ∀ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
    Matrix.of (fun i j => G z (e i) (e j)) = 1 →
    let Γ := nativeKahlerGamma G
    ∀ L : E → ℝ, ContDiffAt ℝ ∞ L z →
    (∀ p ∈ U, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Matrix.of (fun i j => G p (d i) (d j)) = 1 →
      ∀ (u w : E → E) (A D : E →L[ℝ] E), nativeAffineJet u A → nativeAffineJet w D →
        nativeMetricTrace d p (fun q => G q (u q) (w q)) =
          nativeKahlerForcing L (u p) (w p) p -
            2 * ∑ i, G p (A (d i) + Γ p (u p) (d i)) (D (d i) + Γ p (w p) (d i))) →
    ∀ (u w V : E → E) (A D C : E →L[ℝ] E),
      nativeAffineJet u A → nativeAffineJet w D → nativeAffineJet V C →
      A = -Γ z (u z) → D = -Γ z (w z) → C = -Γ z (V z) →
      ContDiffAt ℝ ∞ (nativeConnectionComponent G u w V) z ∧
      2 * nativeMetricTrace e z (nativeConnectionComponent G u w V) =
        fderiv ℝ (nativeKahlerForcing L (u z) (w z)) z (V z) +
        fderiv ℝ (nativeKahlerForcing L (Complex.I • u z) (w z)) z (Complex.I • V z)

open private metric_derivative from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection
open private trace_add from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerTrace
open private affine_regular jet_symmetry from RicciFlow.Geometry.Flow.RicciFlow.NativeAffineProduct

section Tests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "B" => (E →L[ℝ] E →L[ℝ] ℝ)
local notation "EndR" => (E →L[ℝ] E)
local notation "J" => (ContinuousLinearMap.lsmul ℝ ℂ Complex.I : EndR)

private theorem affine_compose (u : E → E) (A D : EndR) (hu : nativeAffineJet u A)
    (hd : ∀ v, D (Complex.I • v) = Complex.I • D v) :
    nativeAffineJet (fun p => D (u p)) (D.comp A) := by
  refine ⟨fun p => D.hasFDerivAt.comp p (hu.1 p), ?_⟩
  intro v
  rw [ContinuousLinearMap.comp_apply, hu.2, hd, ContinuousLinearMap.comp_apply]

private theorem affine_rotate (u : E → E) (A : EndR) (hu : nativeAffineJet u A) :
    nativeAffineJet (fun p => Complex.I • u p) ((J).comp A) :=
  affine_compose u A J hu (fun _ => rfl)

private theorem field_deriv (G : E → B) (z : E) (hg : DifferentiableAt ℝ G z)
    (u w : E → E) (A D : EndR) (hu : nativeAffineJet u A) (hw : nativeAffineJet w D)
    (v : E) : fderiv ℝ (fun p => G p (u p) (w p)) z v =
      fderiv ℝ G z v (u z) (w z) + G z (A v) (w z) + G z (u z) (D v) := by
  rw [((hg.hasFDerivAt.clm_apply (hu.1 z)).clm_apply (hw.1 z)).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

private theorem paired_deriv (G : E → B) (z : E) (hg : DifferentiableAt ℝ G z)
    (hj : ∀ a b, G z (Complex.I • a) (Complex.I • b) = G z a b)
    (u w : E → E) (A D : EndR) (hu : nativeAffineJet u A) (hw : nativeAffineJet w D)
    (v : E) :
    fderiv ℝ (fun p => G p (u p) (w p)) z v +
    fderiv ℝ (fun p => G p (Complex.I • u p) (w p)) z (Complex.I • v) =
      fderiv ℝ G z v (u z) (w z) +
      fderiv ℝ G z (Complex.I • v) (Complex.I • u z) (w z) + 2 * G z (u z) (D v) := by
  rw [field_deriv G z hg u w A D hu hw, field_deriv G z hg _ w _ D (affine_rotate u A hu) hw,
    ContinuousLinearMap.comp_apply, hu.2, hw.2, hj]
  have hj₀ : J (Complex.I • A v) = -A v := by simp [smul_smul]
  rw [hj₀, map_neg (G z), neg_apply]
  ring

private def force_form (L : E → ℝ) (p : E) : B :=
  let H := fderiv ℝ (fderiv ℝ L) p
  show B from -(H + (H.comp J).flip.comp J)

private theorem force_regular (L : E → ℝ) (z : E) (hl : ContDiffAt ℝ ∞ L z) :
    DifferentiableAt ℝ (force_form L) z ∧
    ∀ a b, force_form L z (Complex.I • a) (Complex.I • b) = force_form L z a b := by
  have hd :=
    ((hl.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hf := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).differentiableAt.comp z
    (hd.clm_comp (differentiableAt_const J))
  refine ⟨(hd.add (hf.clm_comp (differentiableAt_const J))).neg, ?_⟩
  intro a b
  change nativeKahlerForcing L (Complex.I • a) (Complex.I • b) z =
    nativeKahlerForcing L a b z
  unfold nativeKahlerForcing
  simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_apply, neg_neg]
  have hs := hl.isSymmSndFDerivAt (by simp)
  rw [hs b a, hs (Complex.I • b) (Complex.I • a), add_comm]

private theorem force_pair (L : E → ℝ) (z : E) (hl : ContDiffAt ℝ ∞ L z)
    (u w : E → E) (A D : EndR) (hu : nativeAffineJet u A) (hw : nativeAffineJet w D)
    (v : E) :
    fderiv ℝ (fun p => nativeKahlerForcing L (u p) (w p) p) z v +
    fderiv ℝ (fun p => nativeKahlerForcing L (Complex.I • u p) (w p) p) z (Complex.I • v) =
      fderiv ℝ (nativeKahlerForcing L (u z) (w z)) z v +
      fderiv ℝ (nativeKahlerForcing L (Complex.I • u z) (w z)) z (Complex.I • v) +
      2 * nativeKahlerForcing L (u z) (D v) z := by
  obtain ⟨hd, hj⟩ := force_regular L z hl
  have h := paired_deriv _ z hd hj u w A D hu hw v
  rw [← metric_derivative _ z hd v (u z) (w z),
    ← metric_derivative _ z hd (Complex.I • v) (Complex.I • u z) (w z)] at h
  exact h

private def fieldTerm (G : E → B) (u w V : E → E) (p : E) : ℝ :=
  fderiv ℝ (fun q => G q (u q) (w q)) p (V p)

private theorem term_regular (G : E → B) (z : E) (hg : ContDiffAt ℝ ∞ G z)
    (u w V : E → E) (A D C : EndR)
    (hu : nativeAffineJet u A) (hw : nativeAffineJet w D) (hv : nativeAffineJet V C) :
    ContDiffAt ℝ ∞ (fieldTerm G u w V) z := by
  have h := (hg.clm_apply (affine_regular u A hu.1).contDiffAt).clm_apply
    (affine_regular w D hw.1).contDiffAt
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply (affine_regular V C hv.1).contDiffAt

variable [FiniteDimensional ℂ E]

private theorem component_point (G : E → B) (U : Set E) (h : nativePositiveChart U G)
    (p : E) (hp : p ∈ U) (u w V : E → E) (A D : EndR)
    (hu : nativeAffineJet u A) (hw : nativeAffineJet w D) :
    fieldTerm G u w V p + fieldTerm G (fun q => Complex.I • u q) w (fun q => Complex.I • V q) p =
      2 * nativeConnectionComponent G u w V p + 2 * G p (u p) (D (V p)) := by
  have hj := h.1.2.2.2.1 p hp
  have hd := (h.2 p hp).1.differentiableAt (by simp)
  have hm := (native_kahler_connection E U G h p hp).2.2.2.2.1
  have hc := (native_kahler_connection E U G h p hp).2.2.1
  let Γ := nativeKahlerGamma G p
  have hJ (a b : E) : Γ (Complex.I • a) b = Complex.I • Γ a b := by
    have h₁ := (native_kahler_connection E U G h p hp).2.2.2.1
    unfold Γ
    rw [hc, h₁, hc b a]
  have h₂ : Γ (Complex.I • V p) (Complex.I • u p) = -Γ (V p) (u p) := by
    rw [hJ]
    have h₁ : Γ (V p) (Complex.I • u p) = Complex.I • Γ (V p) (u p) :=
      (native_kahler_connection E U G h p hp).2.2.2.1 _ _
    rw [h₁, smul_smul, Complex.I_mul_I, neg_one_smul]
  have h₃ : G p (u p) (Γ (V p) (w p)) = nativeConnectionComponent G u w V p :=
    h.1.2.2.1 p hp _ _
  have h₄ : ∀ a b, G p (Complex.I • a) (Complex.I • b) = G p a b := hj
  have h₅ : ∀ a b c, fderiv ℝ G p a b c = G p (Γ a b) c + G p b (Γ a c) := hm
  unfold fieldTerm
  rw [paired_deriv G p hd hj u w A D hu hw, h₅, h₅, h₂, hJ, h₄, map_neg (G p), neg_apply, h₃]
  ring

omit [FiniteDimensional ℂ E] in
private theorem trace_identity (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (z : E) (a b c S : E → ℝ) (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z)
    (hc : ContDiffAt ℝ ∞ c z) (he : ∀ᶠ p in 𝓝 z, a p + b p = 2 * S p + 2 * c p) :
    ContDiffAt ℝ ∞ S z ∧ nativeMetricTrace e z a + nativeMetricTrace e z b =
      2 * nativeMetricTrace e z S + 2 * nativeMetricTrace e z c := by
  have hs : ContDiffAt ℝ ∞ S z := by
    have hf : ContDiffAt ℝ ∞ (fun p => (a p + b p - 2 * c p) / 2) z := by fun_prop
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [he] with p hp
    linarith only [hp]
  have h₁ : a + b =ᶠ[𝓝 z] (S + S) + (c + c) := by
    filter_upwards [he] with p hp
    simp only [Pi.add_apply, ← two_mul]
    exact hp
  have h₂ : nativeMetricTrace e z (a + b) = nativeMetricTrace e z ((S + S) + (c + c)) := by
    unfold nativeMetricTrace
    rw [(h₁.fderiv (𝕜 := ℝ)).fderiv_eq]
  erw [trace_add e z ha hb, trace_add e z (hs.add hs) (hc.add hc),
    trace_add e z hs hs, trace_add e z hc hc, ← two_mul, ← two_mul] at h₂
  exact ⟨hs, h₂⟩

private theorem parallel_rotate (G : E → B) (U : Set E) (h : nativePositiveChart U G)
    (z : E) (hz : z ∈ U) (v : E) (A : EndR) (ha : A = -nativeKahlerGamma G z v) :
    (J).comp A = -nativeKahlerGamma G z (Complex.I • v) := by
  obtain ⟨_, _, hs, hj, _⟩ := native_kahler_connection E U G h z hz
  ext b
  rw [ha, ContinuousLinearMap.comp_apply, neg_apply, map_neg, neg_apply,
    hs (Complex.I • v) b, hj, hs b v]
  rfl

end Tests

/-- The corrected pair of directional derivatives eliminates
both argument derivatives in the forcing. -/
theorem native_affine_component : nativeAffineComponentContract := by
  intro E _ _ _ U G h hcov z hz e he Γ L hl hp u w V A D C hu hw hv ha hd hc
  let J : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let ju := fun p => Complex.I • u p
  let jV := fun p => Complex.I • V p
  have hju : nativeAffineJet ju (J.comp A) := affine_rotate u A hu
  have hjv : nativeAffineJet jV (J.comp C) := affine_rotate V C hv
  have hg := (h.2 z hz).1
  have h₀ (a b : E → E) (P Q : E →L[ℝ] E) (h₁ : nativeAffineJet a P)
      (h₂ : nativeAffineJet b Q) (h₃ : P = -Γ z (a z)) (h₄ : Q = -Γ z (b z)) :
      nativeMetricTrace e z (fieldTerm G a w b) =
        fderiv ℝ (fun p => nativeKahlerForcing L (a p) (w p) p) z (b z) := by
    have hf : ContDiffAt ℝ ∞ (fun p => G p (a p) (w p)) z :=
      (hg.clm_apply (affine_regular a P h₁.1).contDiffAt).clm_apply
        (affine_regular w D hw.1).contDiffAt
    exact native_affine_commutation E U G h hcov z hz e he a w b P D Q _ _ h₁ hw h₂ h₃ hd h₄ hf
      (fun p hpt d hde => hp p hpt d hde a w P D h₁ hw)
  have h₁ := h₀ u V A C hu hv ha hc
  have h₂ := h₀ ju jV _ _ hju hjv (parallel_rotate G U h z hz _ _ ha)
    (parallel_rotate G U h z hz _ _ hc)
  let c := fun p => G p (u p) (D (V p))
  have h₃ : ContDiffAt ℝ ∞ c z :=
    (hg.clm_apply (affine_regular u A hu.1).contDiffAt).clm_apply
      (D.contDiff.contDiffAt.comp z (affine_regular V C hv.1).contDiffAt)
  have h₄ : nativeMetricTrace e z c = nativeKahlerForcing L (u z) (D (V z)) z := by
    have h₅ := hp z hz e he u (fun p => D (V p)) A (D.comp C) hu
      (affine_compose V C D hv hw.2)
    have h₆ (a : E) : G z (A a + Γ z (u z) a) = 0 := by
      rw [ha, neg_apply, neg_add_cancel, map_zero]
    simpa only [h₆, zero_apply, Finset.sum_const_zero, mul_zero, sub_zero] using h₅
  obtain ⟨hs, ht⟩ := trace_identity e z _ _ c (nativeConnectionComponent G u w V)
    (term_regular G z hg u w V _ _ _ hu hw hv)
    (term_regular G z hg ju w jV _ _ _ hju hw hjv) h₃
    (Eventually.mono (h.1.1.eventually_mem hz)
      (fun p hpt => component_point G U h p hpt u w V A D hu hw))
  refine ⟨hs, ?_⟩
  rw [h₁, h₂, h₄] at ht
  dsimp only [ju, jV] at ht
  linarith only [ht, force_pair L z hl u w A D hu hw (V z)]

end DifferentialGeometry.PDE.RicciFlow
end
