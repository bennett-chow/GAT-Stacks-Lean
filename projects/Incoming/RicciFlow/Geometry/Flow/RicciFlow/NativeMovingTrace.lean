/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineProduct

/-! # Differentiating the real metric trace -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A normalized real basis exists separately at each chart point. -/
def nativeFrameCover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ p ∈ U, ∃ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
    Matrix.of (fun i j => G p (d i) (d j)) = 1

/-- Real metric trace of any differentiable bilinear field.
There is no smooth moving orthonormal basis among the inputs. -/
def nativeMovingTraceContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (G : E → E →L[ℝ] E →L[ℝ] ℝ), nativePositiveChart U G →
    nativeFrameCover U G → ∀ z ∈ U, ∀ (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
      (Q : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ),
    Matrix.of (fun i j => G z (e i) (e j)) = 1 → DifferentiableAt ℝ Q z →
    (∀ p ∈ U, ∀ d : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Matrix.of (fun i j => G p (d i) (d j)) = 1 → f p = ∑ i, Q p (d i) (d i)) →
    let Γ := nativeKahlerGamma G
    DifferentiableAt ℝ f z ∧ ∀ v, fderiv ℝ f z v =
      ∑ i, (fderiv ℝ Q z v (e i) (e i) - Q z (Γ z v (e i)) (e i) -
        Q z (e i) (Γ z v (e i)))

section Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "ι" => Fin (Module.finrank ℝ E)
local notation "Frame" => Module.Basis ι ℝ E
local notation "B" => (E →L[ℝ] E →L[ℝ] ℝ)

private theorem transpose_trace (g h : B) (e d : Frame)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1)
    (hd : Matrix.of (fun i j => h (d i) (d j)) = 1)
    (Q : B) (r s : ι → E) (hrs : ∀ i j, h (d j) (r i) = g (e i) (s j)) :
    ∑ i, Q (e i) (r i) = ∑ j, Q (s j) (d j) := by
  have h₁ (i : ι) : Q (e i) (r i) = ∑ j, g (e i) (s j) * Q (e i) (d j) := by
    have ht := congrArg (Q (e i)) (native_frame_resolve h d hd (r i))
    simpa only [map_sum, map_smul, smul_eq_mul, hrs] using ht.symm
  simp_rw [h₁]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht := congrArg (Q.flip (d j)) (native_frame_resolve g e he (s j))
  simpa only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.flip_apply] using ht

variable [FiniteDimensional ℂ E]

private def moving_dual (G : E → B) (z a p : E) : E :=
  (G p).inverse (G z a)

private theorem dual_variation (G : E → B) (U : Set E) (h : nativePositiveChart U G)
    (z : E) (hz : z ∈ U) (a : E) :
    moving_dual G z a z = a ∧ DifferentiableAt ℝ (moving_dual G z a) z ∧
    ∀ v b : E, G z b (fderiv ℝ (moving_dual G z a) z v + nativeKahlerGamma G z v a) =
      G z a (-nativeKahlerGamma G z v b) := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hg := native_kahler_connection E U G h
  have hi := (hg z hz).1
  have hr : moving_dual G z a z = a := hi.inverse_apply_self a
  have hd := (h.2 z hz).1
  have dh : DifferentiableAt ℝ (moving_dual G z a) z :=
    ((hi.contDiffAt_map_inverse (n := 1)).comp z (hd.of_le (by simp)))
      |>.differentiableAt_one.clm_apply (differentiableAt_const _)
  refine ⟨hr, dh, ?_⟩
  intro v b
  have he : (fun p => G p (moving_dual G z a p)) =ᶠ[𝓝 z] (fun _ => G z a) := by
    filter_upwards [h.1.1.mem_nhds hz] with p hp
    exact (hg p hp).1.self_apply_inverse _
  have h₁ := congrArg (fun L => L v b) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_clm_apply (hd.differentiableAt (by simp)) dh, hr, fderiv_fun_const] at h₁
  change G z (fderiv ℝ (moving_dual G z a) z v) b + fderiv ℝ G z v a b = 0 at h₁
  have hs : ∀ x y, G z x y = G z y x := h.1.2.2.1 z hz
  rw [hs b, map_add (G z), add_apply, map_neg]
  linarith only [h₁, (hg z hz).2.2.2.2.1 v a b]

private theorem trace_dual (G : E → B) (U : Set E) (h : nativePositiveChart U G)
    (hcov : nativeFrameCover U G) (z : E) (e : Frame)
    (he : Matrix.of (fun i j => G z (e i) (e j)) = 1)
    (Q : E → B) (f : E → ℝ)
    (hf : ∀ p ∈ U, ∀ d : Frame, Matrix.of (fun i j => G p (d i) (d j)) = 1 →
      f p = ∑ i, Q p (d i) (d i)) (p : E) (hp : p ∈ U) :
    f p = ∑ i, Q p (e i) (moving_dual G z (e i) p) := by
  obtain ⟨d, hd⟩ := hcov p hp
  have hi := (native_kahler_connection E U G h p hp).1
  rw [hf p hp d hd]
  symm
  apply transpose_trace (G z) (G p) e d he hd _ _ d
  intro i j
  have hs : ∀ a b, G p a b = G p b a := h.1.2.2.1 p hp
  unfold moving_dual
  rw [hs, hi.self_apply_inverse]

omit [FiniteDimensional ℂ E] in
private theorem dual_entry (Q : E → B) (z a : E) (hd : DifferentiableAt ℝ Q z)
    (r : E → E) (hr : DifferentiableAt ℝ r z) (h₀ : r z = a) (v : E) :
    fderiv ℝ (fun p => Q p a (r p)) z v =
      fderiv ℝ Q z v a a + Q z a (fderiv ℝ r z v) := by
  have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) a z)).clm_apply hr.hasFDerivAt
  simpa [h₀, add_comm] using congrArg (fun L => L v) h.fderiv

end Dual

/-- Freeze a normalized basis and use its moving metric dual
for the second argument. Transposition gives the other correction. -/
theorem native_moving_trace : nativeMovingTraceContract := by
  intro E _ _ _ U G h hcov z hz e Q f he hd hf Γ
  let r := fun i => moving_dual G z (e i)
  let t := fun i p => Q p (e i) (r i p)
  have ht : f =ᶠ[𝓝 z] fun p => ∑ i, t i p := by
    filter_upwards [h.1.1.mem_nhds hz] with p hp
    exact trace_dual G U h hcov z e he Q f hf p hp
  have hr := fun i => dual_variation G U h z hz (e i)
  have hd₁ (i) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (t i) z :=
    (hd.clm_apply (differentiableAt_const (e i))).clm_apply (hr i).2.1
  refine ⟨(DifferentiableAt.fun_sum hd₁).congr_of_eventuallyEq ht, ?_⟩
  intro v
  have h₁ (i) : fderiv ℝ (t i) z v =
      fderiv ℝ Q z v (e i) (e i) + Q z (e i) (fderiv ℝ (r i) z v) :=
    dual_entry Q z _ hd _ (hr i).2.1 (hr i).1 v
  have h₂ := transpose_trace (G z) (G z) e e he he (Q z)
    (fun i => fderiv ℝ (r i) z v + Γ z v (e i)) (fun j => -Γ z v (e j))
    (fun i j => (hr i).2.2 v (e j))
  simp only [map_add, map_neg (Q z), neg_apply, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at h₂
  rw [ht.fderiv_eq, fderiv_fun_sum hd₁, sum_apply]
  simp only [h₁, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith only [h₂]

end DifferentialGeometry.PDE.RicciFlow
end
