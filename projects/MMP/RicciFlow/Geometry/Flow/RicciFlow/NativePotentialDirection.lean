/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativePotentialTrace

/-! # One derivative of the potential equation -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Differentiate the line identity and take the negative trace
in a frame normalized only at z. The log density can use any fixed
basis whose log volume differs locally by an additive constant. -/
def nativePotentialDirectionContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E)
    (G Θ : E → E →L[ℝ] E →L[ℝ] ℝ) (u : E → ℝ), nativePositiveChart U G →
    (∀ p ∈ U, ContDiffAt ℝ ∞ u p) →
    (∀ p ∈ U, ∀ w, G p w w = Θ p w w +
      (fderiv ℝ (fderiv ℝ u) p w w +
        fderiv ℝ (fderiv ℝ u) p (Complex.I • w) (Complex.I • w)) / 2) →
    ∀ z ∈ U, DifferentiableAt ℝ Θ z →
    ∀ {m : ℕ} (d : Module.Basis (Fin m) ℝ E) (L : E → ℝ),
      let W := fun p => Matrix.of fun i j => G p (d i) (d j)
      W z = 1 →
      (∃ b : ℝ, L =ᶠ[𝓝 z] fun p => b + Real.log (Real.sqrt (W p).det)) →
      ∀ (a : ℝ) (v : E),
        nativeMetricTrace d z (fun p => fderiv ℝ (fun y => u y - a) p v) =
          -(2 * fderiv ℝ L z v) - nativeFrozenTraceMap d (fderiv ℝ Θ z v)

open private logVol logVol_regular logVol_derivative entry_one
  from RicciFlow.Geometry.Flow.RicciFlow.NativeLogHessian
open private trace_rotation from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerTrace
open private direction_hessian from RicciFlow.Geometry.Flow.RicciFlow.NativeAffineCommutation
open private metric_derivative from RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Bil" => (E →L[ℝ] E →L[ℝ] ℝ)

private theorem direction_line (G Θ : E → Bil) (u : E → ℝ) (z : E)
    (hg : DifferentiableAt ℝ G z) (ht : DifferentiableAt ℝ Θ z)
    (hu : ContDiffAt ℝ ∞ u z) (w v : E)
    (h : ∀ᶠ p in 𝓝 z, G p w w = Θ p w w +
      (fderiv ℝ (fderiv ℝ u) p w w +
        fderiv ℝ (fderiv ℝ u) p (Complex.I • w) (Complex.I • w)) / 2) :
    let H := fderiv ℝ (fderiv ℝ (fun p => fderiv ℝ u p v)) z
    fderiv ℝ G z v w w = fderiv ℝ Θ z v w w +
      (H w w + H (Complex.I • w) (Complex.I • w)) / 2 := by
  intro H
  let T := fderiv ℝ (fderiv ℝ u)
  let j := Complex.I • w
  have hd : DifferentiableAt ℝ T z :=
    ((hu.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)).differentiableAt_one
  have dv : nativeAffineJet (fun _ : E => v) 0 :=
    ⟨fun x => hasFDerivAt_const v x, fun _ => by simp⟩
  have hD (a : E) : fderiv ℝ T z v a a = H a a := by
    simpa only [H, T, zero_apply, map_zero, add_zero] using
      (direction_hessian u z hu (fun _ => v) 0 dv a).symm
  have h₀ (A : E → Bil) (d : DifferentiableAt ℝ A z) (a : E) :
      DifferentiableAt ℝ (fun p => A p a a) z :=
    (d.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have he : (fun p => G p w w) =ᶠ[𝓝 z]
      fun p => Θ p w w + (T p w w + T p j j) * (2 : ℝ)⁻¹ := by
    filter_upwards [h] with p hp
    rw [hp, div_eq_mul_inv]
  have ha := ((h₀ Θ ht w).hasFDerivAt.fun_add
    (((h₀ T hd w).hasFDerivAt.fun_add (h₀ T hd j).hasFDerivAt).mul_const (2 : ℝ)⁻¹)).fderiv
  have he' := congrArg (fun L => L v) ((he.fderiv_eq (𝕜 := ℝ)).trans ha)
  simp only [add_apply, smul_apply, smul_eq_mul, metric_derivative G z hg,
    metric_derivative Θ z ht, metric_derivative T z hd, hD] at he'
  change _ = _ + (H w w + H j j) / 2
  linarith only [he']

private theorem frozen_log {m : ℕ} (d : Module.Basis (Fin m) ℝ E)
    (G : E → Bil) (z : E) (hg : DifferentiableAt ℝ G z)
    (L : E → ℝ) (v : E) :
    let W := fun p => Matrix.of fun i j => G p (d i) (d j)
    W z = 1 → (∃ b : ℝ, L =ᶠ[𝓝 z] fun p => b + Real.log (Real.sqrt (W p).det)) →
    2 * fderiv ℝ L z v = ∑ i, fderiv ℝ G z v (d i) (d i) := by
  intro W he h
  obtain ⟨b, hb⟩ := h
  have hw : DifferentiableAt ℝ W z := by
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
    exact (hg.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have hp : 0 < (W z).det := by simp [he]
  have h₀ : fderiv ℝ L z = fderiv ℝ (logVol ∘ W) z := by
    rw [hb.fderiv_eq, fderiv_const_add]
    rfl
  have ht (i : Fin m) : fderiv ℝ W z v i i = fderiv ℝ G z v (d i) (d i) :=
    (entry_one W i i z hw v).symm.trans (metric_derivative G z hg v (d i) (d i))
  rw [h₀, fderiv_comp z ((logVol_regular _ hp).differentiableAt (by simp)) hw,
    ContinuousLinearMap.comp_apply]
  erw [logVol_derivative (W z) (fderiv ℝ W z v) hp]
  rw [he, inv_one, one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, ht]
  ring

/-- The trace is taken after differentiating in the chosen
constant direction. The volume basis is held fixed throughout. -/
theorem native_potential_direction : nativePotentialDirectionContract := by
  intro E _ _ U G Θ u hg hu h z hz ht m d L W he hb a v
  have hd := (hg.2 z hz).1.differentiableAt (by simp)
  have hl := frozen_log d G z hd L v he hb
  let H := fderiv ℝ (fderiv ℝ (fun p => fderiv ℝ u p v)) z
  have hi (i : Fin m) : fderiv ℝ G z v (d i) (d i) = fderiv ℝ Θ z v (d i) (d i) +
      (H (d i) (d i) + H (Complex.I • d i) (Complex.I • d i)) / 2 :=
    direction_line G Θ u z hd ht (hu z hz) (d i) v
      (eventually_of_mem (hg.1.1.mem_nhds hz) fun p hp => h p hp _)
  have hi' := Finset.sum_congr (show (Finset.univ : Finset (Fin m)) = _ from rfl)
    (fun i _ => hi i)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    trace_rotation (G z) d he (hg.1.2.2.1 z hz) (hg.1.2.2.2.1 z hz) H] at hi'
  have ht' : nativeFrozenTraceMap d (fderiv ℝ Θ z v) =
      -∑ i, fderiv ℝ Θ z v (d i) (d i) := by simp [nativeFrozenTraceMap]
  have hu' : fderiv ℝ (fun y => u y - a) = fderiv ℝ u := funext fun _ => fderiv_sub_const a
  rw [ht', hu']
  change -(∑ i, H (d i) (d i)) = _
  linarith only [hi', hl]

end DifferentialGeometry.PDE.RicciFlow
end
