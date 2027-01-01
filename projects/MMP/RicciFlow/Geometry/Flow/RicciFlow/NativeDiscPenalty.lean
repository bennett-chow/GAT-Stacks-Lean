/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMotion

/-! # The complex differential and the disc penalty -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Freeze the complex derivative of the logarithm at the center. -/
def nativeDiscRow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (l : E → ℝ) (x : E) : E →L[ℂ] ℂ :=
  (2 : ℝ)⁻¹ • StrongDual.extendRCLike (fderiv ℝ l x)

/-- The real Levi form of the full center cost with moving vector.
The gradient square in the exponential cancels exactly. -/
def nativeDiscPenaltyContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f l u : E → ℝ) (x v : E) (ε : ℝ),
    ContDiffAt ℝ 2 f x → ContDiffAt ℝ 2 l x → ContDiffAt ℝ 2 u x →
    let α := nativeDiscRow l x
    let P := fun y => f y + Real.exp (l y) * ‖(1 - α (y - x)) • v‖ ^ 2 + ε * u y
    ContDiffAt ℝ 2 P x ∧ ∀ w : E,
      4 * ‖α w‖ ^ 2 = (fderiv ℝ l x w) ^ 2 + (fderiv ℝ l x (Complex.I • w)) ^ 2 ∧
      nativeDiscLevi P x w = nativeDiscLevi f x w +
        Real.exp (l x) * ‖v‖ ^ 2 * nativeDiscLevi l x w + ε * nativeDiscLevi u x w

private def RayJet (f : ℝ → ℝ) (z a b : ℝ) : Prop :=
  f 0 = z ∧ ∃ d : ℝ → ℝ, d 0 = a ∧ (∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t) ∧ HasDerivAt d b 0

section Rules

variable {f g : ℝ → ℝ} {z a b y c d : ℝ}

private theorem RayJet.second (h : RayJet f z a b) (k : RayJet f y c d) : b = d := by
  obtain ⟨_, p, _, hp, hp'⟩ := h
  obtain ⟨_, q, _, hq, hq'⟩ := k
  have he : p =ᶠ[𝓝 0] q := (hp.and hq).mono fun _ h => h.1.unique h.2
  exact hp'.deriv.symm.trans (he.deriv_eq.trans hq'.deriv)

private theorem RayJet.plus (h : RayJet f z a b) (k : RayJet g y c d) :
    RayJet (fun t => f t + g t) (z + y) (a + c) (b + d) := by
  obtain ⟨rfl, p, rfl, hp, hp'⟩ := h
  obtain ⟨rfl, q, rfl, hq, hq'⟩ := k
  exact ⟨rfl, fun t => p t + q t, rfl, (hp.and hq).mono fun _ e => e.1.add e.2, hp'.add hq'⟩

private theorem RayJet.times (h : RayJet f z a b) (k : RayJet g y c d) :
    RayJet (fun t => f t * g t) (z * y) (a * y + z * c) (b * y + 2 * a * c + z * d) := by
  obtain ⟨rfl, p, rfl, hp, hp'⟩ := h
  obtain ⟨rfl, q, rfl, hq, hq'⟩ := k
  refine ⟨rfl, fun t => p t * g t + f t * q t, rfl,
    (hp.and hq).mono (fun _ e => e.1.mul e.2), ?_⟩
  exact ((hp'.mul hq.self_of_nhds).add (hp.self_of_nhds.mul hq')).congr_deriv (by ring)

private theorem RayJet.exponential (h : RayJet f z a b) :
    RayJet (fun t => Real.exp (f t)) (Real.exp z) (Real.exp z * a)
      (Real.exp z * (a ^ 2 + b)) := by
  obtain ⟨rfl, p, rfl, hp, hp'⟩ := h
  refine ⟨rfl, fun t => Real.exp (f t) * p t, rfl, hp.mono (fun _ e => e.exp), ?_⟩
  exact (hp.self_of_nhds.exp.mul hp').congr_deriv (by ring)

private theorem ray_const (a : ℝ) : RayJet (fun _ => a) a 0 0 :=
  ⟨rfl, fun _ => 0, rfl, Eventually.of_forall fun t => hasDerivAt_const t a,
    hasDerivAt_const _ _⟩

end Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem ray_jet (P : E → ℝ) (x w : E) (hp : ContDiffAt ℝ 2 P x) :
    RayJet (fun s => P (x + s • w)) (P x) (fderiv ℝ P x w)
      (fderiv ℝ (fderiv ℝ P) x w w) := by
  let y := fun s : ℝ => x + s • w
  have hy (s : ℝ) : HasDerivAt y w s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w).const_add x
  have h0 : y 0 = x := by simp [y]
  refine ⟨by simp, fun s => fderiv ℝ P (y s) w, by simp [y], ?_, ?_⟩
  · have he : Tendsto y (𝓝 0) (𝓝 x) := h0 ▸ (hy 0).continuousAt.tendsto
    filter_upwards [he.eventually (hp.eventually (by decide))] with s hs
    exact (hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hy s)
  · have hd := (hp.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hy 0) h0.symm
    exact (h.clm_apply (hasDerivAt_const (0 : ℝ) w)).congr_deriv (by rw [map_zero, add_zero])

private theorem row_components (l : E → ℝ) (x w : E) :
    2 * (nativeDiscRow l x w).re = fderiv ℝ l x w ∧
    4 * ‖nativeDiscRow l x w‖ ^ 2 =
      (fderiv ℝ l x w) ^ 2 + (fderiv ℝ l x (Complex.I • w)) ^ 2 := by
  let L := fderiv ℝ l x
  have e : nativeDiscRow l x w = (2 : ℝ)⁻¹ •
      ((L w : ℂ) - Complex.I * (L (Complex.I • w) : ℂ)) := rfl
  rw [e, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.real_smul, L]
  ring

private theorem row_ray (l : E → ℝ) (x w v : E) :
    let α := nativeDiscRow l x
    RayJet (fun t : ℝ => ‖(1 - α (x + t • w - x)) • v‖ ^ 2) (‖v‖ ^ 2)
      (-fderiv ℝ l x w * ‖v‖ ^ 2) (2 * ‖α w‖ ^ 2 * ‖v‖ ^ 2) := by
  intro α
  let a := fderiv ℝ l x w
  let b := ‖α w‖ ^ 2
  have e : (fun t : ℝ => ‖(1 - α (x + t • w - x)) • v‖ ^ 2) =
      fun t : ℝ => (1 + t * (-a) + t * t * b) * ‖v‖ ^ 2 := by
    funext t
    have he : α (t • w) = t • α w := (α.restrictScalars ℝ).map_smul t w
    have ha : 2 * (α w).re = a := (row_components l x w).1
    unfold b
    rw [add_sub_cancel_left, he, norm_smul, mul_pow, ← ha]
    congr 1
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul]
    ring
  rw [e]
  have ht : RayJet (fun t => t) 0 1 0 :=
    ⟨rfl, fun _ => 1, rfl, Eventually.of_forall hasDerivAt_id', hasDerivAt_const _ _⟩
  have h := (((ray_const 1).plus (ht.times (ray_const (-a)))).plus
    ((ht.times ht).times (ray_const b))).times (ray_const (‖v‖ ^ 2))
  simpa [a, b, two_mul, add_mul] using h

private theorem cost_smooth (f l u : E → ℝ) (x v : E) (ε : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hl : ContDiffAt ℝ 2 l x) (hu : ContDiffAt ℝ 2 u x) :
    let α := nativeDiscRow l x
    ContDiffAt ℝ 2 (fun y => f y + Real.exp (l y) * ‖(1 - α (y - x)) • v‖ ^ 2 + ε * u y) x := by
  intro α
  simp only [norm_smul, mul_pow]
  have h : ContDiffAt ℝ 2 (fun y => 1 - α (y - x)) x :=
    contDiffAt_const.sub (((α.restrictScalars ℝ).contDiff.contDiffAt).comp x
      (contDiffAt_id.sub contDiffAt_const))
  exact (hf.add (hl.exp.mul ((h.norm_sq ℝ).mul contDiffAt_const))).add (contDiffAt_const.mul hu)

/-- Expand the exact scalar quadratic on a real ray and then
add the rotated ray. No division by the length of v occurs. -/
theorem native_disc_penalty : nativeDiscPenaltyContract := by
  intro E _ _ f l u x v ε hf hl hu α P
  have hp : ContDiffAt ℝ 2 P x := cost_smooth f l u x v ε hf hl hu
  refine ⟨hp, fun w => ⟨(row_components l x w).2, ?_⟩⟩
  let D := fderiv ℝ l x
  let H := fun (a : E → ℝ) (w : E) => fderiv ℝ (fderiv ℝ a) x w w
  have h (w : E) : H P w = H f w + Real.exp (l x) * ‖v‖ ^ 2 *
      (H l w - (D w) ^ 2 + 2 * ‖α w‖ ^ 2) + ε * H u w := by
    have hj := ((ray_jet f x w hf).plus
      ((ray_jet l x w hl).exponential.times (row_ray l x w v))).plus
        ((ray_const ε).times (ray_jet u x w hu))
    refine ((ray_jet P x w hp).second hj).trans ?_
    unfold H D α
    ring
  have hi : ‖α (Complex.I • w)‖ = ‖α w‖ := by rw [map_smul, norm_smul, Complex.norm_I, one_mul]
  have he : 4 * ‖α w‖ ^ 2 = (D w) ^ 2 + (D (Complex.I • w)) ^ 2 := (row_components l x w).2
  change (H P w + H P (Complex.I • w)) / 2 = (H f w + H f (Complex.I • w)) / 2 +
    Real.exp (l x) * ‖v‖ ^ 2 * ((H l w + H l (Complex.I • w)) / 2) +
    ε * ((H u w + H u (Complex.I • w)) / 2)
  rw [h, h, hi]
  linear_combination Real.exp (l x) * ‖v‖ ^ 2 / 2 * he

end DifferentialGeometry.PDE.RicciFlow
end
