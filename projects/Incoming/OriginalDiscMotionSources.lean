/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMotion
import OriginalDiscMetricSources

/-! # Spatial maximum on moving affine discs -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- P includes the center value and the spatial penalties.
The complex row is frozen at x. No smallness of α(v) is assumed. -/
def nativeDiscContactContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) (u P : E → ℝ) (x v : E) (α : E →L[ℂ] ℂ),
    IsOpen U → ContDiffOn ℝ 2 u U → ContDiffAt ℝ 2 P x →
    (∀ z ∈ closedBall (0 : ℂ) 1, x + z • v ∈ U) →
    let W := fun y => (1 - α (y - x)) • v
    IsLocalMax (fun y => nativeDiscMean (fun z : ℂ => u (y + z • W y)) - P y) x →
    ∀ w : E, nativeDiscMean (fun z : ℂ =>
      nativeDiscLevi u (x + z • v) (w - (z * α w) • v)) ≤ nativeDiscLevi P x w

variable {E : Type*} [NormedAddCommGroup E]

section Rays
variable [NormedSpace ℝ E]

private theorem mean_ray (U : Set E) (u : E → ℝ) (p v : ℂ → E) (ho : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hp : Continuous p) (hv : Continuous v)
    (hm : MapsTo p (closedBall 0 1) U) :
    let F := fun s : ℝ => nativeDiscMean (fun z => u (p z + s • v z))
    let H := fun z => fderiv ℝ (fderiv ℝ u) (p z) (v z) (v z)
    ContinuousOn H (closedBall 0 1) ∧ ∃ D : ℝ → ℝ,
      (∀ᶠ s in 𝓝 0, HasDerivAt F (D s) s) ∧ HasDerivAt D (nativeDiscMean H) 0 := by
  intro F H
  let P := fun (s : ℝ) z => p z + s • v z
  let D := fun s z => fderiv ℝ u (P s z) (v z)
  let Q := fun s z => fderiv ℝ (fderiv ℝ u) (P s z) (v z) (v z)
  obtain ⟨I, hi, h0, hc, hd, he, h⟩ := native_disc_motion U u p v ho hu hp hv hm
  have hq : Q 0 = H := by funext z; simp [P, H, Q]
  have hc' : ContinuousOn (Q 0) (closedBall 0 1) :=
    he.comp (f := fun z : ℂ => ((0 : ℝ), z)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨h0, hz⟩)
  refine ⟨hq ▸ hc', fun s => nativeDiscMean (D s), ?_, ?_⟩
  · filter_upwards [hi.mem_nhds h0] with s hs
    exact native_disc_derivative I (fun t z => u (P t z)) D hi hc hd
      (fun t ht z hz => (h t ht z hz).1) s hs
  · rw [← hq]
    exact native_disc_derivative I D Q hi hd he (fun t ht z hz => (h t ht z hz).2) 0 h0

private theorem center_ray (P : E → ℝ) (x w : E) (hp : ContDiffAt ℝ 2 P x) :
    ∃ D : ℝ → ℝ, (∀ᶠ s in 𝓝 0, HasDerivAt (fun t : ℝ => P (x + t • w)) (D s) s) ∧
      HasDerivAt D (fderiv ℝ (fderiv ℝ P) x w w) 0 := by
  let y := fun s : ℝ => x + s • w
  have hy (s : ℝ) : HasDerivAt y w s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w).const_add x
  have h0 : y 0 = x := by simp [y]
  refine ⟨fun s => fderiv ℝ P (y s) w, ?_, ?_⟩
  · have he : Tendsto y (𝓝 0) (𝓝 x) := h0 ▸ (hy 0).continuousAt.tendsto
    filter_upwards [he.eventually (hp.eventually (by decide))] with s hs
    exact (hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hy s)
  · have hd := (hp.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hy 0) h0.symm
    exact (h.clm_apply (hasDerivAt_const (0 : ℝ) w)).congr_deriv (by rw [map_zero, add_zero])

private theorem ray_max (f g d e : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ᶠ s in 𝓝 0, HasDerivAt f (d s) s) (hg : ∀ᶠ s in 𝓝 0, HasDerivAt g (e s) s)
    (hd : HasDerivAt d a 0) (he : HasDerivAt e b 0)
    (hm : IsLocalMax (fun s => f s - g s) 0) : a ≤ b := by
  have ht : ∀ᶠ s in 𝓝 0, HasDerivAt (fun t => f t - g t) (d s - e s) s :=
    (hf.and hg).mono fun _ h => h.1.sub h.2
  have h := hm.deriv_deriv_nonpos ht.self_of_nhds.continuousAt
  have hl : deriv (fun s => f s - g s) =ᶠ[𝓝 0] (fun s => d s - e s) :=
    ht.mono fun _ h => h.deriv
  rw [hl.deriv_eq] at h
  change deriv (d - e) 0 ≤ 0 at h
  rwa [(hd.sub he).deriv, sub_nonpos] at h

end Rays

variable [NormedSpace ℂ E]

private theorem moving_ray (U : Set E) (u P : E → ℝ) (x v : E) (α : E →L[ℂ] ℂ)
    (ho : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hc : ContDiffAt ℝ 2 P x)
    (hh : ∀ z ∈ closedBall (0 : ℂ) 1, x + z • v ∈ U)
    (hm : IsLocalMax (fun y =>
      nativeDiscMean (fun z : ℂ => u (y + z • ((1 - α (y - x)) • v))) - P y) x) (w : E) :
    let p := fun z : ℂ => x + z • v
    let J := fun z : ℂ => w - (z * α w) • v
    let H := fun z => fderiv ℝ (fderiv ℝ u) (p z) (J z) (J z)
    ContinuousOn H (closedBall 0 1) ∧ nativeDiscMean H ≤ fderiv ℝ (fderiv ℝ P) x w w := by
  intro p J H
  obtain ⟨hH, d, hf, hd⟩ := mean_ray U u p J ho hu (by unfold p; fun_prop)
    (by unfold J; fun_prop) (fun z hz => hh z hz)
  obtain ⟨e, hg, he⟩ := center_ray P x w hc
  refine ⟨hH, ray_max _ _ d e _ _ hf hg hd he ?_⟩
  have eq (s : ℝ) (z : ℂ) :
      x + s • w + z • ((1 - α (x + s • w - x)) • v) = p z + s • J z := by
    unfold p J
    have ha : α (s • w) = s • α w := (α.restrictScalars ℝ).map_smul s w
    rw [add_sub_cancel_left, ha, sub_smul, one_smul, smul_sub,
      smul_assoc s (α w) v, smul_comm z s, ← mul_smul, smul_sub]
    abel
  have ht : Tendsto (fun s : ℝ => x + s • w) (𝓝 0) (𝓝 x) := by
    simpa using! ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun s : ℝ => x + s • w).tendsto 0)
  change ∀ᶠ s : ℝ in 𝓝 0, nativeDiscMean (fun z => u (p z + s • J z)) - P (x + s • w) ≤
    nativeDiscMean (fun z => u (p z + (0 : ℝ) • J z)) - P (x + (0 : ℝ) • w)
  simp_rw [← eq]
  rw [zero_smul, add_zero]
  exact ht hm

/-- Test the maximum on the two real rays of the same complex line.
The moving vector contributes to the velocity in both slots. -/
theorem native_disc_contact : nativeDiscContactContract := by
  intro E _ _ U u P x v α ho hu hc hh W h w
  let J := fun (w : E) (z : ℂ) => w - (z * α w) • v
  let H := fun w z => fderiv ℝ (fderiv ℝ u) (x + z • v) (J w z) (J w z)
  have hj (z : ℂ) : Complex.I • J w z = J (Complex.I • w) z := by
    simp only [J, smul_sub, map_smul, smul_eq_mul, ← mul_smul, mul_left_comm Complex.I z]
  obtain ⟨hf, h₁⟩ := moving_ray U u P x v α ho hu hc hh h w
  obtain ⟨hg, h₂⟩ := moving_ray U u P x v α ho hu hc hh h (Complex.I • w)
  have eq : (fun z : ℂ => nativeDiscLevi u (x + z • v) (J w z)) =
      fun z => (2 : ℝ)⁻¹ * (H w z + H (Complex.I • w) z) := by
    funext z
    simp only [nativeDiscLevi, hj, H, div_eq_inv_mul]
  change nativeDiscMean (fun z => nativeDiscLevi u (x + z • v) (J w z)) ≤ _
  rw [eq, native_disc_rules.2.1, native_disc_rules.2.2.1 _ _ hf hg]
  unfold nativeDiscLevi
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_contact))

end DifferentialGeometry.PDE.RicciFlow
end
