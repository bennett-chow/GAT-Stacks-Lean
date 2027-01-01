/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.PuncturedDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Chart
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Nonvanishing equivariant fields on punctured four-dimensional uniformizers

A singular centered chart has a nonidentity orthogonal transformation with
no nonzero fixed vector. A lifted field with bounded derivative at finite
distance from the puncture has vanishing angular oscillation along rays.
Equivariance then forces the field to tend to zero along each ray.
This argument does not require a value or a derivative of the field at the tip.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace BryantOrbifold.Chart
variable {X : Type*} [TopologicalSpace X] (c : Chart X)

/-- In a nontrivial isolated quotient, every equivariant field with bounded
coordinate derivative on a punctured ball tends to zero along each radial ray. -/
theorem tendsto_field_zero_on_ray (hsing : ¬Subsingleton c.group) (W : V → V) {R C : ℝ}
    (hR : 0 < R) (hder : ∀ z : V, z ≠ 0 → ‖z‖ < R →
      DifferentiableAt ℝ W z ∧ ‖fderiv ℝ W z‖ ≤ C)
    (heq : ∀ γ : c.group, ∀ z : V, z ≠ 0 → ‖z‖ < R → W (γ.val z) = γ.val (W z))
    {x : V} (hx : x ≠ 0) : Tendsto (fun r : ℝ => W (r • x)) (𝓝[>] 0) (𝓝 0) := by
  classical
  let : Nontrivial c.group := not_subsingleton_iff_nontrivial.mp hsing
  obtain ⟨γ, hγ⟩ := exists_ne (1 : c.group)
  let L : V →ₗ[ℝ] V := γ.val.toLinearEquiv.toLinearMap - LinearMap.id
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro v hv
    change γ.val v - v = 0 at hv
    by_contra hn
    apply hγ
    exact Subtype.ext (c.free_off_center γ.val γ.property v hn (sub_eq_zero.mp hv))
  let T := (LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv
  have hdim : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]
    simp [V, BryantBlueprint.Euc]
  have hγx : γ.val x ≠ 0 := by simpa using hx
  have hlim := RicciFlow.Analysis.tendsto_sub_rays_of_bounded_fderiv hdim W hR hder hx hγx
  have hray : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => r • x) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (h.continuousAt (x := (0 : ℝ)))
  have hL : Tendsto (fun r : ℝ => T (W (r • x))) (𝓝[>] 0) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin, hray (Metric.ball_mem_nhds (0 : V) hR)] with r hr hsmall
    have hz : r • x ≠ 0 := smul_ne_zero (ne_of_gt (show 0 < r from hr)) hx
    have he := heq γ (r • x) hz (by simpa using hsmall)
    change W (r • γ.val x) - W (r • x) = γ.val (W (r • x)) - W (r • x)
    rw [← γ.val.map_smul, he]
  simpa [Function.comp_def] using (T.symm.continuous.tendsto 0).comp hL

/-- A lifted field of uniformly positive size on a punctured neighborhood
and with bounded coordinate derivative detects regularity of the center. -/
theorem subsingleton_of_punctured_field (W : V → V) {R C δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hder : ∀ z : V, z ≠ 0 → ‖z‖ < R →
      DifferentiableAt ℝ W z ∧ ‖fderiv ℝ W z‖ ≤ C)
    (heq : ∀ γ : c.group, ∀ z : V, z ≠ 0 → ‖z‖ < R → W (γ.val z) = γ.val (W z))
    (hlower : ∀ z : V, z ≠ 0 → ‖z‖ < R → δ ≤ ‖W z‖) : Subsingleton c.group := by
  by_contra hsing
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hfield := c.tendsto_field_zero_on_ray hsing W hR hder heq hx
  have hray : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => r • x) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (h.continuousAt (x := (0 : ℝ)))
  have hsmall := hfield (Metric.ball_mem_nhds (0 : V) hδ)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hxr : ∀ᶠ r : ℝ in 𝓝[>] 0, r • x ∈ Metric.ball (0 : V) R :=
    hray (Metric.ball_mem_nhds (0 : V) hR)
  have hWr : ∀ᶠ r : ℝ in 𝓝[>] 0, W (r • x) ∈ Metric.ball (0 : V) δ := hsmall
  obtain ⟨r, hr, hxr, hWr⟩ := (hpos.and (hxr.and hWr)).exists
  exact (not_lt_of_ge (hlower (r • x) (smul_ne_zero (ne_of_gt hr) hx)
    (by simpa using hxr))) (by simpa using hWr)

end BryantOrbifold.Chart
