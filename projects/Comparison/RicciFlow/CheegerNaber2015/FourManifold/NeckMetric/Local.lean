/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.Pullback
import RicciFlow.CheegerNaber2015.FourManifold.NeckMetric.Units

/-! C¹ metric control for a corrected local map in physical length units. -/
noncomputable section
open Set Manifold Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "EndV" => V →L[ℝ] V

/-- A universal coefficient bound for the corrected local chart, in its physical unit r.
Its normalized representation and raw metric need only be defined smoothly near the point. -/
theorem exists_physical_metric_jet_bound : ∃ C ≥ (1:ℝ),
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (r : ℝ) (hr : 0 < r) (f h : V → M) (F : V → V)
    (O : V ≃ₗᵢ[ℝ] V) (x : V) (U : Set V) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
    IsOpen U → ContMDiffOn (𝓡 4) (𝓡 4) ∞ h U → ContDiff ℝ ∞ F →
    let ξ := r⁻¹ • x
    let A := pullbackMetricCoefficients (scaleMetric (r⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hr)) g) h
    F ξ ∈ U → (fun z => h (F (r⁻¹ • z))) =ᶠ[𝓝 x] f →
    ‖A (F ξ) - cartesianFlatMetric‖ ≤ δ → ‖fderiv ℝ A (F ξ)‖ ≤ δ →
    ‖fderiv ℝ F ξ - O.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ δ →
    ‖fderiv ℝ (fderiv ℝ F) ξ‖ ≤ δ →
    let B := pullbackMetricCoefficients g f
    ‖B x - cartesianFlatMetric‖ ≤ C * δ ∧ r * ‖fderiv ℝ B x‖ ≤ C * δ := by
  obtain ⟨C,hC,H⟩ := exists_cartesian_metric_jet_bound
  refine ⟨C,hC,?_⟩
  intro M top ch sm g r hr f h F O x U δ hδ hδ' ho hh hF ξ A hx he h₁ h₂ h₃ h₄ B
  let G := scaleMetric (r⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hr)) g
  let A' := pullbackMetricCoefficients G (h ∘ F)
  let P := fun z => (A (F z)).bilinearComp (fderiv ℝ F z) (fderiv ℝ F z)
  have hc' := (contDiffOn_pullback_metric_coefficients G ho hh).contDiffAt (ho.mem_nhds hx)
  have hc : DifferentiableAt ℝ A (F ξ) := hc'.differentiableAt (by simp)
  obtain ⟨hv,hd⟩ := H A F O ξ δ hδ hδ' hc hF.contDiffAt h₁ h₂ h₃ h₄
  have hU : IsOpen (F ⁻¹' U) := ho.preimage hF.continuous
  have hp : A' =ᶠ[𝓝 ξ] P := by
    filter_upwards [hU.mem_nhds hx] with z hz
    ext u v
    exact (pullbackMetricCoefficients_fderiv_of_eventuallyEq G (hF.differentiable (by simp) z)
      ((hh.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp))
      (Filter.EventuallyEq.rfl : h ∘ F =ᶠ[𝓝 z] h ∘ F) u v).symm
  have hh' : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (h ∘ F) (F ⁻¹' U) :=
    hh.comp (hF.contMDiff.contMDiffOn) (mapsTo_preimage ..)
  obtain ⟨h₀,hD⟩ := metric_jet_of_normalized_parameters g hr hU hh' hx he
  change B x = A' ξ at h₀
  change r * ‖fderiv ℝ B x‖ ≤ ‖fderiv ℝ A' ξ‖ at hD
  rw [h₀,hp.eq_of_nhds]
  rw [hp.fderiv_eq] at hD
  exact ⟨hv,hD.trans hd⟩

end DifferentialGeometry.FourManifold
