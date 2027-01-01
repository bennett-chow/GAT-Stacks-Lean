/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ProductRicci
import RicciFlow.Analysis.Elliptic.VanishingPole
import RicciFlow.Analysis.Elliptic.AxisNode
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Constructing the normal axis from a product metric -/

open Filter Real Set Topology NormedSpace
open scoped InnerProductSpace

namespace MeasureTheory

open RegularMassChart

variable {X Y I H W : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The product reference form in the same frame as the solved metric.
The spatial part is evaluated only on the first component. -/
noncomputable def productReference (A : X → H ≃L[ℂ] W × ℂ) (T : X → W → ℝ)
    (M : ℝ) (y : X) (e : H) : ℝ :=
  T y (A y e).1 + M * ‖(A y e).2‖ ^ 2

variable [CompleteSpace H] [BorelSpace X] [CompactSpace Y]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {D : I → LeviMean Y} {η : X → Y} {f : Y → ℝ} {u : X → ℝ} {μ ν : Measure X}
  {h c M : ℝ} {A : X → H ≃L[ℂ] W × ℂ} {n : ℕ}
  {R : X → H → ℝ} {T : X → W → ℝ} {ρ : Y → ℝ} {K : ℝ}

/-- Choose the axis along the normalized vertical dual. The chart at
each point supplies both the local volume formula and the holomorphic
extension of the dual used in the maximum principle. -/
theorem HasAdaptedProductCharts.axis_node
    (charts : HasAdaptedProductCharts B D η f u μ ν h c A n R (productReference A T M) ρ K)
    (hi : IsInducing η) (hm : 0 < M) (pos : ∀ y x, 0 ≤ T y x)
    (frames : ∀ y, ∃ B : X → H ≃L[ℂ] W × ℂ,
      ContinuousAt (fun z => (B z).toContinuousLinearMap) y ∧
      ∀ᶠ z in 𝓝 y, ∃ U : H ≃ₗᵢ[ℂ] H, ∀ e, (A z e).2 = (B z (U e)).2)
    (hk : 0 ≤ K) (cr : Continuous ρ) (reg : ∀ y, 0 < ρ y ↔ y ∈ range η)
    (bound : ∀ y, ρ y ≤ 1)
    {b : ℝ} (lower : ∀ y e, b * productReference A T M y e ≤ ‖e‖ ^ 2) :
    HasAxisNode B D η f h c b (fun y => (A y).verticalDual) (f ∘ η) u μ ν := by
  let w := fun y => (A y).verticalDual
  have unit (y) : ‖normalize (w y)‖ = 1 := norm_normalize (A y).verticalDual_ne_zero
  choose k χ V G F P φ data using fun y => charts y (normalize (w y)) (unit y)
  let old := fun y => ‖w y‖ ^ 2 * planeLaplacian (realAxis (k y)) (imagAxis (k y)) (P y) 0
  let ψ := fun y => log (ρ (η y))
  have hp (y) : 0 < ρ (η y) := (reg _).mpr (mem_range_self y)
  refine ⟨fun y => (A y).verticalDual_ne_zero,
    ContinuousLinearEquiv.continuous_verticalDual_norm_sq frames,
    old, productReference A T M, ψ, n, M⁻¹, K, (inv_pos.mpr hm).le, hk,
    fun y e => (A y).verticalDual_reference (pos y) hm e, lower,
    fun y => log_nonpos (hp y).le (bound _), (cr.comp hi.continuous).log (fun y => (hp y).ne'),
    tendsto_log_cocompact hi cr reg, ?_⟩
  intro y
  obtain ⟨node, align, _, equations⟩ := data y
  have center : ‖w y‖ • V y 0 (k y) = w y := by rw [align, norm_smul_normalize]
  have axes (i : Fin n) := node.chart.rescaled_length i (k y) ‖w y‖
  have pole (i : Fin n) := equations.line (hp _) i
  let γ := fun (i : Fin n) (z : ℂ) => χ y (z • realAxis i)
  let field := fun (i : Fin n) (z : ℂ) => ‖w y‖ • V y (z • realAxis i) (k y)
  refine ⟨k y, γ, field, realAxis, imagAxis, G y, F y, P y, node.chart.normal,
    node.smooth, rfl, ?_, node.node_volume, ?_, ?_, fun i => (axes i).2.1, fun i => (axes i).2.2⟩
  · obtain ⟨lift, smooth, cr', speed, line⟩ := node.axis hi.continuous (k y) ‖w y‖
    refine ⟨lift, smooth, cr', ?_, line⟩
    rw [speed, center, ContinuousLinearEquiv.inner_verticalDual]
  · intro i
    exact ⟨by simp [γ, node.chart.center], by simpa [field] using center,
      node.chart.analytic_pairing i (k y) ‖w y‖, (axes i).1, (pole i).1⟩
  exact fun i => ⟨V y 0 i, node.chart.unit i, (pole i).2⟩

end MeasureTheory
