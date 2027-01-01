/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndpointWeights

/-! # Levi forms of a lifted terminal morphism -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Compute the slope from two actual endpoint potentials.
The target only requires a holomorphic lift near the source,
and the resolved map needs to agree there as a germ. -/
def nativeDiscTerminalLiftContract : Prop :=
  ∀ {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (P : F → ℝ) (R : G → ℝ) (ψ : E → F) (π : F → G) (ρ : E → G) (z : E) (T : ℝ),
    0 < T → ContDiffAt ℂ 2 ψ z → ContDiffAt ℂ 2 π (ψ z) →
    π ∘ ψ =ᶠ[𝓝 z] ρ → ContDiffAt ℝ 2 P (ψ z) → ContDiffAt ℝ 2 R (π (ψ z)) →
    (∀ u, 0 ≤ nativeDiscLevi R (π (ψ z)) u) →
    let Q := fun y => (R (π y) - P y) / T
    ContDiffAt ℝ 2 Q (ψ z) ∧
    (∀ w, 0 ≤ nativeDiscLevi P (ψ z) w + T * nativeDiscLevi Q (ψ z) w) ∧
    ∀ v, nativeDiscLevi (P ∘ ψ) z v + T * nativeDiscLevi (Q ∘ ψ) z v =
      nativeDiscLevi (R ∘ ρ) z v

/-- Compute the full ambient sign before restricting to the
resolved map. The endpoint formula on the resolution only
needs equality with the original morphism on a neighborhood. -/
theorem native_disc_terminal_lift : nativeDiscTerminalLiftContract := by
  intro E F G _ _ _ _ _ _ P R ψ π ρ z T hT hψ hπ he hp hr hs Q
  obtain ⟨hc, hl⟩ := native_disc_pullback π R _ hπ hr
  have hQ : ContDiffAt ℝ 2 Q (ψ z) := (hc.sub hp).div_const T
  have ha (w) : nativeDiscLevi P (ψ z) w + T * nativeDiscLevi Q (ψ z) w =
      nativeDiscLevi (R ∘ π) (ψ z) w := by
    have h := (native_disc_affine_levi P Q _ T 0 hp hQ).2 w
    have hid : (fun y => P y + T * Q y + 0) = R ∘ π := by
      funext y
      dsimp only [Q, Function.comp_apply]
      rw [mul_div_cancel₀ _ hT.ne', add_zero, add_sub_cancel]
    rw [hid] at h
    exact h.symm
  refine ⟨hQ, ?_, ?_⟩
  · intro w
    rw [ha, hl]
    exact hs _
  intro v
  rw [(native_disc_pullback ψ P z hψ hp).2, (native_disc_pullback ψ Q z hψ hQ).2,
    ha, ← (native_disc_pullback ψ (R ∘ π) z hψ hc).2]
  have he' : (R ∘ π) ∘ ψ =ᶠ[𝓝 z] R ∘ ρ := he.fun_comp R
  unfold nativeDiscLevi
  rw [(he'.fderiv (𝕜 := ℝ)).fderiv_eq]

end DifferentialGeometry.PDE.RicciFlow
end
