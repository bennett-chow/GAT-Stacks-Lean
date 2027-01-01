/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LocalVolumeEquation
import RicciFlow.Analysis.Elliptic.ScalarFlatNode

/-! # Identifying the local equation for the actual nearby solution

The geometric input describes the volume and the background primitives
on a chart. Their log reference density is the same. The directional
Ricci equation is then a consequence of the measure equation.
-/

open Filter InnerProductSpace Laplacian Real
open scoped InnerProductSpace Topology ContDiff

namespace MeasureTheory

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The log volume relative to the reference is r. In the chosen chart
the reference itself has log density ℓ. The last equality relates the
two background potentials, including the normalization of the volume. -/
def HasLocalNodeVolume {E : Type*} [TopologicalSpace E] [Zero E]
    (y : X) (h : ℝ) (a u : X → ℝ) (μ ν : Measure X) (F A logVol : E → ℝ) : Prop :=
  ∃ (O : Set X) (r : X → ℝ) (χ : E → X) (ℓ : E → ℝ),
    y ∈ O ∧ IsOpen O ∧ HasLogDensityOn ν μ O r ∧ ContinuousAt χ 0 ∧ χ 0 = y ∧
    (∀ᶠ z in 𝓝 0, logVol z = r (χ z) + ℓ z) ∧
    ∀ᶠ z in 𝓝 0, 4 * (F z - A z) = u (χ z) - a (χ z) + 2 * h * ℓ z

/-- Geometric information for a regular product node. In the coordinates
at each point k is the distinguished axis, parallel to the metric dual.
The old and reference forms are evaluated in new isometric coordinates.
No differential equation is part of these data. -/
def HasRegularFlatNode (h coef ε c : ℝ) (w : X → H) (a b : X → ℝ) (μ ν : Measure X) :
    Prop :=
  (∀ y, w y ≠ 0) ∧ Continuous (fun y => ‖w y‖ ^ 2) ∧
    ∃ (old T : X → H → ℝ) (ψ : X → ℝ) (n : ℕ) (K D : ℝ),
      0 ≤ K ∧ 0 ≤ D ∧ (∀ y e, ‖⟪w y, e⟫_ℂ‖ ^ 2 ≤ K * T y e) ∧
      (∀ y e, coef * ‖⟪w y, e⟫_ℂ‖ ^ 2 - ε * T y e ≤ old y e) ∧
      (∀ y e, c * T y e ≤ ‖e‖ ^ 2) ∧ (∀ y, ψ y ≤ 0) ∧
      Continuous ψ ∧ Tendsto ψ (cocompact X) atBot ∧
      ∀ y, ∃ (k : Fin n) (γ : Fin n → ℂ → X) (V : Fin n → ℂ → H)
        (u v : Fin n → Fin n → ℂ) (G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
        (F A : (Fin n → ℂ) → ℝ),
        Matrix.IsNormalPotential G F u v ∧ ContDiff ℝ ∞ A ∧
        old y (w y) = ‖w y‖ ^ 2 * planeLaplacian (u k) (v k) A 0 ∧
        HasLocalNodeVolume y h a b μ ν F A (fun x => log (G x).det.re) ∧
        (∀ i, γ i 0 = y ∧ V i 0 = w y ∧ AnalyticAt ℂ (fun z => ⟪w (γ i z), V i z⟫_ℂ) 0 ∧
          ContDiffAt ℝ 2 (fun z => ‖V i z‖ ^ 2) 0 ∧ ContDiffAt ℝ 2 (ψ ∘ γ i) 0) ∧
        (∀ i, ∃ e, ‖e‖ ^ 2 = 1 ∧ -(4 * D) * T y e ≤ Δ (ψ ∘ γ i) 0) ∧
        (∀ i, (fun t : ℝ => ‖V i (t • (1 : ℂ))‖ ^ 2) =ᶠ[𝓝 0]
          fun t => ‖w y‖ ^ 2 * (G (t • u i) k k).re) ∧
        (∀ i, (fun t : ℝ => ‖V i (t • Complex.I)‖ ^ 2) =ᶠ[𝓝 0]
          fun t => ‖w y‖ ^ 2 * (G (t • v i) k k).re)

/-- Use the geometric description of the volume of exactly this solution.
It supplies the scalar equations on all the normal charts. -/
theorem HasRegularFlatNode.scalar [OpensMeasurableSpace X]
    {h coef ε c : ℝ} {w : X → H} {a b : X → ℝ} {μ : Measure X} [μ.IsOpenPosMeasure]
    {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
    (data : HasRegularFlatNode h coef ε c w a b μ (m b))
    (hm : IsLocalFixedMass P m) (hh : 0 < h) (ha : Continuous a)
    (sol : SolvesExponentialStep P m μ h a b) : HasScalarFlatNode h coef ε c w := by
  obtain ⟨hw, hs, old, T, ψ, n, K, D, hk, hd, bound, prior, lower, neg, hp, pole, chart⟩ := data
  refine ⟨hw, hs, old, T, ψ, n, K, D, hk, hd, bound, prior, lower, neg, hp, pole, ?_⟩
  intro y
  obtain ⟨k, γ, V, u, v, G, F, A, normal, hg, hv, volume, lines⟩ := chart y
  obtain ⟨O, r, χ, ℓ, hy, ho, hr, hc, h0, hvol, bg⟩ := volume
  exact ⟨k, γ, V, u, v, G, F, A, normal, hg, hv,
    sol.local_potential_equation hm hh ha ho hr hc (h0.symm ▸ hy) hvol bg, lines⟩

end MeasureTheory
