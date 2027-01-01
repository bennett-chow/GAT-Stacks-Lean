/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.GermRegistration
import RicciFlow.Analysis.Elliptic.AdjustedAxis
import RicciFlow.Analysis.Elliptic.MeasuredNode

/-! # The flat dual and the normal-coordinate primitive on a single axis -/

open Filter InnerProductSpace Laplacian Real
open scoped InnerProductSpace Topology ContDiff

namespace MeasureTheory

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {I Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- In each regular normal chart the flat coordinate has a
holomorphic lift along the distinguished axis. Its first velocity and
the local primitive are identified. No second derivative of the lift
or measured directional sign is required in the data. -/
def HasAxisNode (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (D₀ : I → LeviMean Y) (ι : X → Y) (f : Y → ℝ)
    (h coef c : ℝ) (w : X → H) (a b : X → ℝ) (μ ν : Measure X) :
    Prop :=
  (∀ y, w y ≠ 0) ∧ Continuous (fun y => ‖w y‖ ^ 2) ∧
    ∃ (old : X → ℝ) (T : X → H → ℝ) (ψ : X → ℝ) (n : ℕ) (K D : ℝ),
      0 ≤ K ∧ 0 ≤ D ∧ (∀ y e, ‖⟪w y, e⟫_ℂ‖ ^ 2 ≤ K * T y e) ∧
      (∀ y e, c * T y e ≤ ‖e‖ ^ 2) ∧ (∀ y, ψ y ≤ 0) ∧
      Continuous ψ ∧ Tendsto ψ (cocompact X) atBot ∧
      ∀ y, ∃ (k : Fin n) (γ : Fin n → ℂ → X) (V : Fin n → ℂ → H)
        (u v : Fin n → Fin n → ℂ) (G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
        (F A : (Fin n → ℂ) → ℝ),
        Matrix.IsNormalPotential G F u v ∧ ContDiff ℝ ∞ A ∧
        old y = ‖w y‖ ^ 2 * planeLaplacian (u k) (v k) A 0 ∧
        (∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧
          (∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ φ z Complex.I = Complex.I * fderiv ℝ φ z 1) ∧
          ‖fderiv ℝ φ 0 1‖ = ‖⟪w y, w y⟫_ℂ‖ ∧
          HasRegisteredGerm B D₀ (ι y) f (adjustedAxis A (u k) (v k) ‖w y‖ coef φ)) ∧
        HasLocalNodeVolume y h a b μ ν F A (fun x => log (G x).det.re) ∧
        (∀ i, γ i 0 = y ∧ V i 0 = w y ∧ AnalyticAt ℂ (fun z => ⟪w (γ i z), V i z⟫_ℂ) 0 ∧
          ContDiffAt ℝ 2 (fun z => ‖V i z‖ ^ 2) 0 ∧ ContDiffAt ℝ 2 (ψ ∘ γ i) 0) ∧
        (∀ i, ∃ e, ‖e‖ ^ 2 = 1 ∧ -(4 * D) * T y e ≤ Δ (ψ ∘ γ i) 0) ∧
        (∀ i, (fun t : ℝ => ‖V i (t • (1 : ℂ))‖ ^ 2) =ᶠ[𝓝 0]
          fun t => ‖w y‖ ^ 2 * (G (t • u i) k k).re) ∧
        (∀ i, (fun t : ℝ => ‖V i (t • Complex.I)‖ ^ 2) =ᶠ[𝓝 0]
          fun t => ‖w y‖ ^ 2 * (G (t • v i) k k).re)

/-- The primitive in the normal volume identity is the one restricted
to the line. The chain rule supplies the measured scalar. -/
theorem HasAxisNode.measured [T2Space Y] [BorelSpace Y]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {D₀ : I → LeviMean Y} {ι : X → Y} {f : Y → ℝ} {h coef c : ℝ}
    {w : X → H} {a b : X → ℝ} {μ ν : Measure X}
    (data : HasAxisNode B D₀ ι f h coef c w a b μ ν)
    (cf : Continuous f) : HasMeasuredFlatNode D₀ ι f h coef c w a b μ ν := by
  obtain ⟨nz, cw, old, T, ψ, n, K, D, hk, hd, dual, metric, neg, cp, pole, axes⟩ := data
  refine ⟨nz, cw, old, T, ψ, n, K, D, hk, hd, dual, ?_, metric, neg, cp, pole, ?_⟩
  · intro y
    obtain ⟨k, γ, V, u, v, G, F, A, _, ha, value, ⟨φ, hp, cr, speed, line⟩, _⟩ := axes y
    have read := line.measure cf (adjustedAxis_contDiff ha _ _ _ _ hp)
    rw [diskLevi_adjustedAxis ha _ _ _ _ hp cr, speed, ← value] at read
    exact read
  intro y
  obtain ⟨k, γ, V, u, v, G, F, A, normal, ha, value, _, rest⟩ := axes y
  exact ⟨k, γ, V, u, v, G, F, A, normal, ha, value, rest⟩

end MeasureTheory
