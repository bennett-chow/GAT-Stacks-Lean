/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeasuredLine
import RicciFlow.Analysis.Elliptic.RegularVolumeData

/-! # The old-form inequality along the flat dual

Only the distinguished direction enters the normal-coordinate identity.
Other entries in the comparison interface are auxiliary real numbers.
-/

open Filter InnerProductSpace Laplacian Real
open scoped InnerProductSpace Topology ContDiff

namespace MeasureTheory

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {I Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]

/-- The old form is specified by one scalar per point. The test disks
measure the difference after subtraction of the flat term. -/
def HasMeasuredFlatNode (D₀ : I → LeviMean Y) (ι : X → Y) (f : Y → ℝ)
    (h coef c : ℝ) (w : X → H) (a b : X → ℝ) (μ ν : Measure X) :
    Prop :=
  (∀ y, w y ≠ 0) ∧ Continuous (fun y => ‖w y‖ ^ 2) ∧
    ∃ (old : X → ℝ) (T : X → H → ℝ) (ψ : X → ℝ) (n : ℕ) (K D : ℝ),
      0 ≤ K ∧ 0 ≤ D ∧ (∀ y e, ‖⟪w y, e⟫_ℂ‖ ^ 2 ≤ K * T y e) ∧
      (∀ y, MeasuresLevi D₀ (ι y) f (old y - coef * ‖⟪w y, w y⟫_ℂ‖ ^ 2)) ∧
      (∀ y e, c * T y e ≤ ‖e‖ ^ 2) ∧ (∀ y, ψ y ≤ 0) ∧
      Continuous ψ ∧ Tendsto ψ (cocompact X) atBot ∧
      ∀ y, ∃ (k : Fin n) (γ : Fin n → ℂ → X) (V : Fin n → ℂ → H)
        (u v : Fin n → Fin n → ℂ) (G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
        (F A : (Fin n → ℂ) → ℝ),
        Matrix.IsNormalPotential G F u v ∧ ContDiff ℝ ∞ A ∧
        old y = ‖w y‖ ^ 2 * planeLaplacian (u k) (v k) A 0 ∧
        HasLocalNodeVolume y h a b μ ν F A (fun x => log (G x).det.re) ∧
        (∀ i, γ i 0 = y ∧ V i 0 = w y ∧ AnalyticAt ℂ (fun z => ⟪w (γ i z), V i z⟫_ℂ) 0 ∧
          ContDiffAt ℝ 2 (fun z => ‖V i z‖ ^ 2) 0 ∧ ContDiffAt ℝ 2 (ψ ∘ γ i) 0) ∧
        (∀ i, ∃ e, ‖e‖ ^ 2 = 1 ∧ -(4 * D) * T y e ≤ Δ (ψ ∘ γ i) 0) ∧
        (∀ i, (fun t : ℝ => ‖V i (t • (1 : ℂ))‖ ^ 2) =ᶠ[𝓝 0]
          fun t => ‖w y‖ ^ 2 * (G (t • u i) k k).re) ∧
        (∀ i, (fun t : ℝ => ‖V i (t • Complex.I)‖ ^ 2) =ᶠ[𝓝 0]
          fun t => ‖w y‖ ^ 2 * (G (t • v i) k k).re)

/-- Supply the comparison interface without asking for the old-form
inequality in advance. Extend the scalar entry by an auxiliary majorant.
Its value at the distinguished vector is exactly the prescribed entry. -/
theorem HasMeasuredFlatNode.regular [BorelSpace Y] {D₀ : I → LeviMean Y}
    {ι : X → Y} {f : Y → ℝ} {h coef c : ℝ} {w : X → H} {a b : X → ℝ} {μ ν : Measure X}
    (data : HasMeasuredFlatNode D₀ ι f h coef c w a b μ ν)
    (cf : Continuous f) (strict : ∀ y ∈ Set.range ι, HasStrictMeans D₀ y f) :
    HasRegularFlatNode h coef 0 c w a b μ ν := by
  obtain ⟨nz, cw, old, T, ψ, n, K, D, hk, hd, dual, lines, metric, neg, cp, pole, axes⟩ := data
  refine ⟨nz, cw, fun y e => max (old y) (coef * ‖⟪w y, e⟫_ℂ‖ ^ 2),
    T, ψ, n, K, D, hk, hd, dual, fun y e => ?_, metric, neg, cp, pole, fun y => ?_⟩
  · rw [zero_mul, sub_zero]
    exact le_max_right _ _
  · have hle := sub_nonneg.mp ((lines y).nonneg cf (strict _ ⟨y, rfl⟩))
    simp only [max_eq_left hle]
    exact axes y

end MeasureTheory
