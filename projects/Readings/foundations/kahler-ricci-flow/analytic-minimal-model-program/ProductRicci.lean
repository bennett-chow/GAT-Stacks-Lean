/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.NormalProductStep
import RicciFlow.Analysis.Elliptic.NormalProductLines

/-! # The Ricci bound in every unit direction

For the implicit step it suffices to compare the old form to the
reserved flat part after restricting to a single normal line. To test
the Ricci tensor from below the line must be available for every unit
vector, including vectors with both spatial and vertical components.
-/

open Filter Real Set
open scoped Topology

namespace MeasureTheory

open RegularMassChart

variable {X Y I H W : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {n : ℕ}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {D : I → LeviMean Y} {η : X → Y} {f : Y → ℝ} {u : X → ℝ} {μ ν : Measure X}
  {h c : ℝ} {A : X → H ≃L[ℂ] W × ℂ} {y : X}
  {χ : (Fin n → ℂ) → X} {V : (Fin n → ℂ) → Fin n → H}
  {G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {F P : (Fin n → ℂ) → ℝ}
  {φ : (Fin n → ℂ) → ℂ} {Q : Set (X → ℝ)} {m : (X → ℝ) → Measure X}

/-- The unit Ricci entry is minus one quarter of the real plane
Laplacian of log det G. The step length is measured in real Ricci time. -/
theorem IsNormalProductStep.ricci [BorelSpace X] [μ.IsOpenPosMeasure]
    (data : IsNormalProductStep B D η f u μ (m u) h c A y χ V G F P φ)
    (sol : SolvesExponentialStep Q m μ h (f ∘ η) u) (mass : IsLocalFixedMass Q m)
    (hh : 0 < h) (ca : Continuous (f ∘ η)) (k : Fin n) :
    -axisSum (realAxis k) (imagAxis k) (fun z => log (G z).det.re) / 4 =
      (planeLaplacian (realAxis k) (imagAxis k) P 0 - 1) / (2 * h) := by
  obtain ⟨O, r, ξ, ℓ, hy, ho, hr, hc, h0, vol, bg⟩ := data.node_volume
  have eq := sol.local_potential_equation mass hh ca ho hr hc (h0.symm ▸ hy) vol bg
  rw [data.chart.normal.volume_equation k h data.smooth eq]
  ring

/-- Every unit vector is a coordinate vector of some normal chart.
The Ricci entry R is computed from the determinant in that chart.
The function ρ gives the squared norm of the defining equations and
T is the reference Hermitian form in the chosen pointwise frames. -/
def HasAdaptedProductCharts (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (D : I → LeviMean Y) (η : X → Y) (f : Y → ℝ) (u : X → ℝ) (μ ν : Measure X)
    (h c : ℝ) (A : X → H ≃L[ℂ] W × ℂ) (n : ℕ) (R T : X → H → ℝ)
    (ρ : Y → ℝ) (K : ℝ) : Prop :=
  ∀ y e, ‖e‖ = 1 →
    ∃ (k : Fin n) (χ : (Fin n → ℂ) → X) (V : (Fin n → ℂ) → Fin n → H)
      (G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
      (F P : (Fin n → ℂ) → ℝ) (φ : (Fin n → ℂ) → ℂ),
      IsNormalProductStep B D η f u μ ν h c A y χ V G F P φ ∧
      V 0 k = e ∧
      R y e = -axisSum (realAxis k) (imagAxis k) (fun z => log (G z).det.re) / 4 ∧
      HasWeightedEquations (ρ ∘ η) χ (fun i => T y (V 0 i)) K

variable {R T : X → H → ℝ} {ρ : Y → ℝ} {K : ℝ}

/-- The same smooth old potential enters the measure equation and the
mean test. The exact lower bound retains the vertical component. -/
theorem HasAdaptedProductCharts.ricci_lower [BorelSpace X] [μ.IsOpenPosMeasure]
    [T2Space Y] [BorelSpace Y]
    (charts : HasAdaptedProductCharts B D η f u μ (m u) h c A n R T ρ K)
    (sol : SolvesExponentialStep Q m μ h (f ∘ η) u) (mass : IsLocalFixedMass Q m)
    (hh : 0 < h) (ce : Continuous η) (cf : Continuous f)
    (strict : ∀ x ∈ range η, HasStrictMeans D x f)
    (y : X) (e : H) (he : ‖e‖ = 1) :
    (c * ‖(A y e).2‖ ^ 2 - 1) / (2 * h) ≤ R y e := by
  obtain ⟨k, χ, V, G, F, P, φ, node, align, ric, _⟩ := charts y e he
  have old := node.old_bound ce cf (strict _ (mem_range_self y)) k
  rw [align] at old
  rw [ric, node.ricci sol mass hh (cf.comp ce)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end MeasureTheory
