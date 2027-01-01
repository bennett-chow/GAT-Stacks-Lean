import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Comparisons
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Original metric observations for compact passage of a Cartesian quotient chart. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace DifferentialGeometry.FourManifold
local notation "V" => EuclideanSpace ℝ (Fin 4)

/-- Finite-stage metric observations of a punctured Euclidean quotient chart. -/
structure IsInwardMetricCover {S : ℕ → Type*} [∀ i, PseudoMetricSpace (S i)]
    (p : ∀ i, S i) {Z : Type*} (π : V → Z) (a : ℕ → ℝ) (b ε : ℝ) (f : ∀ i, V → S i) : Prop where
  base : ∀ i, f i 0 = p i
  radial : ∀ i x, a i < ‖x‖ → ‖x‖ < b → |dist (f i x) (p i) - ‖x‖| ≤ ε * ‖x‖
  fiber : ∀ i x y, a i < ‖x‖ → ‖x‖ < b → a i < ‖y‖ → ‖y‖ < b →
    (f i x = f i y ↔ π x = π y)
  lift : ∀ i y, a i < dist y (p i) → dist y (p i) < b →
    ∃ x, f i x = y ∧ |dist y (p i) - ‖x‖| ≤ ε * ‖x‖
  disk : ∀ x : V, x ≠ 0 → ‖x‖ < b → ∃ R > 0, ∀ᶠ i in atTop,
    (∀ z ∈ ball x R, dist (f i z) (f i x) ≤ 2 * dist z x) ∧
    ∀ s, 0 < s → s < R → ∀ y, dist y (f i x) < s/2 →
      ∃ z ∈ ball x s, a i < ‖z‖ ∧ ‖z‖ < b ∧ f i z = y

end DifferentialGeometry.FourManifold
