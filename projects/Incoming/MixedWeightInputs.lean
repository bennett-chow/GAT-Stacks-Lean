/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import StokesInputExceptional
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Vanishing of the weighted mixed masses at the actual smoothing scales -/

noncomputable section

open Set Filter MeasureTheory DifferentialGeometry ComplexManifold
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open ComplexManifold.PotentialCurrent
open scoped ContDiff Manifold Topology NNReal ENNReal

namespace MMPCheck.Projective

/-- The height at scale δ. Its negative complex Hessian has a lower bound
independent of δ when t is the squared norm of a fixed section. -/
def sectionHeight (δ t : ℝ) : ℝ := Real.log (1 + t) - Real.log (δ + t)

/-- The weight in the Ricci error is bounded by a logarithmic cutoff of
the same scale, including at zeros of the section. -/
def HeightComparison : Prop :=
  ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t →
    δ / (δ + t) ≤ sectionHeight δ t / (-Real.log δ) ∧
    sectionHeight δ t / (-Real.log δ) ≤ 1

/-- P j i has i copies of the solution form in place of the background.
The bound on replacing one copy is for the unnormalized height. -/
def MixedWeight {X : Type*} [MeasurableSpace X] (t : X → ℝ) (δ : ℕ → ℝ)
    (ν : Measure X) [IsFiniteMeasure ν] (P : ℕ → ℕ → Measure X) (d : ℕ) : Prop :=
  Measurable t → (∀ x, 0 ≤ t x) → ν {x | t x = 0} = 0 →
  (∀ j, δ j ∈ Ioo (0 : ℝ) 1) → Tendsto δ atTop (𝓝 0) →
  (∀ j, IsFiniteMeasure (P j d)) →
  ∀ (C : ℝ≥0) (A : ℝ), (∀ j, P j 0 ≤ (C : ℝ≥0∞) • ν) →
  (∀ j i, i < d →
    (∫ x, sectionHeight (δ j) (t x) ∂P j (i + 1)) -
      (∫ x, sectionHeight (δ j) (t x) ∂P j i) ≤ A) →
  Tendsto (fun j => ∫ x, δ j / (δ j + t x) ∂P j d) atTop (𝓝 0)

attribute [local instance] ComplexManifold.realIsManifold
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]

local notation "I" => 𝓘(ℝ, E)

/-- On a compact resolution it suffices to exhibit the closed complementary
products, the slot identities and a uniform mass bound for the negative part
of the height Hessian. No assumed limiting mixed measure or convergence of
the metrics on the deleted set. -/
def CompactMixedWeight {n d : ℕ} (h : 2 + 2 * d = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E)
    (t : C^∞⟮I, X; ℝ⟯) (δ : ℕ → ℝ) (ν : Measure X) [IsFiniteMeasure ν]
    (P : ℕ → ℕ → Measure X) : Prop :=
  (∀ x, 0 ≤ t x) → ν {x | t x = 0} = 0 →
  (∀ j, δ j ∈ Ioo (0 : ℝ) 1) → Tendsto δ atTop (𝓝 0) →
  (∀ j, IsFiniteMeasure (P j d)) →
  ∀ (C : ℝ≥0) (M R : ℝ), (∀ j, P j 0 ≤ (C : ℝ≥0∞) • ν) → 0 ≤ M →
  ∀ (u : ℕ → C^∞⟮I, X; ℝ⟯), (∀ j x, ‖u j x‖ ≤ M) →
  (∀ j i, i < d → ∃ (T : Form E X (2 * d)) (l r : Measure X),
    exteriorDerivative T = 0 ∧ jPullback jPullbackSmooth T = T ∧
    IsFiniteMeasure l ∧ IsFiniteMeasure r ∧ r.real univ ≤ R ∧
    (∀ f : C^∞⟮I, X; ℝ⟯,
      (∫ x, f x ∂P j (i + 1)) - (∫ x, f x ∂P j i) =
        topIntegral b (f • castForm h (wedge (manifoldDdc J (u j) (u j).contMDiff) T))) ∧
    ∀ ψ : C^∞⟮I, X; ℝ⟯, (∀ x, ψ x = sectionHeight (δ j) (t x)) →
      ∀ f : C^∞⟮I, X; ℝ⟯,
        topIntegral b (f • castForm h (wedge (manifoldDdc J ψ ψ.contMDiff) T)) =
          (∫ x, f x ∂l) - ∫ x, f x ∂r) →
  Tendsto (fun j => ∫ x, δ j / (δ j + t x) ∂P j d) atTop (𝓝 0)

end MMPCheck.Projective
end
