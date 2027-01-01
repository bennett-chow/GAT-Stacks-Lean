/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RicciFlow.Analysis.Elliptic.RegularVolumeSpeed

/-! # Retaining the very same smoothing sequence in the scalar step -/

open Set Filter Real MeasureTheory MeasureTheory.RegularMassChart
open scoped Topology ContDiff ComplexOrder

namespace MMPCheck.Projective

variable {X Y Λ : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {d : ℕ}

/-- The estimates of HasInteriorApproximation with its sequence V
named, so that the geometric estimates can use that sequence too. -/
def InteriorSequence (C : RegularMassChart X Y d) (D : Λ → LeviMean Y)
    (τ μ : Measure X) (t : ℝ) (v : Y → ℝ) (V : ℕ → Y → ℝ) : Prop :=
  (∀ x, map (C.chart x) (𝓝 0) = 𝓝 x) ∧
  ∃ (J : Type) (A : PotentialCover C.inclusion J) (m : (X → ℝ) → Measure X) (θ : Measure Y)
    (K L : X → Set (Fin d → ℂ)) (a b : ℝ) (F : X → ℝ),
    C.HasRegularGeometry τ m A ∧ A.ExtendsLocal ∧
    HasPowerContinuity A.admissible (pushRegularMass C.inclusion m) θ ∧
    HasHigherDensity (μ.map C.inclusion) θ ∧ Measurable F ∧
    μ = τ.withDensity (fun x => ENNReal.ofReal (exp (F x))) ∧
    (∀ x, C.HasInteriorEstimates x V (K x) (L x)) ∧
    (∀ j, ∀ y ∈ range C.inclusion, V j y ∈ Icc a b) ∧
    C.HasPatchMargins D K V ∧ C.HasApproximateLaw V t v F

/-- Select the indices before choosing the point or the converging
background coefficients. Use the existing implicit solution as limit. -/
def SelectedMatrices (C : RegularMassChart X Y d) (V : ℕ → Y → ℝ) (u : X → ℝ) : Prop :=
  ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ (x : X) (A : ℕ → Matrix (Fin d) (Fin d) ℂ),
    Tendsto A atTop (𝓝 (C.background x)) →
      Tendsto (fun j => C.jetMatrix x (V (l j)) (A (l j))) atTop (𝓝 (C.spatialMatrix u x))

variable [BorelSpace X] [SigmaCompactSpace X] [CompactSpace Y] [T2Space Y] [BorelSpace Y]

/-- The named approximation both supplies the original existence input
and identifies the limiting matrices for any given scalar solution. -/
def InteriorSelection (C : RegularMassChart X Y d) (D : Λ → LeviMean Y)
    (τ μ : Measure X) [μ.IsOpenPosMeasure] (t : ℝ) (v : Y → ℝ) (V : ℕ → Y → ℝ) : Prop :=
  InteriorSequence C D τ μ t v V → C.HasInteriorApproximation D τ μ t v ∧
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : Set (X → ℝ)) (m : (X → ℝ) → Measure X),
    C.HasStokesModel E D τ P m → 0 < t → Continuous v →
    ∀ u, SolvesExponentialStep P m μ t (v ∘ C.inclusion) u →
      u ∈ C.regularOutputs D ∧ SelectedMatrices C V u

end MMPCheck.Projective
