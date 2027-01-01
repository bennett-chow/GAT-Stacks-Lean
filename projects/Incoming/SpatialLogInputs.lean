/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import OriginalMatrixStepSources
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Logarithmic remainder for the positive exponential step -/

noncomputable section
open scoped Matrix.Norms.Elementwise Topology ContDiff
open Filter Set Matrix DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

/-- The scalar logarithmic defect divided by the square extends
smoothly through zero. The identity includes the zero increment. -/
def SpatialLogDefect : Prop :=
  ∃ R : ℝ → ℝ, ∀ x : ℝ, 0 < 1 + x →
    ContDiffAt ℝ ∞ R x ∧ Real.log (1 + x) = x + x ^ 2 * R x

/-- The real determinant gives twice the log volume increment.
No division by the step is used in the smooth remainder. -/
def SpatialLogDeterminant : Prop :=
  ∀ m : ℕ,
    let Mat := Matrix (Fin m) (Fin m) ℝ
    ∃ R : (Mat × Mat) × ℝ → ℝ, ∀ (A B : Mat) (s : ℝ), 0 < A.det → 0 < (A + s • B).det →
      ContDiffAt ℝ ∞ R ((A, B), s) ∧
      Real.log ((A + s • B).det / A.det) / 2 - s * ((A⁻¹ * B).trace / 2) =
        s ^ 2 * R ((A, B), s)

/-- All mixed derivatives and the last half-Hölder seminorm
have quadratic error on a common compact matrix range. -/
def SpatialLogJets : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m k : ℕ),
    let Mat := Matrix (Fin m) (Fin m) ℝ
    let D := (Mat × Mat) × ℝ
    ∀ (K : Set D) (L : ℝ), IsCompact K →
      (∀ z ∈ K, 0 < z.1.1.det ∧ 0 < (z.1.1 + z.2 • z.1.2).det) →
      0 ≤ L → ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Set E, IsOpen U →
        ∀ (A B : E → Mat) (s : ℝ),
          let f := fun x => ((A x, B x), s)
          MapsTo f U K → nativeJetBound U L k f →
            nativeJetBound U (C * s ^ 2) k (fun x =>
              Real.log ((A x + s • B x).det / (A x).det) / 2 - s * (((A x)⁻¹ * B x).trace / 2))

/-- Relative lower bound and log tracking with one choice of step
threshold. Only matrix data before the step are bounded. -/
def SpatialLogStep : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m k : ℕ) (L a : ℝ), 0 < a →
    let Mat := Matrix (Fin m) (Fin m) ℝ
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧
      ∀ U : Set E, IsOpen U → ∀ A B : E → Mat,
        nativeJetBound U L k A → nativeJetBound U L k B →
        (∀ x ∈ U, a ≤ (A x).det ∧ (A x).PosDef) →
        (∀ x ∈ U, ∀ v : Fin m → ℝ, -C * (v ⬝ᵥ (A x *ᵥ v)) ≤ v ⬝ᵥ (B x *ᵥ v)) ∧
        ∀ s ∈ Icc (0 : ℝ) d,
          nativeJetBound U (C * s ^ 2) k (fun x =>
            Real.log ((A x + s • B x).det / (A x).det) / 2 - s * (((A x)⁻¹ * B x).trace / 2))


end MMPCheck.Projective
end
