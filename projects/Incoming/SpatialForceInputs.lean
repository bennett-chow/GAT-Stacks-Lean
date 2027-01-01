/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import OriginalUniformContactSources

/-! # First metric derivatives for a positive exponential equation -/

noncomputable section

open Filter Set DifferentialGeometry ComplexManifold
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Frame" => Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)

/-- The derivative of the metric part of the force contributes precisely
twice the lowered connection component, with the given slot order. -/
def SpatialForceProjection (U : Set E) (g : E → Bilin) : Prop :=
  nativePositiveChart U g → ∀ z ∈ U, ∀ a d v : E,
    fderiv ℝ (fun y => g y a d) z v +
      fderiv ℝ (fun y => g y (Complex.I • a) d) z (Complex.I • v) =
        2 * g z (nativeKahlerGamma g z v d) a

/-- First derivatives are required only for the remainder after moving
the nonnegative multiple of the metric to the left. For a log volume
of the form l u + f the coefficient is 2l. -/
def SpatialForceBounds (V : Set E) (g : E → E → E → ℝ) (L : E → ℝ) (μ R C : ℝ) : Prop :=
  let H := fun a d y => nativeKahlerForcing L a d y + μ * g y a d
  ∀ z ∈ V, ∀ a d : E, ‖a‖ ≤ R → ‖d‖ ≤ R →
    DifferentiableAt ℝ (H a d) z ∧ |H a d z| ≤ C ∧
    ∀ v : E, ‖v‖ ≤ R → |fderiv ℝ (H a d) z v| ≤ C

/-- Uniform over all closed positive forms with the stated local
two-sided comparison and forcing bounds. A separate bound for the
derivative of the full Ricci tensor is not required. -/
def SpatialForcedDerivative (x : G) (b : Frame) (V : Set E) (ρ : E → ℝ) (μ R C : ℝ) : Prop :=
  let c := chartAt E x
  IsCompact V → V ⊆ c.target →
  (∀ z ∈ V, ContDiffAt ℝ ∞ ρ z) → (∀ z ∈ V, ρ z ≠ 0 → V ∈ 𝓝 z) →
  0 ≤ μ → 1 ≤ R → 0 ≤ C → (∀ i, ‖b i‖ ≤ R) →
  ∃ D : ℝ, 0 ≤ D ∧ ∀ Ω : DifferentialForm I G 2,
    IsReal11 Ω → (∀ y, PosAt Ω y) → DifferentialForm.exteriorDerivative Ω = 0 →
    let g := fun z a d => DifferentialForm.chartPullback c Ω z ![a, Complex.I • d]
    let W := fun z => Matrix.of fun i j => g z (b i) (b j)
    let L := fun z => Real.log (Real.sqrt (W z).det)
    SpatialForceBounds V g L μ R C →
    (∀ z ∈ V, ∀ a : E, ‖a‖ ^ 2 ≤ R * g z a a ∧ g z a a ≤ R * ‖a‖ ^ 2) →
    ∀ z ∈ V, ∀ a d v : E, ‖a‖ ≤ 1 → ‖d‖ ≤ 1 → ‖v‖ ≤ 1 →
      |ρ z * fderiv ℝ (fun y => g y a d) z v| ≤ D

/-- The log determinant is allowed to contain the unknown potential.
Only the remaining function and the smooth background will be
differentiated in the bound. The displayed Hessian is real. -/
def SpatialLogLaw (U : Set E) (g A : E → Bilin) (L u f : E → ℝ) (l : ℝ) : Prop :=
  ∀ z ∈ U, ContDiffAt ℝ ∞ u z ∧ L z = f z + l * u z ∧
    (∀ a d, g z a d = g z d a) ∧ (∀ a d, A z a d = A z d a) ∧
    ∀ a, g z a a = A z a a +
      (fderiv ℝ (fderiv ℝ u) z a a +
        fderiv ℝ (fderiv ℝ u) z (Complex.I • a) (Complex.I • a)) / 2

/-- On the same open set the mixed identity follows from the diagonal
potential law, including the coefficient of the unknown metric. -/
def SpatialForceLaw (U : Set E) (g A : E → Bilin) (L u f : E → ℝ) (l : ℝ) : Prop :=
  IsOpen U → SpatialLogLaw U g A L u f l → (∀ z ∈ U, ContDiffAt ℝ ∞ f z) →
  ∀ z ∈ U, ∀ a d, nativeKahlerForcing L a d z + 2 * l * g z a d =
    nativeKahlerForcing f a d z + 2 * l * A z a d

/-- The constant for the force is chosen before the form or solution.
No third derivative of u occurs among the quantitative inputs. -/
def SpatialForceEstimate (U V : Set E) (l R C : ℝ) : Prop :=
  IsOpen U → V ⊆ U → 0 ≤ l → 1 ≤ R → 0 ≤ C →
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (g A : E → Bilin) (L u f : E → ℝ),
    SpatialLogLaw U g A L u f l → nativeJetBound U C 3 f → nativeJetBound U C 1 A →
    SpatialForceBounds V (fun z a d => g z a d) L (2 * l) R D

end MMPCheck.Projective
end
