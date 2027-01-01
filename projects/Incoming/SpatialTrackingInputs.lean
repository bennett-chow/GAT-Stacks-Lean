/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialShiftInputs
import OriginalPoissonStepsSources

/-! # Tracking the log volume minus the positive shift -/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.PDE.RicciFlow
open ComplexManifold ComplexManifold.PotentialCurrent FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Form₂" => DifferentialForm I G 2
local notation "Sc" => C^∞⟮I, G; ℝ⟯
local notation "J" => canonicalRealTangentJ (E := E) (M := G)

variable [T2Space G] [CompactSpace G]

/-- Keep the error in the same additive class at the final clock.
No change of representatives or choice of an infinite path is needed. -/
def SpatialFiniteTracking : Prop :=
  ∀ {X U : Type*} (P : U → Prop) (F : U → X → ℝ) (z : X → ℝ)
    (R : (X → ℝ) → ℝ → Prop) (r C d : ℝ),
    0 < r → 0 ≤ C → 0 < d →
    R 0 0 → (∀ f a g b, R f a → R g b → R (f + g) (a + b)) →
    (∃ u, P u ∧ F u = 0) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u, P u → ∀ e ∈ Icc 0 r,
      R (fun x => F u x - t * z x) e →
      ∀ s ∈ Ioc (0 : ℝ) d, ∃ v, P v ∧ R (fun x => F v x - F u x - s * z x) (C * s ^ 2)) →
    ∀ τ : ℝ, 0 < τ → ∃ (u : U) (e : ℝ), P u ∧ e ∈ Icc 0 τ ∧ R (fun x => F u x - z x) e

/-- The affine perturbation of the actual fixed form. -/
def spatialMAForm (θ : Form₂) (u : Sc) : Form₂ :=
  θ + manifoldDdc J u u.contMDiff

/-- The log equation is based at the initial positive form itself. -/
def spatialLogMap (θ : Form₂) (l : ℝ) (u : Sc) (x : G) : ℝ :=
  Real.log (volumeRatio (spatialMAForm θ u) θ x) - l * u x

/-- The shifted Laplacian has exactly the needed complex trace.
There is no mean-zero restriction on the prescribed velocity. -/
def SpatialShiftVelocity (Ω : Form₂) : Prop :=
  ∀ (ho : IsReal11 Ω) (hp : ∀ x, PosAt Ω x), DifferentialForm.exteriorDerivative Ω = 0 →
    let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho hp
    ∀ (l : ℝ), 0 < l → ∀ z : Sc, ∃ w : Sc,
      (∀ x, ΔG g w x = 2 * (l * w x + z x)) ∧
      ∀ x, relTrace Ω (manifoldDdc J w w.contMDiff) x = l * w x + z x

/-- Identify the one-step error in the same logarithmic coordinates. -/
def SpatialLogIncrement (θ : Form₂) (l : ℝ) (u w z : Sc) (s : ℝ) : Prop :=
  let Ω := spatialMAForm θ u
  let V := manifoldDdc J w w.contMDiff
  IsReal11 θ → (∀ x, PosAt θ x) → (∀ x, PosAt Ω x) →
    (∀ x, PosAt (Ω + s • V) x) → (∀ x, relTrace Ω V x = l * w x + z x) →
    spatialMAForm θ (u + s • w) = Ω + s • V ∧
    ∀ x, spatialLogMap θ l (u + s • w) x - spatialLogMap θ l u x - s * z x =
      Real.log (volumeRatio (Ω + s • V) Ω x) - s * relTrace Ω V x

/-- A priori bounds on the current positive form and its smooth
linear correction. They may depend on the fixed class and jet order. -/
def SpatialCorrectionControl (θ : Form₂) (l : ℝ) (z : Sc)
    (R : (G → ℝ) → ℝ → Prop) : Prop :=
  ∃ r C d : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 < d ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : Sc,
      let Ω := spatialMAForm θ u
      ∀ (ho : IsReal11 Ω) (hp : ∀ x, PosAt Ω x),
        let g := metricOfPositiveReal11Form J Ω canonicalRealTangentJ_sq ho hp
        ∀ e ∈ Icc 0 r, R (fun x => spatialLogMap θ l u x - t * z x) e →
        ∀ w : Sc, (∀ x, ΔG g w x = 2 * (l * w x + z x)) →
          let V := manifoldDdc J w w.contMDiff
          (∀ x v, -C * Ω x ![v, J x v] ≤ V x ![v, J x v]) ∧
          ∀ s ∈ Ioc (0 : ℝ) d, (∀ x, PosAt (Ω + s • V) x) →
            R (fun x => Real.log (volumeRatio (Ω + s • V) Ω x) - s * relTrace Ω V x)
              (C * s ^ 2)

/-- Finitely many shifted solves reach any requested tolerance in
the same error class for which the correction bounds have been proved. -/
def SpatialLogTracking (θ : Form₂) (l : ℝ) (z : Sc) (R : (G → ℝ) → ℝ → Prop) : Prop :=
  IsReal11 θ → (∀ x, PosAt θ x) → DifferentialForm.exteriorDerivative θ = 0 → 0 < l →
    R 0 0 → (∀ f a g b, R f a → R g b → R (f + g) (a + b)) →
    SpatialCorrectionControl θ l z R →
    ∀ τ : ℝ, 0 < τ → ∃ (u : Sc) (e : ℝ), (∀ x, PosAt (spatialMAForm θ u) x) ∧
      e ∈ Icc 0 τ ∧ R (fun x => spatialLogMap θ l u x - z x) e


end MMPCheck.Projective
end
