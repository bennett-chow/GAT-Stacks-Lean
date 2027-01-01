/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.LengthVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Flux
import DifferentialGeometry.Geometry.Metric.Euclidean
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # The four-dimensional orbifold positive mass boundary

The one-ended Euclidean specialization of Tao Ju and Jeff Viaclovsky,
*Conformally Prescribed Scalar Curvature on Orbifolds*, Definition 1.4 and Theorem 1.9
(DOI 10.1007/s00220-022-04542-3), is a named proposition. The metric in its mass,
volume, curvature, length distance, and isometry is the same metric. -/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology BigOperators

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- An entire Euclidean exterior identifies with the complement of a compact core in the
regular locus. Smoothness is tested against the uniformizing charts on the exterior. -/
structure EuclideanEnd (A : Atlas X) where
  chart : OpenPartialHomeomorph V X
  radius : ℝ
  radius_pos : 0 < radius
  source_eq : chart.source = {z | radius < ‖z‖}
  compact_core : IsCompact chart.targetᶜ
  regular : ∀ x ∈ chart.target, A.Regular x
  smooth_coordinates : ∀ p : X, ∀ z : (A.chart p).Domain,
    (A.chart p).project z ∈ chart.target →
      IsLocalDiffeomorphAt model model ∞ (chart.symm ∘ (A.chart p).project) z

/-- The matrix functions used for ADM are the covariant components in the specified end
chart. The equality is tested on all pairs of tangent vectors, including mixed pairs. -/
def EuclideanEnd.Components (h : EuclideanEnd A) (g : RiemannianMetric A)
    (G : Fin 4 → Fin 4 → V → ℝ) : Prop :=
  ∀ p (z : (A.chart p).Domain), (A.chart p).project z ∈ h.chart.target →
    ∀ v w : TangentSpace model z,
    let Ψ := h.chart.symm ∘ (A.chart p).project
    let D := mfderiv model model Ψ z
    (g.lift p).inner z v w =
      ∑ i, ∑ j, G i j (Ψ z) * inner ℝ (coordinateAxis i) (D v) * inner ℝ (coordinateAxis j) (D w)

/-- Order-`τ` ALE decrease through every finite derivative order (JV Definition 1.4).
The end group here is trivial by the domain of `EuclideanEnd.chart`. -/
def EuclideanEnd.HasOrder (h : EuclideanEnd A) (G : Fin 4 → Fin 4 → V → ℝ) (τ : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C > 0, ∃ S ≥ h.radius, ∀ z : V, S < ‖z‖ → ∀ i j : Fin 4,
    ‖iteratedFDeriv ℝ k (fun y => G i j y - if i = j then 1 else 0) z‖ ≤
      C * ‖z‖ ^ (-(τ + (k : ℝ)))

theorem EuclideanEnd.finite_singular (h : EuclideanEnd A) : {x | ¬A.Regular x}.Finite :=
  A.finite_singular_of_compact_core _ h.compact_core (fun x hx => h.regular x (by simpa using hx))

/-- The Riemannian isometry in the rigidity conclusion, written in local lifts. The
same homeomorphism carries the metric length distance and every chart's smooth tensor. -/
structure EuclideanIsometry (g : RiemannianMetric A) where
  map : X ≃ₜ V
  trivial : ∀ x, A.Regular x
  distance : ∀ x y, g.lengthEDist x y = edist (map x) (map y)
  smooth_lift : ∀ p : X, IsLocalDiffeomorph model model ∞ (map ∘ (A.chart p).project)
  isometric_lift : ∀ p (z : (A.chart p).Domain) (v w : TangentSpace model z),
    let D := mfderiv model model (map ∘ (A.chart p).project) z
    (g.lift p).inner z v w = (euclideanMetric (E := V)).inner (map ((A.chart p).project z))
      (D v) (D w)

/-- Ju–Viaclovsky's published rigidity theorem, restricted to one AE end in dimension
four. The metric on the underlying space is required to be the orbifold length distance.
Callers supply this external result explicitly. -/
def PositiveMassRigidity (Y : Type*) [MetricSpace Y] [ConnectedSpace Y]
    [SecondCountableTopology Y] [CompleteSpace Y] : Prop :=
  let _ : MeasurableSpace Y := borel Y
  ∀ (B : Atlas Y) (g : RiemannianMetric B) (e : EuclideanEnd B)
    (μ : @Measure Y (borel Y)) (G : Fin 4 → Fin 4 → V → ℝ),
    (∀ S > e.radius, IsCompact (e.chart '' {z : V | S < ‖z‖})ᶜ) →
    (∀ x y, edist x y = g.lengthEDist x y) → g.HasVolume μ →
    e.Components g G → (∃ τ > 1, e.HasOrder G τ) →
    (∀ p, 0 ≤ g.scalar p) → Integrable g.scalar μ →
    HasADMMass G 0 → Nonempty (EuclideanIsometry g)

end BryantOrbifold
