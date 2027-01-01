/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointclockratio
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Composite marking from two ordinary point maps -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

/-- Continuity and the nonempty connected inverse images of actual points. -/
def nativeDiscPointConnectedMap {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A]
    (p : Y → A) : Prop :=
  Continuous p ∧ ∀ a, IsConnected (p ⁻¹' {a})

/-- Pass from the individual maps to the resolving space, then to the composite.
Only ordinary point fibers enter. There is no smoothness requirement at a pole. -/
def nativeDiscMarkingPointcompositionContract : Prop :=
  ∀ {Y A : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace A]
    [T2Space A] [ConnectedSpace A] (p : Y → A), nativeDiscPointConnectedMap p →
    ConnectedSpace Y ∧ Topology.IsQuotientMap p ∧
    (∀ C : Set A, IsClosed C → IsConnected C → IsConnected (p ⁻¹' C)) ∧
    ∀ {B : Type*} [TopologicalSpace B] [T2Space B] (r : A → B),
      nativeDiscPointConnectedMap r → ∀ q : Y → B, (∀ y, q y = r (p y)) →
        nativeDiscPointConnectedMap q ∧ Topology.IsQuotientMap q ∧ ConnectedSpace B

/-- Pull back the entire connected source and then each closed fiber
of the terminal morphism along the same compact quotient map. -/
theorem native_disc_marking_pointcomposition : nativeDiscMarkingPointcompositionContract := by
  intro Y A _ _ _ _ _ p hp
  have hs : Function.Surjective p := fun a => (hp.2 a).nonempty
  have hq := Topology.IsQuotientMap.of_surjective_continuous hs hp.1
  have hpre (C : Set A) (hc : IsClosed C) (ht : IsConnected C) : IsConnected (p ⁻¹' C) :=
    hq.isCoinducing.isConnected_preimage_of_isClosed hp.2 hc ht
  have hY : ConnectedSpace Y := connectedSpace_iff_univ.mpr
    (hpre univ isClosed_univ isConnected_univ)
  refine ⟨hY, hq, hpre, ?_⟩
  intro B _ _ r hr q he
  have hfun : q = r ∘ p := funext he
  have hc : Continuous q := hfun.symm ▸ hr.1.comp hp.1
  have hf (b : B) : IsConnected (q ⁻¹' {b}) := by
    rw [hfun, Set.preimage_comp]
    exact hpre _ (isClosed_singleton.preimage hr.1) (hr.2 b)
  have hsur : Function.Surjective q := fun b => (hf b).nonempty
  exact ⟨⟨hc, hf⟩, Topology.IsQuotientMap.of_surjective_continuous hsur hc,
    hsur.connectedSpace hc⟩

end DifferentialGeometry.PDE.RicciFlow
end
