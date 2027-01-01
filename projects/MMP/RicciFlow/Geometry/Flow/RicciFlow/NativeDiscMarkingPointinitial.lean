/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpath
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Restriction of the original initial trace along the regular lift -/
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

/-- The prescribed initial lower bound and convergence in the given measure. -/
def nativeDiscPointInitial {V : Type*} [MeasurableSpace V] (μ : Measure V)
    (f : ℝ → V → ℝ) (u : V → ℝ) (K : ℝ) : Prop :=
  (∀ᵐ x ∂μ, -K ≤ u x) ∧
    Tendsto (fun t => eLpNorm (f t - u) 1 μ) (𝓝[>] 0) (𝓝 0)

/-- Use the actual preimage measure. The removed portion need not have measure zero. -/
def nativeDiscMarkingPointinitialContract : Prop :=
  ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace F U] [ChartedSpace F V]
    [MeasurableSpace U] [MeasurableSpace V] [BorelSpace U] [BorelSpace V]
    (j : U → V), nativeDiscPointForward F j →
    ∀ (μ : Measure V) [Measure.IsOpenPosMeasure μ] (f : ℝ → V → ℝ) (u : V → ℝ) (K : ℝ),
      nativeDiscPointInitial μ f u K →
      let m := μ.comap j
      Measure.IsOpenPosMeasure m ∧ m.map j = μ.restrict (Set.range j) ∧
        (∀ t, eLpNorm ((f t - u) ∘ j) 1 m ≤ eLpNorm (f t - u) 1 μ) ∧
        nativeDiscPointInitial m (fun t => f t ∘ j) (u ∘ j) K

/-- Initial data restrict with the same lower bound and no increase of the error. -/
theorem native_disc_marking_pointinitial : nativeDiscMarkingPointinitialContract := by
  intro F _ _ U V _ _ _ _ _ _ _ _ j hj μ _ f u K hi m
  obtain ⟨D, e, _, he⟩ := hj.2
  have ho : Topology.IsOpenEmbedding j := by
    have h : j = (Subtype.val : D → V) ∘ e.toHomeomorph := funext fun x => (he x).symm
    rw [h]
    exact D.isOpen.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
  have hm : m.map j = μ.restrict (Set.range j) := ho.measurableEmbedding.map_comap μ
  have hle : m.map j ≤ μ := hm.le.trans Measure.restrict_le_self
  have hb : ∀ t, eLpNorm ((f t - u) ∘ j) 1 m ≤ eLpNorm (f t - u) 1 μ := by
    intro t
    rw [← ho.measurableEmbedding.eLpNorm_map_measure]
    exact eLpNorm_mono_measure _ hle
  refine ⟨Measure.IsOpenPosMeasure.comap μ ho, hm, hb, ?_, ?_⟩
  · exact ho.measurableEmbedding.ae_map_iff.mp (hi.1.filter_mono (ae_mono hle))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi.2
      (fun _ => bot_le) hb

end DifferentialGeometry.PDE.RicciFlow
end
