/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointhorizontal
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgaporder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCompactTwist
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # Exact target form on the comparison open -/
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

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ConvexLogCutoff

open GromovHausdorff
open scoped ENNReal

/-- Equality of the actual pulled back forms on all tangent pairs. -/
def nativeDiscPointTargetForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [ChartedSpace F Y]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ Y] [IsManifold 𝓘(ℂ, F) ∞ V]
    (Ω : TopologicalSpace.Opens Y) (j : Ω → V) (hj : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ j)
    (B : Form F V 2) (C : Form F Y 2) : Prop :=
  DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) B =
    DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C

/-- Shared centered potentials force equality, with no derivative term
from a change of representative. -/
def nativeDiscMarkingPointtargetformContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [ChartedSpace F Y]
    [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ Y] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space Y] [T2Space V] (Ω : TopologicalSpace.Opens Y) (j : Ω → V)
    (hj : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ j)
    (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F)
    (H : V → V → ℝ) (K : Y → Y → ℝ) (B : Form F V 2) (C : Form F Y 2),
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y ∧ p ∈ (c p).source) →
    (∀ p, c p p ∈ U p) → nativeDiscPointModel H B →
    nativeDiscPointBackground c U (fun p => K p ∘ (c p).symm) C →
    (∀ x : Ω, H (j x) ∘ j = K x.val ∘ (Subtype.val : Ω → Y)) →
    nativeDiscPointTargetForm Ω j hj B C

open private bc_regular bc_background bc_transport from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointbc
open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri

/-- Compare the same potential on the open with a smooth extension at
each center. Naturality of the local Levi form holds on both slots. -/
theorem native_disc_marking_pointtargetform : nativeDiscMarkingPointtargetformContract := by
  intro F _ _ _ Y V _ _ _ _ _ _ _ _ Ω j hj c U H K B C hc hu hB hC he
  apply ContMDiffSection.ext
  intro x
  obtain ⟨hH, hslot⟩ := hB.2 (j x)
  obtain ⟨L, hL⟩ := bc_regular j hj (H (j x)) (K x.val) x (he x) hH
  let d := c x.val
  have hp : x.val ∈ d.source := (hc x.val).2
  have ht : Tendsto d.symm (𝓝 (d x.val)) (𝓝 x.val) := by
    simpa only [d.left_inv hp] using (d.continuousAt_symm (d.map_source hp)).tendsto
  have hcmp := bc_background c U _ C hC x.val (hc x.val).1 hp (hu x.val) L
    (hL.symm.comp_tendsto ht)
  let i := (Subtype.val : Ω → Y)
  have hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ i := contMDiff_subtype_val
  have htrans : H (j x) ∘ j =ᶠ[𝓝 x] ⇑L ∘ i :=
    (EventuallyEq.of_eq (he x)).trans (hL.symm.comp_tendsto hi.continuous.continuousAt)
  have hpair (u w : TangentSpace 𝓘(ℝ, F) x) :
      DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) B x ![u, w] =
      DifferentialForm.pullback i contMDiff_subtype_val C x ![u, w] := by
    have hb := bc_transport j hj x _ _ hH htrans u w
    have hc' := bc_transport i hi x (⇑L ∘ i) L (Eventually.of_forall L.contMDiff)
      EventuallyEq.rfl u w
    rw [pluri_pair, pluri_pair, hslot, hb, ← hc']
    exact (manifoldDdc_eq_localDdc L L.contMDiff _ _ _).symm.trans
      (congrArg (fun D => D ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x u,
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) i x w]) hcmp.symm)
  ext t
  have hv : ![t 0, t 1] = t := by funext l; fin_cases l <;> rfl
  simpa only [hv] using hpair (t 0) (t 1)

end DifferentialGeometry.PDE.RicciFlow
end
