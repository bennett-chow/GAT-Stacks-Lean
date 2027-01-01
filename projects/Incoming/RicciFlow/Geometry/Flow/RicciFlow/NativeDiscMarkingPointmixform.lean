/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmix
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforms
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow

/-! # Interpolated forms and their restrictions to all open loci -/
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

/-- On the same smaller charts both backgrounds have the exact Levi identities,
with a strictly positive ambient potential for the new endpoint. -/
def nativeDiscPointBlend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    {A : Y → Type*} [∀ p, NormedAddCommGroup (A p)] [∀ p, NormedSpace ℂ (A p)]
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (ψ : ∀ p, E → A p)
    (P : ∀ p, A p → ℝ) (C₀ C₁ : Form E Y 2) (θ : ℝ) : Prop :=
  ∃ (V : Y → Set E) (R : ∀ p, A p → ℝ),
    (∀ p, IsOpen (V p) ∧ V p ⊆ U p ∧ c p p ∈ V p) ∧
    (∀ p, ∀ z ∈ V p, ContDiffAt ℝ 2 (R p) (ψ p z) ∧
      ∀ w, w ≠ 0 → 0 < nativeDiscLevi (R p) (ψ p z) w) ∧
    nativeDiscPointBackground c V (fun p => P p ∘ ψ p) C₀ ∧
    nativeDiscPointBackground c V (fun p => R p ∘ ψ p) ((1 - θ) • C₀ + θ • C₁)

/-- Assemble the mixed potentials with the affine combination of the original forms. -/
def nativeDiscMarkingPointmixformContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    {A B : Y → Type*} [∀ p, NormedAddCommGroup (A p)] [∀ p, NormedSpace ℂ (A p)]
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (ψ : ∀ p, E → A p)
    (ρ : ∀ p, E → B p) (P : ∀ p, A p → ℝ) (Q : ∀ p, B p → ℝ)
    (C₀ C₁ : Form E Y 2) (θ : ℝ),
    (∀ p, U p ∈ 𝓝 (c p p)) →
    nativeDiscPointBackground c U (fun p => P p ∘ ψ p) C₀ →
    nativeDiscPointBackground c U (fun p => Q p ∘ ρ p) C₁ →
    (∀ p, nativeDiscPointMixedChart (ψ p) (ρ p) (P p) (Q p) (c p p) θ) →
    nativeDiscPointBlend c U ψ P C₀ C₁ θ

open private closed_add closed_smul from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence

/-- Shrink once in the original charts, before choosing the open locus.
Both restriction identities use precisely the same ambient representatives. -/
theorem native_disc_marking_pointmixform : nativeDiscMarkingPointmixformContract := by
  intro E _ _ Y _ _ _ A B _ _ c U ψ ρ P Q C₀ C₁ θ hu h₀ h₁ hmix
  choose R hR using hmix
  choose V hv ho hx using fun p => _root_.mem_nhds_iff.mp (inter_mem (hu p) (hR p))
  refine ⟨V, R, fun p => ⟨ho p, fun _ h => (hv p h).1, hx p⟩,
    fun p z hz => ⟨(hv p hz).2.2.1, (hv p hz).2.2.2.1⟩,
    ⟨h₀.1, fun p z hz => h₀.2.1 p z (hv p hz).1,
      fun Ω hn p z hz => h₀.2.2 Ω hn p z ⟨(hv p hz.1).1, hz.2⟩⟩,
    closed_add _ _ (closed_smul _ _ h₀.1) (closed_smul _ _ h₁.1), ?_, ?_⟩
  · intro p z hz w
    rw [(hv p hz).2.2.2.2 w, h₀.2.1 p z (hv p hz).1 w, h₁.2.1 p z (hv p hz).1 w]
    rfl
  · intro Ω hn D S p z hz w
    have hu' : z ∈ U p ∩ (S p).target := ⟨(hv p hz.1).1, hz.2⟩
    dsimp only [D]
    rw [(hv p hz.1).2.2.2.2 w, h₀.2.2 Ω hn p z hu' w, h₁.2.2 Ω hn p z hu' w,
      DifferentialForm.pullback_add, DifferentialForm.pullback_smul,
      DifferentialForm.pullback_smul]
    rfl

end DifferentialGeometry.PDE.RicciFlow
end
