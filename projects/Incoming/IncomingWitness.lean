/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
-- Private adaptation using Peng Lu’s scalar comparison in the original affine gauge.
import SliceDescent
import WitnessVolume

/-! # The scalar and metric data used by the incoming argument

Keep the smooth extension of the two forms, the exact scalar path
and the proper-time transport attached to a single solution.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.FixedPackage

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

open MMPCheck

/-- The potential is given on the source regular locus. The resolution
uses its literal pullback. The measure assertion accepts the given scalar
volume equation at any one proper time. -/
def _root_.MMPCheck.IncomingWitness
    {E Y V N δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [TopologicalSpace N] [Fintype δ]
    [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω]
    (n : ℕ) (α : δ → ℝ) (mem : Y → δ → Prop) (regular : Ω → Prop)
    (q : Y → N) (H₁ : Y → E → ℝ) (iV : Ω → V) (AV BV : Form E V 2)
    (T t₀ : ℝ) (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V) (φ : ℝ → V → ℝ) : Prop :=
  let c := fun p : Y => chartAt E p
  let χV := T⁻¹ • (BV - AV)
  ∃ _ : ConnectedSpace Ω, ∃ H₀ : Y → E → ℝ, ∃ U : Y → Set E,
  (∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) ∧
  ∃ C₀ C₁ : Form E Y 2,
  nativeDiscPointBackground c U H₀ C₀ ∧ nativeDiscPointBackground c U H₁ C₁ ∧
  let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
  let B₁ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₁
  ∃ hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ iV,
  DifferentialForm.pullback iV hR AV = B₀ ∧ DifferentialForm.pullback iV hR BV = B₁ ∧
  let χ₀ := DifferentialForm.pullback iV hR χV
  B₀ + T • χ₀ = B₁ ∧
  ∃ f ν : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯,
  (∀ t ∈ Ioo 0 T, ⇑(f t) = φ t) ∧ nativeDiscPointPath T AV χV h f ν ∧
  ∃ g, nativeDiscPointTransport iV h g ∧ nativeDiscPointProperMove iV g h T ∧
  let f₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯ := fun t => (⟨(f t) ∘ iV, (f t).contMDiff.comp hR⟩)
  let ν₀ : ℝ → C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯ := fun t => (⟨(ν t) ∘ iV, (ν t).contMDiff.comp hR⟩)
  ∃ k : SmoothRiemannianMetric 𝓘(ℝ, E) Y, CanonicalKahlerPotential.IsKahler k ∧
  let W := fun x => Real.exp (-(ν₀ t₀ x / 2)) *
    riemannianVolumeDensity (k.restrictOpen Ω) (g t₀) x
  ∃ Ψ : N → ℝ, ResolvedTerminal Ω n α mem regular q c H₁ B₀ B₁ χ₀ T g f₀ ν₀ k W Ψ ∧
  letI : MeasurableSpace V := borel V
  ∀ (μ : Measure V) (s : ℝ), s ∈ Ioo 0 T →
    kahlerVolume (h s) = μ.withDensity
      (fun y => ENNReal.ofReal (Real.exp (deriv (fun t => φ t y) s / 2))) →
    adaptedVolume (k.restrictOpen Ω) W = μ.comap iV

end DifferentialGeometry.PDE.RicciFlow.FixedPackage
end
