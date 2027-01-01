/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
-- Private adaptation using Peng Lu’s scalar comparison in the original affine gauge.
import WitnessLimit
import RegularMeasureSolution

/-! # Equality of the two terminal tensors on the common open

Keep the smooth extension of the two forms, the exact scalar path
and the proper-time transport attached to a single solution.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow.FixedComparison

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

/-- The upper semicontinuous representative on the target and the
incoming metric on the full isomorphism locus determine the same
tensor wherever the resolution is an isomorphism. -/
def _root_.MMPCheck.MarkedWitness
    {E Y V N δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [TopologicalSpace N] [Fintype δ]
    [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω]
    (n : ℕ) (α : δ → ℝ) (mem : Y → δ → Prop) (regular : Ω → Prop)
    (q : Y → N) (H₁ : Y → E → ℝ) (iV : Ω → V) (AV BV : Form E V 2)
    (T t₀ : ℝ) (l : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V) (φ : ℝ → V → ℝ)
    (D : TopologicalSpace.Opens Ω) (O : TopologicalSpace.Opens V)
    (kO : SmoothRiemannianMetric 𝓘(ℝ, E) O) : Prop :=
  ∃ h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V, EqOn h l (Ioo 0 T) ∧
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
  (letI : MeasurableSpace V := borel V
   ∀ (μ : Measure V) (s : ℝ), s ∈ Ioo 0 T →
     kahlerVolume (l s) = μ.withDensity
       (fun y => ENNReal.ofReal (Real.exp (deriv (fun t => φ t y) s / 2))) →
     adaptedVolume (k.restrictOpen Ω) W = μ.comap iV) ∧
  (∀ x : Ω, Tendsto (fun t => φ t (iV x)) (𝓝[<] T) (𝓝 (Ψ (q x)))) ∧
  ∃ hin : ∀ x : D, iV x ∈ O,
  let j := fun x : D => (⟨iV x, hin x⟩ : O)
  let : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) D.isOpen)
  let kD := (k.restrictOpen Ω).restrictOpen D
  let mD := fun x : D => W x
  let ψD := fun x : D => Ψ (q x.val)
  let βD := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val B₁
  let χD := DifferentialForm.pullback (Subtype.val : D → Ω) contMDiff_subtype_val χ₀
  ∃ c₀ R₀ : ℝ, 0 < c₀ ∧ 0 < R₀ ∧ ∃ k₀ : SmoothRiemannianMetric 𝓘(ℝ, E) D,
    TerminalData kD k₀ mD ψD βD χD T c₀ R₀ ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ j ∧ nativeDiscPointIsometry k₀ kO j

/-- No extension of the given metric at a singular time enters the
identification. All comparisons are on the open interval. -/
theorem _root_.MMPCheck.marked_witness
    {E Y V N δ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [TopologicalSpace N] [Fintype δ]
    [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    {Ω : TopologicalSpace.Opens Y} [SigmaCompactSpace Ω]
    {n : ℕ} {α : δ → ℝ} {mem : Y → δ → Prop} {regular : Ω → Prop}
    {q : Y → N} {H₁ : Y → E → ℝ} {iV : Ω → V} {AV BV : Form E V 2}
    {T t₀ : ℝ} {h l : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V} {φ : ℝ → V → ℝ}
    (hw : IncomingWitness Ω n α mem regular q H₁ iV AV BV T t₀ h φ)
    (hT : 0 < T) (he : EqOn h l (Ioo 0 T))
    (D : TopologicalSpace.Opens Ω) (O : TopologicalSpace.Opens V)
    (hd : ∀ x ∈ D, regular x) (hin : ∀ x : D, iV x ∈ O)
    (kO : SmoothRiemannianMetric 𝓘(ℝ, E) O)
    (ho : nativeDiscPointLimit (fun t => (l t).restrictOpen O) kO T) :
    MarkedWitness Ω n α mem regular q H₁ iV AV BV T t₀ l φ D O kO := by
  obtain ⟨pc, H₀, U, hU, C₀, C₁, h₀, h₁, hR, hA, hB, hend, f, ν, hf, hp, g, hg, hm,
    k, hk, Ψ, hr, hvol⟩ := hw
  refine ⟨h, he, pc, H₀, U, hU, C₀, C₁, h₀, h₁, hR, hA, hB, hend, f, ν, hf, hp, g, hg,
    hm, k, hk, Ψ, hr, ?_, ?_⟩
  · intro μ s hs eq
    exact hvol μ s hs (by rw [he hs]; exact eq)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, M, c₀, R₀, hc₀, hR₀, hlim, hreg⟩ := hr
  refine ⟨?_, hin, c₀, R₀, hc₀, hR₀, ?_⟩
  · intro x
    refine (hlim x).1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact congrFun (hf t ht) (iV x)
  obtain ⟨k₀, hd₀, hmetric⟩ := hreg D hd
  exact ⟨k₀, hd₀, witness_limit D O iV hR hin hT
    (fun s hs => by rw [← he hs]; exact hg s) k₀ kO hmetric ho⟩

end DifferentialGeometry.PDE.RicciFlow.FixedComparison
end
