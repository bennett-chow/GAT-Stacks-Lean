/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap

/-! # Principal image tests from the original projective open -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

open scoped BoundedContinuousFunction

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

/-- The subset is a scheme open in the specified projective model.
In each chart neighborhood only the ordinary projective coordinates
and ground scalar values are prescribed. -/
def nativeDiscZariskiImage {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme.{0}} (i : X ⟶ Proj 𝒜) {β : Type*} (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] (S : Set V) : Prop :=
  ∃ (m : V → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ) (O : X.Opens),
    (∀ y, IsLocalHom (ε y)) ∧ (∀ y, y ∈ S ↔ m y ∈ O) ∧
    ∀ p : V, let c := chartAt F p
      ∀ z ∈ c.target, ∃ b, ∀ᶠ x in 𝓝 z,
        nativeDiscRegularPatch 𝒜 i v hv (m ∘ c.symm) (fun t => ε (c.symm t)) x b

/-- Produce a holomorphic nonvanishing test at every included point
of a common neighborhood, without a principal divisor hypothesis. -/
def nativeDiscMarkingZariskiContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}} (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
      {V : Type*} [TopologicalSpace V] [ChartedSpace F V] (S : Set V),
      nativeDiscZariskiImage 𝒜 i v hv F S → nativeDiscPrincipalRange F S

/-- Fix a single chart neighborhood. For each included point, take
a principal subopen in that chart and lift the section to a fraction. -/
theorem native_disc_marking_zariski : nativeDiscMarkingZariskiContract := by
  intro σ A _ _ _ 𝒜 _ X i _ β _ v hv ha F _ _ V _ _ S him
  obtain ⟨m, ε, O, hε, hs, hr⟩ := him
  intro p c z hz
  obtain ⟨b, hb⟩ := hr p z hz
  let D := {x | nativeDiscRegularPatch 𝒜 i v hv (m ∘ c.symm) (fun t => ε (c.symm t)) x b}
  refine ⟨D, hb, ?_⟩
  intro x hx hxs
  let U := Proj.basicOpen 𝒜 (v b)
  have hU := Proj.isAffineOpen_basicOpen 𝒜 (v b) (hv b) Nat.one_pos
  have hm : m (c.symm x) ∈ i ⁻¹ᵁ U := hx.1.self_of_nhds
  obtain ⟨d, hd, hdx⟩ := (hU.preimage i).exists_basicOpen_le
    (⟨m (c.symm x), (hs _).mp hxs⟩ : O) hm
  obtain ⟨s, hs'⟩ := i.app_surjective U hU d
  obtain ⟨a, he⟩ :=
    (Proj.basicOpenIsoAway 𝒜 (v b) (hv b) Nat.one_pos).commRingCatIsoToRingEquiv.surjective s
  change Proj.awayToSection 𝒜 (v b) a = s at he
  let f := nativeDiscPatchEval 𝒜 i (m ∘ c.symm) (fun t => ε (c.symm t)) (v b) a
  have hit (y) (hy : y ∈ D) : f y ≠ 0 ↔ m (c.symm y) ∈ X.basicOpen d := by
    have h : i (m (c.symm y)) ∈ Proj.basicOpen 𝒜 (v b) := hy.1.self_of_nhds
    have hy' : m (c.symm y) ∈ i ⁻¹ᵁ U := h
    rw [X.mem_basicOpen d _ hy', ← isUnit_map_iff (ε (c.symm y)), isUnit_iff_ne_zero,
      ← hs']
    simp only [f, nativeDiscPatchEval, Function.comp_apply, dite_eq_left h, he]
    rfl
  refine ⟨f, (hit x hx).mpr hdx, ?_⟩
  intro y hy
  exact ⟨(native_disc_pole_charts 𝒜 i v hv ha (m ∘ c.symm) (fun t => ε (c.symm t))
    y b hy a).differentiableAt (by simp), fun h => (hs _).mpr (hd ((hit y hy).mp h))⟩

end DifferentialGeometry.PDE.RicciFlow
end
