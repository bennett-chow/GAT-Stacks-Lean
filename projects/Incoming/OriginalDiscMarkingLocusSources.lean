/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingLocus
import OriginalDiscMarkingValuesSources

/-! # Equations for the joint projective image -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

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

/-- The joint image of the actual two projective evaluations
on a common affine open, using affine point coverage on the source. -/
def nativeDiscIsoMarkingLocusContract : Prop :=
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β γ : Type*} [Fintype β] [Fintype γ]
    (v : β → A) (hv : ∀ l, v l ∈ 𝒜 1) (w : γ → B) (hw : ∀ l, w l ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M : Scheme.{0}} (i : M ⟶ Proj 𝒜) [IsClosedImmersion i] (p : M ⟶ Proj ℬ)
      {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ), nativeDiscLocalValues m ε →
    (∀ W : M.Opens, IsAffineOpen W →
      ∃ _ : Algebra ℂ Γ(M, W), ∃ e : {v : Y // m v ∈ W} → Γ(M, W) →ₐ[ℂ] ℂ,
        Function.Surjective e ∧
        ∀ v s, e v s = ε v.val (M.presheaf.germ W (m v.val) v.property s)) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (c : Y → OpenPartialHomeomorph Y E) (k : Y → β) (b : Y → γ),
      (∀ y, y ∈ (c y).source) →
      (∀ y, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c y).symm)
        (fun z => ε ((c y).symm z)) (c y y) (k y)) →
      (∀ y, nativeDiscRegularPatch ℬ p w hw (m ∘ (c y).symm)
        (fun z => ε ((c y).symm z)) (c y y) (b y)) →
      ∀ (a : Y) (j : β) (l : γ),
        let W := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v j) ⊓ p ⁻¹ᵁ Proj.basicOpen ℬ (w l)
        let O := {y | m y ∈ W}
        a ∈ O →
        O ∈ 𝓝 a ∧ ∃ (d : ℕ) (I : β → Fin d) (J : γ → Fin d) (φ : Y → Fin d → ℂ)
          (S : Set (MvPolynomial (Fin d) ℂ)), ContinuousAt φ a ∧
          (∀ y, ∀ h : m y ∈ W,
            (∀ n, φ y (I n) = nativeDiscProjValue 𝒜 i (m y) (ε y) (hv j) h.1 (hv n)) ∧
            (∀ n, φ y (J n) = nativeDiscProjValue ℬ p (m y) (ε y) (hw l) h.2 (hw n))) ∧
          ∀ z, (∀ P ∈ S, MvPolynomial.eval z P = 0) ↔ z ∈ φ '' O

/-- The graph span theorem supplies generation, and both sets
of coefficients evaluate to scalars on the original carrier. -/
theorem native_disc_iso_marking_locus : nativeDiscIsoMarkingLocusContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β γ _ _ v hv w hw had hbw M i _ p Y _ _ m ε hm hcov
    E _ _ c k b hc hi hp a j l W O ha
  let V := Proj.basicOpen 𝒜 (v j)
  let U := Proj.basicOpen ℬ (w l)
  let r := Proj.awayToSection 𝒜 (v j) ≫ i.appLE V W inf_le_left
  let s := Proj.awayToSection ℬ (w l) ≫ p.appLE U W inf_le_right
  let X := fun n => r (Away.isLocalizationElem (hv j) (hv n))
  let Z := fun n => s (Away.isLocalizationElem (hw l) (hw n))
  obtain ⟨hW, hgen⟩ := native_disc_iso_marking_span 𝒜 ℬ v hv w hw had hbw i p j l
  obtain ⟨alg, e, hsur, he⟩ := hcov W hW
  have hT (T : Subring Γ(M, W)) (hsc : ∀ t, (∃ z : ℂ, ∀ u, e u t = z) → t ∈ T)
      (hX : ∀ n, X n ∈ T) (hZ : ∀ n, Z n ∈ T) : ∀ t, t ∈ T := by
    refine hgen T ?_ ?_ hX hZ
    · intro d
      obtain ⟨z, hz⟩ := native_disc_iso_marking_base 𝒜 i v hv m ε c k hc hi d
      exact hsc _ ⟨z, fun u => (he u _).trans (hz j W inf_le_left u.val u.property)⟩
    intro d
    obtain ⟨z, hz⟩ := native_disc_iso_marking_base ℬ p w hw m ε c b hc hp d
    exact hsc _ ⟨z, fun u => (he u _).trans (hz l W inf_le_right u.val u.property)⟩
  obtain ⟨d, I, J, φ, S, hφ, hval, hS⟩ :=
    native_disc_iso_marking_values m ε hm W a ha e hsur he X Z hT
  refine ⟨hm.1.continuousAt.preimage_mem_nhds (W.isOpen.mem_nhds ha),
    d, I, J, φ, S, hφ, ?_, hS⟩
  intro y hy
  obtain ⟨h₁, h₂⟩ := hval ⟨y, hy⟩
  constructor
  · intro n
    exact (h₁ n).trans ((he _ _).trans
      (native_disc_marking_locus 𝒜 i (hv j) (hv n) W inf_le_left (m y) hy (ε y)))
  intro n
  exact (h₂ n).trans ((he _ _).trans
    (native_disc_marking_locus ℬ p (hw l) (hw n) W inf_le_right (m y) hy (ε y)))

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_locus))

end DifferentialGeometry.PDE.RicciFlow
end
