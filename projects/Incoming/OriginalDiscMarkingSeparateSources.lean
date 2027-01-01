/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSeparate
import OriginalDiscMarkingLocusSources

/-! # Separation by the resolution embedding -/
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

/-- On the given resolution, equality of the ratios of its
closed embedding on a common chart separates the original points. -/
def nativeDiscIsoMarkingSeparateContract : Prop :=
  ∀ {M : Scheme.{0}} (i : M ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] (v : β → A) (hv : ∀ k, v k ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ),
    (∀ W : M.Opens, IsAffineOpen W →
      ∃ _ : Algebra ℂ Γ(M, W), ∃ e : {v : Y // m v ∈ W} → Γ(M, W) →ₐ[ℂ] ℂ,
        Function.Injective e ∧
        ∀ v s, e v s = ε v.val (M.presheaf.germ W (m v.val) v.property s)) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (c : Y → OpenPartialHomeomorph Y E) (k : Y → β),
      (∀ p, p ∈ (c p).source) →
      (∀ p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
        (fun z => ε ((c p).symm z)) (c p p) (k p)) →
      ∀ (x y : Y) (b : β) (hx : i (m x) ∈ Proj.basicOpen 𝒜 (v b))
        (hy : i (m y) ∈ Proj.basicOpen 𝒜 (v b)),
        (∀ l, nativeDiscProjValue 𝒜 i (m x) (ε x) (hv b) hx (hv l) =
          nativeDiscProjValue 𝒜 i (m y) (ε y) (hv b) hy (hv l)) → x = y

/-- Apply character determination only to the closed embedding.
The common evaluation of every coefficient comes from the charts. -/
theorem native_disc_iso_marking_separate : nativeDiscIsoMarkingSeparateContract 𝒜 := by
  intro M i _ β _ v hv had Y _ _ m ε hcov E _ _ c k hc hi x y b hx hy heq
  let W := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v b)
  obtain ⟨hW, hsep⟩ := native_disc_marking_separate 𝒜 i v hv had b
  obtain ⟨alg, e, hinj, he⟩ := hcov W hW
  let X : {v : Y // m v ∈ W} := ⟨x, hx⟩
  let Y' : {v : Y // m v ∈ W} := ⟨y, hy⟩
  suffices h : e X = e Y' from congrArg Subtype.val (hinj h)
  have hh : (e X).toRingHom = (e Y').toRingHom := by
    apply hsep
    · intro a
      obtain ⟨z, hz⟩ := native_disc_iso_marking_base 𝒜 i v hv m ε c k hc hi a
      exact ((he X _).trans (hz b W le_rfl x hx)).trans
        ((he Y' _).trans (hz b W le_rfl y hy)).symm
    intro l
    have h₁ := native_disc_marking_locus 𝒜 i (hv b) (hv l) W le_rfl (m x) hx (ε x)
    have h₂ := native_disc_marking_locus 𝒜 i (hv b) (hv l) W le_rfl (m y) hy (ε y)
    exact ((he X _).trans h₁).trans ((heq l).trans ((he Y' _).trans h₂).symm)
  exact AlgHom.ext fun z => DFunLike.congr_fun hh z

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_separate))

end DifferentialGeometry.PDE.RicciFlow
end
