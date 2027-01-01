/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSlices
import OriginalDiscMarkingTargetSources

/-! # Algebraic fiber patches in fixed source coordinates -/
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

/-- Every closed scheme locus on the resolution has an algebraic
image in the actual affine ratios, in the same arity at each pivot. -/
def nativeDiscIsoMarkingSlicesContract : Prop :=
  ∀ {M : Scheme.{0}} (i : M ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] (v : β → A) (hv : ∀ k, v k ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
    (∀ W : M.Opens, IsAffineOpen W →
      ∃ _ : Algebra ℂ Γ(M, W), ∃ e : {v : Y // m v ∈ W} → Γ(M, W) →ₐ[ℂ] ℂ,
        Function.Surjective e ∧
        ∀ v s, e v s = ε v.val (M.presheaf.germ W (m v.val) v.property s)) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (c : Y → OpenPartialHomeomorph Y E) (k : Y → β),
      (∀ p, p ∈ (c p).source) →
      (∀ p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
        (fun z => ε ((c p).symm z)) (c p p) (k p)) →
      ∀ F : Y → β → β → ℂ,
        (∀ y l, (F y l l ≠ 0 ↔ i (m y) ∈ Proj.basicOpen 𝒜 (v l)) ∧
          ∀ h : i (m y) ∈ Proj.basicOpen 𝒜 (v l), ∀ j,
            F y j l / F y l l = nativeDiscProjValue 𝒜 i (m y) (ε y) (hv l) h (hv j)) →
        ∀ (T : Set M), IsClosed T →
        ∀ l, let Z := {y | m y ∈ T ∧ F y l l ≠ 0}
             let X := (fun y j => F y j l / F y l l) '' Z
             X = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ X)

/-- Apply the two-pivot generation theorem on the diagonal.
The closed set on the spectrum is pulled back from the given resolution. -/
theorem native_disc_iso_marking_slices : nativeDiscIsoMarkingSlicesContract 𝒜 := by
  intro M i _ β _ v hv had Y _ _ m ε _ hcov E _ _ c k hc hi F hr T ht l Z X
  let U := Proj.basicOpen 𝒜 (v l)
  let W := i ⁻¹ᵁ U ⊓ i ⁻¹ᵁ U
  let r := Proj.awayToSection 𝒜 (v l) ≫ i.appLE U W inf_le_left
  let t := fun j => r (Away.isLocalizationElem (hv l) (hv j))
  obtain ⟨hW, hgen⟩ := native_disc_iso_marking_span 𝒜 𝒜 v hv v hv had had i i l l
  obtain ⟨alg, e, hs, he⟩ := hcov W hW
  let A := {y : Y // m y ∈ W}
  have hg (B : Subring Γ(M, W)) (hb : ∀ a, (∃ z : ℂ, ∀ y, e y a = z) → a ∈ B)
      (h : ∀ j, t j ∈ B) : ∀ a, a ∈ B := by
    have ha (a : 𝒜 0) : r (algebraMap (𝒜 0) (Away 𝒜 (v l)) a) ∈ B := by
      obtain ⟨z, hz⟩ := native_disc_iso_marking_base 𝒜 i v hv m ε c k hc hi a
      exact hb _ ⟨z, fun y => (he y _).trans (hz l W inf_le_left y.val y.property)⟩
    exact hgen B ha ha h h
  obtain ⟨S, hS⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp
    (ht.preimage hW.fromSpec.continuous)
  have hmem (y : A) : m y.val ∈ T ↔ ∀ s ∈ S, e y s = 0 := by
    let a : W := ⟨m y.val, y.property⟩
    have hk (s : Γ(M, W)) : s ∈ (hW.primeIdealOf a).asIdeal ↔ e y s = 0 := by
      apply not_iff_not.mp
      rw [he, ← ne_eq, ← isUnit_iff_ne_zero, isUnit_map_iff,
        ← M.mem_basicOpen _ _ y.property]
      exact ((native_disc_scheme_graph (𝟙 M)).1 W hW a s).symm
    change a.val ∈ T ↔ _
    rw [← hW.fromSpec_primeIdealOf a]
    change hW.primeIdealOf a ∈ (hW.fromSpec ⁻¹' T : Set (PrimeSpectrum Γ(M, W))) ↔ _
    refine (Set.ext_iff.mp hS (hW.primeIdealOf a)).trans ?_
    refine (PrimeSpectrum.mem_zeroLocus (hW.primeIdealOf a) S).trans ?_
    exact ⟨fun h s hs => (hk s).mp (h hs), fun h s hs => (hk s).mpr (h s hs)⟩
  have heq (y : A) : (fun j => e y (t j)) = fun j => F y.val j l / F y.val l l := by
    funext j
    exact ((he y _).trans (native_disc_marking_locus 𝒜 i (hv l) (hv j)
      W inf_le_left (m y.val) y.property (ε y.val))).trans
        ((hr y.val l).2 y.property.1 j).symm
  have hX : X = (fun y j => e y (t j)) '' {y | ∀ s ∈ S, e y s = 0} := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hfy⟩, rfl⟩
      have hu := (hr y l).1.mp hfy
      let a : A := ⟨y, hu, hu⟩
      exact ⟨a, (hmem a).mp hy, heq a⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨y.val, ⟨(hmem y).mpr hy, (hr y.val l).1.mpr y.property.1⟩, (heq y).symm⟩
  rw [hX]
  exact native_disc_marking_slices e t hs hg S

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_slices))

end DifferentialGeometry.PDE.RicciFlow
end
