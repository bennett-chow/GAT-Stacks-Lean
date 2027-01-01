/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFibers
import OriginalDiscMarkingCharactersSources

/-! # Identifying the fibers of the normalized marking -/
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

/-- The normalized marking has exactly the same fibers as
the composite morphism on the supplied complex points. -/
def nativeDiscIsoMarkingFibersContract : Prop :=
  ∀ {M X : Scheme.{0}} (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ k, v k ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (b : ℂ →+* Γ(X, ⊤)),
    (∀ y a, ε y (M.presheaf.germ (p ⁻¹ᵁ ⊤) (m y) (by simp) (p.app ⊤ (b a))) = a) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (c : Y → OpenPartialHomeomorph Y E) (k : Y → β),
      (∀ a, a ∈ (c a).source) →
      (∀ a, nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ (c a).symm)
        (fun z => ε ((c a).symm z)) (c a a) (k a)) →
      ∀ F : Y → β → β → ℂ,
        (∀ y l, (F y l l ≠ 0 ↔ (p ≫ i) (m y) ∈ Proj.basicOpen 𝒜 (v l)) ∧
          ∀ h : (p ≫ i) (m y) ∈ Proj.basicOpen 𝒜 (v l), ∀ j,
            F y j l / F y l l = nativeDiscProjValue 𝒜 (p ≫ i) (m y) (ε y) (hv l) h (hv j)) →
        (∀ y l, F y l l ≠ 0 → nativeDiscProjector (fun j => F y j l / F y l l) = F y) →
        ∀ x y, F x = F y ↔ p (m x) = p (m y)

/-- Use affine characters only on the target. Equal ratios recover
the target point, and the column normalization gives the converse. -/
theorem native_disc_iso_marking_fibers : nativeDiscIsoMarkingFibersContract 𝒜 := by
  intro M X p i _ β _ _ v hv had Y _ _ m ε _ b hb E _ _ c k hc hi F hr hn x y
  let l := k x
  let U := Proj.basicOpen 𝒜 (v l)
  let V := i ⁻¹ᵁ U
  have hx : p (m x) ∈ V := by
    change (p ≫ i) (m x) ∈ Proj.basicOpen 𝒜 (v (k x))
    simpa only [Function.comp_apply, (c x).left_inv (hc x)] using (hi x).1.self_of_nhds
  have fx := (hr x l).1.mpr hx
  obtain ⟨hV, hsep⟩ := native_disc_marking_separate 𝒜 i v hv had l
  let e (z : Y) (hz : p (m z) ∈ V) :=
    ((ε z).comp (M.presheaf.germ (p ⁻¹ᵁ V) (m z) hz).hom).comp (p.app V).hom
  let r := Proj.awayToSection 𝒜 (v l) ≫ i.appLE U V le_rfl
  have he (z : Y) (hz : p (m z) ∈ V) (s : Away 𝒜 (v l)) :
      e z hz (r s) = ε z (M.presheaf.germ (p ⁻¹ᵁ V) (m z) hz
        ((p ≫ i).app U (Proj.awayToSection 𝒜 (v l) s))) := by
    unfold r V
    rw [← i.app_eq_appLE]
    rfl
  have hratio (z : Y) (hz : p (m z) ∈ V) (j : β) :
      e z hz (r (Away.isLocalizationElem (hv l) (hv j))) = F z j l / F z l l :=
    (he z hz _).trans ((hr z l).2 hz j).symm
  constructor
  · intro eq
    have hy := (hr y l).1.mp (eq ▸ fx)
    have heq : e x hx = e y hy := by
      apply hsep
      · intro a
        obtain ⟨u, hu⟩ := native_disc_iso_marking_base 𝒜 (p ≫ i) v hv m ε c k hc hi a
        have ha (z : Y) (hz : p (m z) ∈ V) :
            e z hz (r (algebraMap (𝒜 0) (Away 𝒜 (v l)) a)) = u := by
          rw [he]
          have ht := hu l _ le_rfl z hz
          dsimp only at ht
          rw [CommRingCat.comp_apply, ← Scheme.Hom.app_eq_appLE] at ht
          exact ht
        exact (ha x hx).trans (ha y hy).symm
      intro j
      exact (hratio x hx j).trans ((by rw [eq] : F x j l / F x l l = F y j l / F y l l).trans
        (hratio y hy j).symm)
    exact (native_disc_marking_fibers p m ε b hb V hV x y hx hy).mpr
      (fun s => DFunLike.congr_fun heq s)
  intro eq
  have hy : p (m y) ∈ V := eq ▸ hx
  have hh := (native_disc_marking_fibers p m ε b hb V hV x y hx hy).mp eq
  have heq : e x hx = e y hy := RingHom.ext hh
  refine (hn x l fx).symm.trans (Eq.trans ?_ (hn y l ((hr y l).1.mpr hy)))
  apply congrArg nativeDiscProjector
  funext j
  rw [← hratio x hx, ← hratio y hy, heq]

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_fibers))

end DifferentialGeometry.PDE.RicciFlow
end
