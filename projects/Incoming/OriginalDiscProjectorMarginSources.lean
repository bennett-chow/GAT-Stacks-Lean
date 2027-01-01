/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjectorMargin
import OriginalDiscProjectorSources

/-! # One uniform projective differential estimate on the resolution -/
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

/-- A uniform bound for the very matrix recovering the given
affine ratios. Strict positivity is on the target charts only. -/
def nativeDiscIsoProjectorMarginContract : Prop :=
  ∀ {M : Scheme.{0}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (o : Y → β),
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
    (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) z (o p)) →
    let Z := fun p z l => nativeDiscPatchEval 𝒜 i (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) (v (o p))
      (Away.isLocalizationElem (hv (o p)) (hv l)) z
    let ψ := fun p z (l : {l : β // l ≠ o p}) => Z p z l
    ∀ (P : ∀ p, ({l : β // l ≠ o p} → ℂ) → ℝ),
    (∀ p, ∀ z ∈ U p, ContDiffAt ℝ 2 (P p) (ψ p z)) →
    (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
    ∃ F : Y → β → β → ℂ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, β → β → ℂ) ∞ F ∧
      (∀ p, ∀ z ∈ U p, F ((c p).symm z) = nativeDiscProjector (Z p z)) ∧
      (∀ y b, (F y b b ≠ 0 ↔ i (m y) ∈ Proj.basicOpen 𝒜 (v b)) ∧
        ∀ h : i (m y) ∈ Proj.basicOpen 𝒜 (v b), ∀ j,
          F y j b / F y b b = nativeDiscProjValue 𝒜 i (m y) (ε y) (hv b) h (hv j)) ∧
      ∃ (j : Y → Y) (r : ℝ), (range j).Finite ∧ 0 < r ∧
        ∀ x, x ∈ (c (j x)).source ∧ c (j x) x ∈ U (j x) ∧
          ∀ w, let z := c (j x) x
            r * ‖fderiv ℝ (F ∘ (c (j x)).symm) z w‖ ^ 2 ≤
              nativeDiscLevi (P (j x) ∘ ψ (j x)) z w

/-- Cover the compact carrier before restricting to the moving
regular locus. The coefficient is independent of the source point. -/
theorem native_disc_iso_projector_margin : nativeDiscIsoProjectorMarginContract 𝒜 := by
  intro M i β _ _ v hv Y _ _ m ε _ E _ _ _ _ _ c U o hc hu hR Z ψ P hp hpa
  obtain ⟨F, ⟨hF, he, hratio⟩, _⟩ :=
    native_disc_iso_projector 𝒜 i v hv m ε c U o hc hu hR
  let D := fun p (y : β → ℂ) (l : {l : β // l ≠ o p}) => y l
  have hcoord (p) (z) (hz : z ∈ U p) :=
    native_disc_affine_coordinates (o p) (P p) (Z p z) (hp p z hz)
  have hl (p : Y) := native_disc_regular_lifts 𝒜 i v hv (m ∘ (c p).symm)
    (fun y => ε ((c p).symm y)) (U p) (o p) (hu p).2.1 (hR p)
  choose V b ho hx hsub hb hle using fun p =>
    native_disc_projector_margin (Z p) (o p) (P p ∘ D p) (U p) (c p p)
      (hu p).2.1 (hu p).2.2.2 (hl p).1 (hl p).2.1 (fun z hz => (hcoord p z hz).1)
      ((hcoord p _ (hu p).2.2.2).2 (hpa p))
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨J, K, hk, hf⟩ := native_disc_cores c V fun p => ⟨(hu p).1, ho p, hx p⟩
  choose j hj hm using hf
  have hfin : (range j).Finite := J.finite_toSet.subset (range_subset_iff.mpr hj)
  obtain ⟨r, hr, hrb⟩ := (hfin.image b).isCompact.exists_forall_le' continuousOn_id
    (a := (0 : ℝ)) (by rintro _ ⟨p, _, rfl⟩; exact hb p)
  refine ⟨F, hF, he, hratio, j, r, hfin, hr, fun x => ?_⟩
  have hz := (hk _).2 (hm x).2
  refine ⟨(hm x).1, hsub _ hz, ?_⟩
  intro w z
  have heq : F ∘ (c (j x)).symm =ᶠ[𝓝 z] nativeDiscProjector ∘ Z (j x) :=
    ((ho _).eventually_mem hz).mono fun y hy => he _ _ (hsub _ hy)
  rw [heq.fderiv_eq]
  exact hle _ r ⟨hr, hrb _ (mem_image_of_mem b (mem_range_self x))⟩ z hz w

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_projector_margin))

end DifferentialGeometry.PDE.RicciFlow
end
