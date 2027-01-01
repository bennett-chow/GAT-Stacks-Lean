/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingBase
import OriginalDiscMarkingSpanSources

/-! # One scalar on every projective chart -/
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

/-- The regular patch condition at each center forces the
same evaluated scalar on every smaller chart, with no condition
on the abstract degree-zero ring. -/
def nativeDiscIsoMarkingBaseContract : Prop :=
  ∀ {M : Scheme.{0}} (i : M ⟶ Proj 𝒜) {β : Type*}
    (v : β → A) (hv : ∀ k, v k ∈ 𝒜 1)
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : Y → OpenPartialHomeomorph Y E) (k : Y → β),
    (∀ p, p ∈ (c p).source) →
    (∀ p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
      (fun z => ε ((c p).symm z)) (c p p) (k p)) →
    ∀ a : 𝒜 0, ∃ z : ℂ, ∀ (b : β) (W : M.Opens) (h : W ≤ i ⁻¹ᵁ Proj.basicOpen 𝒜 (v b))
      (y : Y) (hy : m y ∈ W),
      let r := Proj.awayToSection 𝒜 (v b) ≫ i.appLE (Proj.basicOpen 𝒜 (v b)) W h
      ε y (M.presheaf.germ W (m y) hy (r (algebraMap (𝒜 0) (Away 𝒜 (v b)) a))) = z

/-- Compare every affine value to the same global germ. Each
regular chart makes that germ locally constant at its center. -/
theorem native_disc_iso_marking_base : nativeDiscIsoMarkingBaseContract 𝒜 := by
  intro M i β v hv Y _ _ m ε E _ _ c k hc hR a
  obtain ⟨u, hu⟩ := native_disc_marking_base 𝒜 i a
  let F := fun y => ε y (M.presheaf.germ ⊤ (m y) (by simp) u)
  have hval (b : β) (W : M.Opens) (h : W ≤ i ⁻¹ᵁ Proj.basicOpen 𝒜 (v b)) (y : Y)
      (hy : m y ∈ W) :
      ε y (M.presheaf.germ W (m y) hy ((Proj.awayToSection 𝒜 (v b) ≫
        i.appLE (Proj.basicOpen 𝒜 (v b)) W h) (algebraMap (𝒜 0) (Away 𝒜 (v b)) a))) =
      F y := by
    rw [hu _ (hv b) W h, M.presheaf.germ_res_apply]
  have hconst : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro p
    let b := k p
    let T := nativeDiscPatchEval 𝒜 i (m ∘ (c p).symm) (fun z => ε ((c p).symm z))
      (v b) (algebraMap (𝒜 0) (Away 𝒜 (v b)) a)
    have heq (x : E) (hx : i (m ((c p).symm x)) ∈ Proj.basicOpen 𝒜 (v b)) :
        T x = F ((c p).symm x) := by
      have hh := hval b _ le_rfl ((c p).symm x) hx
      rw [CommRingCat.comp_apply, ← i.app_eq_appLE] at hh
      unfold T nativeDiscPatchEval
      have hx' : i ((m ∘ (c p).symm) x) ∈ Proj.basicOpen 𝒜 (v b) := hx
      rw [dite_eq_left hx']
      exact hh
    have h₀ : T (c p p) = F p := by
      rw [heq _ (hR p).1.self_of_nhds, (c p).left_inv (hc p)]
    have hp := (c p).continuousAt (hc p)
    filter_upwards [(c p).open_source.mem_nhds (hc p), hp.eventually (hR p).1,
      hp.eventually ((hR p).2.1 a)] with y hy h₁ h₂
    exact ((congrArg F ((c p).left_inv hy)).symm.trans (heq (c p y) h₁).symm).trans
      (h₂.trans h₀)
  cases isEmpty_or_nonempty Y with
  | inl h => exact ⟨0, fun _ _ _ y => isEmptyElim y⟩
  | inr h =>
    obtain ⟨p⟩ := h
    exact ⟨F p, fun b W h y hy =>
      (hval b W h y hy).trans (hconst.apply_eq_of_preconnectedSpace y p)⟩

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_base))

end DifferentialGeometry.PDE.RicciFlow
end
