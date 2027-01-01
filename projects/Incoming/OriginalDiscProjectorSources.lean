/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjector
import OriginalDiscOpenTransportSources

/-! # Smooth marking observables from the given projective evaluations -/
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

/-- Realize the projective marking by one smooth matrix on the
given manifold. The entries recover the original degree-one germs. -/
def nativeDiscIsoProjectorContract : Prop :=
  ∀ {M : Scheme.{0}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    {Y : Type*} [TopologicalSpace Y] (m : Y → M)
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
    ∃! F : Y → β → β → ℂ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, β → β → ℂ) ∞ F ∧
      (∀ p, ∀ z ∈ U p, F ((c p).symm z) = nativeDiscProjector (Z p z)) ∧
      ∀ y b, (F y b b ≠ 0 ↔ i (m y) ∈ Proj.basicOpen 𝒜 (v b)) ∧
        ∀ h : i (m y) ∈ Proj.basicOpen 𝒜 (v b), ∀ j,
          F y j b / F y b b = nativeDiscProjValue 𝒜 i (m y) (ε y) (hv b) h (hv j)

/-- The lift at the point and the lift on any indicated patch differ
only by a nonzero transition scalar. -/
theorem native_disc_iso_projector : nativeDiscIsoProjectorContract 𝒜 := by
  intro M i β _ v hv Y _ m ε _ E _ _ _ _ _ c U o hc hu hR Z
  have hl (p : Y) := native_disc_regular_lifts 𝒜 i v hv (m ∘ (c p).symm)
    (fun y => ε ((c p).symm y)) (U p) (o p) (hu p).2.1 (hR p)
  let z := fun p => Z p (c p p)
  have hn (p) : z p (o p) ≠ 0 := by
    exact ((hl p).2.1 _ (hu p).2.2.2).trans_ne one_ne_zero
  have he (p b) :
      (z p b ≠ 0 ↔ i (m p) ∈ Proj.basicOpen 𝒜 (v b)) ∧
      ∀ h : i (m p) ∈ Proj.basicOpen 𝒜 (v b), ∀ j,
        z p j = z p b * nativeDiscProjValue 𝒜 i (m p) (ε p) (hv b) h (hv j) := by
    have hd := (hl p).2.2 (c p p) (hu p).2.2.2 b
    dsimp only [Function.comp_apply] at hd
    rw [(c p).left_inv (hu p).1] at hd
    exact hd
  let F := fun p => nativeDiscProjector (z p)
  have heq (p) (u) (h : u ∈ U p) : F ((c p).symm u) = nativeDiscProjector (Z p u) := by
    let y := (c p).symm u
    have hu' : i (m y) ∈ Proj.basicOpen 𝒜 (v (o p)) := (hR p u h).1.self_of_nhds
    have hne := ((he y (o p)).1).mpr hu'
    have hval : z y = z y (o p) • Z p u := by
      funext j
      rw [(he y (o p)).2 hu']
      have hj := (hl p).2.2 u h (o p) |>.2 hu' j
      have hj' : Z p u j = Z p u (o p) *
          nativeDiscProjValue 𝒜 i (m y) (ε y) (hv (o p)) hu' (hv j) := hj
      rw [show Z p u (o p) = 1 from (hl p).2.1 u h, one_mul] at hj'
      rw [Pi.smul_apply, smul_eq_mul, hj']
    have h₁ : Z p u (o p) ≠ 0 := ((hl p).2.1 u h).trans_ne one_ne_zero
    change nativeDiscProjector (z y) = _
    rw [hval]
    exact (native_disc_projector _ _ h₁).2.1 _ hne
  refine ⟨F, ⟨?_, heq, ?_⟩, ?_⟩
  · intro p
    have hZ : ContDiffAt ℝ ∞ (Z p) (c p p) :=
      ((hl p).1 _ (hu p).2.2.2).contDiffAt.restrict_scalars ℝ
    have hF := ((native_disc_projector _ _ (hn p)).1.comp (c p p) hZ).contMDiffAt
    have hd := contMDiffAt_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real (hc p))
      (hu p).1
    apply (hF.comp p hd).congr_of_eventuallyEq
    filter_upwards [(c p).open_source.mem_nhds (hu p).1,
      hd.continuousAt ((hu p).2.1.mem_nhds (hu p).2.2.2)] with y hy hy'
    simpa only [Function.comp_apply, (c p).left_inv hy] using heq p (c p y) hy'
  · intro y b
    have hh := (native_disc_projector _ _ (hn y)).2.2.1 b
    refine ⟨hh.trans (he y b).1, fun h j => ?_⟩
    have hb := (he y b).1.mpr h
    unfold F
    rw [(native_disc_projector _ _ hb).2.2.2 j, (he y b).2 h j, mul_div_cancel_left₀ _ hb]
  · intro G hG
    funext y
    simpa only [F, z, (c y).left_inv (hu y).1] using hG.2.1 y (c y y) (hu y).2.2.2

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_projector))

end DifferentialGeometry.PDE.RicciFlow
end
