/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRetract
import OriginalDiscMarkingSlicesSources

/-! # Resolution charts from arbitrary accessible pivots -/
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

/-- For the resolution projector recover the given chart coordinates
by a local holomorphic map on the full ambient space of each column. -/
def nativeDiscIsoMarkingRetractContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] (i : M ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (_had : Algebra.adjoin (𝒜 0) (Set.range v) = ⊤)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
    (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (o : Y → β),
    Continuous m →
    (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
    (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) z (o p)) →
    let Z := fun p z l => nativeDiscPatchEval 𝒜 i (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) (v (o p))
      (Away.isLocalizationElem (hv (o p)) (hv l)) z
    (∀ p, ∀ z ∈ U p, ∃ (V : M.Opens) (hV : m ((c p).symm z) ∈ V)
      (d : ℕ) (u : Fin d → Γ(M, V)) (F : (Fin d → ℂ) → E),
      let t := fun y => (c p).symm y
      let ξ := fun y (hy : m (t y) ∈ V) l =>
        ε (t y) (M.presheaf.germ V (m (t y)) hy (u l))
      DifferentiableAt ℂ F (ξ z hV) ∧
        ∀ᶠ y in 𝓝 z, ∀ hy : m (t y) ∈ V, F (ξ y hy) = y) →
    ∀ F : Y → β → β → ℂ,
      (∀ p, ∀ z ∈ U p, F ((c p).symm z) = nativeDiscProjector (Z p z)) →
      ∀ (p : Y) (l : β), F p l l ≠ 0 →
        let u := fun y j => F y j l / F y l l
        ∃ r : (β → ℂ) → E, ContDiffAt ℂ 2 r (u p) ∧ ∀ᶠ y in 𝓝 p, r (u y) = c p y

/-- Apply the analytic inverse to the ratios supplied by the
resolution chart. No pivot change is needed in the manifold atlas. -/
theorem native_disc_iso_marking_retract : nativeDiscIsoMarkingRetractContract 𝒜 := by
  intro M _ i _ β _ _ v hv had Y _ _ _ _ m ε _ E _ _ _ c U o hm hu hR
    Z hξ G hG p l hl u
  let ψ := fun a z (j : {j : β // j ≠ o a}) => Z a z j
  obtain ⟨hp, hopen, hsub, hz⟩ := hu p
  let x := c p p
  have hi := hm.continuousAt.comp ((c p).continuousAt_symm (hsub hz))
  obtain ⟨V, hV, d, t, F, hdF, htF⟩ := hξ p x hz
  have hiso : ∃ W : M.Opens, (𝟙 M) (m ((c p).symm x)) ∈ W ∧ IsIso ((𝟙 M) ∣_ W) :=
    ⟨⊤, by simp, by rw [morphismRestrict_id]; exact IsIso.id _⟩
  have hR' : nativeDiscRegularPatch 𝒜 (𝟙 M ≫ i) v hv (m ∘ (c p).symm)
      (fun z => ε ((c p).symm z)) x (o p) := by
    rw [Category.id_comp]
    exact hR p x hz
  have hder : Function.Injective (fderiv ℂ (ψ p) x) := by
    simpa only [Category.id_comp] using (native_disc_source_inverse 𝒜 (𝟙 M) i v hv had
      (m ∘ (c p).symm) (fun z => ε ((c p).symm z)) x (o p) hi hiso hR'
      V hV d t F hdF htF).2
  have hψ : ContDiffAt ℂ 2 (ψ p) x :=
    contDiffAt_pi.mpr fun l => ((hR p x hz).2.2 l).of_le (by simp)
  have hZ := native_disc_regular_lifts 𝒜 i v hv (m ∘ (c p).symm)
    (fun y => ε ((c p).symm y)) (U p) (o p) hopen (hR p)
  have ho : ∀ᶠ y in 𝓝 x, Z p y (o p) = 1 := by
    filter_upwards [hopen.mem_nhds hz] with y hy
    exact hZ.2.1 y hy
  have h₀ : G p = nativeDiscProjector (Z p x) := by
    have h₁ := hG p _ hz
    rwa [(c p).left_inv hp] at h₁
  have hne : Z p x l ≠ 0 := by
    rw [h₀] at hl
    exact ((native_disc_projector _ (o p) (ho.self_of_nhds.trans_ne one_ne_zero)).2.2.1 l).mp hl
  obtain ⟨r, hr, he⟩ := native_disc_marking_retract (Z p) x (o p) l ho hne hψ hder
    (fun j => ((hR p x hz).2.2 j).continuousAt)
  refine ⟨r, ?_, ?_⟩
  · unfold u
    rw [h₀]
    exact hr
  have hcp := (c p).continuousAt hp
  filter_upwards [(c p).open_source.mem_nhds hp, hcp.eventually he,
    hcp.preimage_mem_nhds (hopen.mem_nhds hz)] with y hy hr' hz'
  have hy' := hG p (c p y) hz'
  rw [(c p).left_inv hy] at hy'
  unfold u
  rw [hy']
  exact hr'

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_retract))

end DifferentialGeometry.PDE.RicciFlow
end
