/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingInverse
import OriginalDiscMarkingColumnSources

/-! # Inverse bounds in resolution coordinates -/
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

/-- Apply the inverse estimate to the supplied closed embedding
of the resolution itself, including points over the exceptional set. -/
def nativeDiscIsoMarkingInverseContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] (i : M ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (_had : Algebra.adjoin (𝒜 0) (Set.range v) = ⊤)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
    (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y)
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (o : Y → β),
    Continuous m →
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
    (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) z (o p)) →
    let Z := fun p z l => nativeDiscPatchEval 𝒜 i (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) (v (o p))
      (Away.isLocalizationElem (hv (o p)) (hv l)) z
    let ψ := fun p z (l : {l : β // l ≠ o p}) => Z p z l
    (∀ p, ∀ z ∈ U p, ∃ (V : M.Opens) (hV : m ((c p).symm z) ∈ V)
      (d : ℕ) (u : Fin d → Γ(M, V)) (F : (Fin d → ℂ) → E),
      let t := fun y => (c p).symm y
      let ξ := fun y (hy : m (t y) ∈ V) l =>
        ε (t y) (M.presheaf.germ V (m (t y)) hy (u l))
      DifferentiableAt ℂ F (ξ z hV) ∧
        ∀ᶠ y in 𝓝 z, ∀ hy : m (t y) ∈ V, F (ξ y hy) = y) →
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    ∀ p, ∃ V ∈ 𝓝 p, V ⊆ (c p).source ∧ MapsTo (c p) V (U p) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ C * dist (ψ p (c p x)) (ψ p (c p y))

/-- Use the identity of the resolution as the isomorphism in
the source-coordinate inverse theorem. -/
theorem native_disc_iso_marking_inverse : nativeDiscIsoMarkingInverseContract 𝒜 := by
  intro M _ i _ β _ _ v hv had Y _ _ _ _ m ε _ E _ _ _ _ _ h c U o hm hc hu hR
    Z ψ hξ _ p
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
  have hψ : ContDiffAt ℂ 1 (ψ p) x :=
    contDiffAt_pi.mpr fun l => ((hR p x hz).2.2 l).of_le (by simp)
  obtain ⟨W, hW, C, hC, he⟩ := native_disc_marking_inverse h (c p) p (ψ p) (hc p) hp hψ hder
  refine ⟨W ∩ ((c p).source ∩ c p ⁻¹' U p), inter_mem hW (inter_mem
    ((c p).open_source.mem_nhds hp) (((c p).continuousAt hp).preimage_mem_nhds
      (hopen.mem_nhds hz))), fun _ hx => hx.2.1, fun _ hx => hx.2.2, C, hC, ?_⟩
  exact fun a ha b hb => he a ha.1 b hb.1

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_inverse))

end DifferentialGeometry.PDE.RicciFlow
end
