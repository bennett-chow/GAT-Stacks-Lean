/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockAtlas
import OriginalDiscClockWeightSources

/-! # Construct the clock poles on the isomorphism locus -/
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

/-- The source potential in the given affine coordinates
supplies the initial comparison. The terminal sign is weak. -/
def nativeDiscIsoPoleContract : Prop :=
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (_hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
      (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (_j : M ⟶ Proj ℬ),
    ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (Ω : TopologicalSpace.Opens Y), nativeDiscLocalValues m ε →
      (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O)) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (hn : Nonempty Ω) (B₀ χ : Form E Ω 2) (T : ℝ),
      (∀ x, ∀ u : TangentSpace 𝓘(ℝ, E) x, let e := ![u, J x u]
        0 ≤ B₀ x e + T * χ x e) →
      ∀ (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E)
        (a : Y → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 (p₀ ≫ i) v hv (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (a p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      let ψ := fun p => D p ∘ Z p
      (∀ p, ∀ z ∈ U p, ContDiffAt ℝ 2 (P p) (ψ p z)) →
      (∀ p, ∀ w, w ≠ 0 → 0 < nativeDiscLevi (P p) (ψ p (c p p)) w) →
      let S := fun p => (c p).subtypeRestr hn
      (∀ p, ∀ z ∈ U p ∩ (S p).target, ∀ w,
        let x := (S p).symm z
        let u := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S p).symm z w
        nativeDiscLevi (P p ∘ ψ p) z w = B₀ x ![u, J x u]) →
      ∃ (q : Y → ℝ) (κ : ℝ), Continuous q ∧ 0 < κ ∧ (∀ y, y ∈ Ω ↔ 0 < q y) ∧
        ∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮𝓘(ℝ, E), Ω; ℝ⟯,
          (∀ x, L x = (1 - r / T) * (κ * Real.log (q x))) ∧
          (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧ (∀ x, L x ≤ 0) ∧
          ∀ x, ∀ u : TangentSpace 𝓘(ℝ, E) x, let e := ![u, J x u]
            0 ≤ B₀ x e + r * χ x e + manifoldDdc J L L.contMDiff x e

/-- Use the common projective coefficient on the original chart
refinement and restrict a single weight to the isomorphism locus. -/
theorem native_disc_iso_pole : nativeDiscIsoPoleContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ _ v hv w hw ha hb M X _ p₀ i _ j Y _ _ m ε _ Ω hm hΩ
    E _ _ _ _ _ hn B₀ χ T hend c U a P hc hu hZ Z D ψ hp hpa S hmatch
  have hd (p r : Y) (x : Y) (hx : x ∈ (c p).source) (hr : x ∈ (c r).source) :
      DifferentiableAt ℂ (c r ∘ (c p).symm) (c p x) := by
    have hxr : (c p).symm (c p x) ∈ (c r).source := by rwa [(c p).left_inv hx]
    have h := (contMDiffAt_of_mem_maximalAtlas (hc r) hxr).comp (c p x)
      (contMDiffAt_symm_of_mem_maximalAtlas (hc p) ((c p).map_source hx))
    exact (contMDiffAt_iff_contDiffAt.mp h).differentiableAt (by simp)
  have hcoord (p) (z) (hz : z ∈ U p) :=
    native_disc_affine_coordinates (a p) (P p) (Z p z) (hp p z hz)
  let Q := fun p => P p ∘ ψ p
  obtain ⟨b, V, c₀, _, hc₀, hs⟩ :=
    native_disc_original_ambient 𝒜 (p₀ ≫ i) v hv m ε c U a (fun p => P p ∘ D p) Q hu hd hZ
      (fun p z hz => ⟨(hcoord p z hz).1, fun _ => rfl⟩)
      (fun p => (hcoord p _ (hu p).2.2.2).2 (hpa p))
  obtain ⟨q, hq, he, hl⟩ :=
    native_disc_iso_weight 𝒜 ℬ v hv w hw ha hb p₀ i j m ε hm (E := E)
  obtain ⟨κ, hk, hcomp, hneg, hloc⟩ := hl c₀ hc₀
  let l := fun y => κ * Real.log (q y)
  have ho (y) : y ∈ Ω ↔ 0 < q y := (hΩ y).trans (he y).2.symm
  refine ⟨q, κ, hq, hk, ho, native_disc_restricted_pole Ω B₀ hn χ T q l ho hcomp
    (fun x => hneg x ((ho x).mp x.property)) hend ?_⟩
  let t := fun p z => ∑ k, ‖Z p z k‖ ^ 2
  refine native_disc_clock_atlas Ω B₀ hn c U Q t q l c₀ ho hc ?_ hmatch ?_
  · intro x
    obtain ⟨hx, _, hsub, hz, hle⟩ := hs x
    exact ⟨b x, hx, hsub hz, hle _ hz⟩
  intro p z hz hpos
  exact hloc (c p).symm z (a p) hpos (hZ p z hz)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_iso_pole))

end DifferentialGeometry.PDE.RicciFlow
end
