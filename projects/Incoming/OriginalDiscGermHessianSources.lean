/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGermHessian
import OriginalDiscSectionLeviSources

/-! # An intrinsic heat logarithm on the original resolution locus -/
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

/-- The same auxiliary open works for every physical metric on
the original isomorphism locus. The Hessian in the regular-level
criterion is the actual projective Levi form in each source chart. -/
def nativeDiscHeatLogContract : Prop :=
  ∀ {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
  ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (m : Y → M)
    (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
    nativeDiscLocalValues m ε →
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] (Ω : TopologicalSpace.Opens Y)
    (hn : Nonempty Ω) [SigmaCompactSpace Ω],
    (∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p (m y) ∈ O ∧ IsIso (p ∣_ O)) →
  ∀ (h : SmoothRiemannianMetric 𝓘(ℝ, E) Ω)
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (a : Y → β),
    (∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ x, x ∈ (c x).source ∧ IsOpen (U x) ∧ U x ⊆ (c x).target ∧ c x x ∈ U x) →
    (∀ x, ∀ z ∈ U x, nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ (c x).symm)
      (fun y => ε ((c x).symm y)) z (a x)) →
    let S := fun x => (c x).subtypeRestr hn
    ∃ (W : TopologicalSpace.Opens Ω) (L : Ω → ℝ),
      nativeProperLog (E := E) W L ∧
      (∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω h, x ∈ W) ∧
      ∀ g : SmoothRiemannianMetric 𝓘(ℝ, E) Ω,
        (∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) Ω g, x ∈ W) ∧
        (CanonicalKahlerPotential.IsKahler g →
          (∀ x ∈ W, ∀ u, 0 ≤ hermitianHessian g L x u u) ∧
          ∀ x, ∀ z ∈ U x ∩ (S x).target, (S x).symm z ∈ W →
            let Z := nativeDiscPatchEval 𝒜 (p ≫ i) (m ∘ (c x).symm)
              (fun y => ε ((c x).symm y)) (v (a x))
            let t := fun y => ∑ k, ‖Z (Away.isLocalizationElem (hv (a x)) (hv k)) y‖ ^ 2
            ∀ w, let u := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (S x).symm z w
              hermitianHessian g L ((S x).symm z) u u = nativeDiscLevi (Real.log ∘ t) z w)

open private restricted_atlas from OriginalDiscPullbackMetricSources

/-- Restrict a single logarithm to the isomorphism locus, then
compare every volume with the fixed reference volume. -/
theorem native_disc_heat_log : nativeDiscHeatLogContract 𝒜 := by
  intro M X _ p i _ β _ v hv ha Y _ _ _ m ε _ hm E _ _ _ _ _ Ω hn _ ho h c U a hc hu hr S
  let O : X.Opens := ⟨{t : X | ∃ V : X.Opens, t ∈ V ∧ IsIso (p ∣_ V)}, by
    apply isOpen_iff_forall_mem_open.mpr
    rintro t ⟨V, ht, hi⟩
    exact ⟨V, fun _ hx => ⟨V, hx, hi⟩, V.isOpen, ht⟩⟩
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) Ω h
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite h
  obtain ⟨B, H, hB, hν, hmin, hk, hpatch⟩ := native_disc_full_log 𝒜 p i O
    (TopologicalSpace.NoetherianSpace.isCompact _) v hv ha m ε hm Ω μ ho (E := E)
  let W : TopologicalSpace.Opens Ω :=
    ⟨Subtype.val ⁻¹' (B : Set Y), B.isOpen.preimage continuous_subtype_val⟩
  let L := H ∘ (Subtype.val : Ω → Y)
  have ht (x) := restricted_atlas Ω hn (c x) (hc x)
  have hp (x) (z) (hz : z ∈ U x ∩ (S x).target) (hy : (S x).symm z ∈ W) :
      let Z := nativeDiscPatchEval 𝒜 (p ≫ i) (m ∘ (c x).symm)
        (fun y => ε ((c x).symm y)) (v (a x))
      let t := fun y => ∑ k, ‖Z (Away.isLocalizationElem (hv (a x)) (hv k)) y‖ ^ 2
      ContDiffAt ℝ ∞ (L ∘ (S x).symm) z ∧ ∀ w, 0 ≤ nativeDiscLevi (L ∘ (S x).symm) z w ∧
        nativeDiscLevi (L ∘ (S x).symm) z w = nativeDiscLevi (Real.log ∘ t) z w := by
    intro Z t
    have he : L ∘ (S x).symm =ᶠ[𝓝 z] H ∘ (c x).symm := by
      filter_upwards [(S x).open_target.mem_nhds hz.2] with y hy'
      exact congrArg H ((c x).subtypeRestr_symm_apply hn hy')
    have hzB : (c x).symm z ∈ B := by
      rw [← (c x).subtypeRestr_symm_apply hn hz.2]
      exact hy
    obtain ⟨hd, hs⟩ := hpatch (c x).symm z (a x) hzB (hr x z hz.1)
    refine ⟨hd.congr_of_eventuallyEq he, ?_⟩
    intro w
    have eq : nativeDiscLevi (L ∘ (S x).symm) z w =
        nativeDiscLevi (H ∘ (c x).symm) z w := by
      unfold nativeDiscLevi
      rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
    rw [eq]
    exact hs w
  have hsrc (x : Ω) : x ∈ (S x.val).source := by
    rw [show (S x.val).source = Subtype.val ⁻¹' (c x.val).source from
      (c x.val).subtypeRestr_source hn]
    exact (hu x.val).1
  have hcen (x : Ω) : S x.val x ∈ U x.val ∩ (S x.val).target :=
    ⟨(hu x.val).2.2.2, (S x.val).map_source (hsrc x)⟩
  have hl : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ L (W : Set Ω) := by
    intro x hx
    let T := S x.val
    have hz : T.symm (T x) ∈ W := by
      rw [T.left_inv (hsrc x)]
      exact hx
    have hd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (L ∘ T.symm) (T x) :=
      contMDiffAt_iff_contDiffAt.mpr (hp x.val _ (hcen x) hz).1
    have ht' := ComplexManifold.maximalAtlas_real (ht x.val)
    apply ContMDiffAt.contMDiffWithinAt
    apply (hd.comp x (contMDiffAt_of_mem_maximalAtlas ht' (hsrc x))).congr_of_eventuallyEq
    filter_upwards [T.open_source.mem_nhds (hsrc x)] with y hy
    simp only [Function.comp_apply, T.left_inv hy]
  refine ⟨W, L, ⟨hl, fun x hx => hmin _ hx, ?_⟩, hν μ (fun _ e => e), ?_⟩
  · intro z
    have he : Subtype.val '' {x : Ω | x ∈ (W : Set Ω) ∧ L x ≤ z} = {y : Y | y ∈ B ∧ H y ≤ z} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨⟨y, hB hy.1⟩, hy, rfl⟩
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, he]
    exact hk z
  intro g
  refine ⟨hν _ ?_, ?_⟩
  · dsimp only [μ]
    rw [riemannianVolumeMeasure_eq_withDensity h g]
    exact withDensity_absolutelyContinuous _ _
  intro hg
  have hh := (native_disc_germ_hessian g hg W L hl).1
  constructor
  · intro x hx u
    let T := S x.val
    have hreal := ComplexManifold.maximalAtlas_real (ht x.val)
    have hd : T.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hreal).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hreal).mdifferentiableOn (by simp)⟩
    have hy : T.symm (T x) ∈ W := by
      rw [T.left_inv (hsrc x)]
      exact hx
    suffices h : ∀ r, 0 ≤ hermitianHessian g L (T.symm (T x)) r r by
      rw [T.left_inv (hsrc x)] at h
      exact h u
    intro r
    obtain ⟨w, rfl⟩ := (hd.symm.mfderiv_bijective (hcen x).2).2 r
    rw [hh T.symm _ hy (contMDiffAt_symm_of_mem_maximalAtlas (ht x.val) (hcen x).2) w]
    exact ((hp x.val _ (hcen x) hy).2 w).1
  intro x z hz hy Z t w u
  exact (hh (S x).symm z hy (contMDiffAt_symm_of_mem_maximalAtlas (ht x) hz.2) w).trans
    ((hp x z hz hy).2 w).2

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_heat_log))

end DifferentialGeometry.PDE.RicciFlow
end
