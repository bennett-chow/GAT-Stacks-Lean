/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlift
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Holomorphic inverse on the resolution image -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

/-- The same inverse works everywhere on the image. No regularity
or scheme relation is asserted for its arbitrary values off the image. -/
def nativeDiscPointBack {M X : Scheme.{0}} (p : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    [ChartedSpace F Y] [ChartedSpace F V]
    (a : Y → (Spec (CommRingCat.of ℂ) ⟶ M)) (r : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    {Ω : TopologicalSpace.Opens Y} (j : Ω → V) : Prop :=
  ∃ k : V → Y, (∀ x, k (j x) = x.val) ∧
    ∀ x, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ k (j x) ∧
      ∀ᶠ z in 𝓝 (j x), r z = a (k z) ≫ p

/-- Transfer the actual regular functions on the model through the stalk
isomorphism, and recover its coordinates by the rank test. -/
def nativeDiscMarkingPointbackContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {M X : Scheme.{0}} (p : M ⟶ X)
    (i : M ⟶ Proj 𝒜) {l : ℕ} (v : Fin l → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y V : Type*} [TopologicalSpace Y] [Nonempty Y] [TopologicalSpace V]
    [ChartedSpace F Y] [ChartedSpace F V]
    (a : Y → (Spec (CommRingCat.of ℂ) ⟶ M)) (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)),
    let m := fun y => a y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (a y)
    let Ω := nativeDiscPointDomain p m
    ∀ (j : Ω → V) (c : Y → OpenPartialHomeomorph Y F) (b : Y → Fin l),
      (∀ y, c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y ∧ y ∈ (c y).source) →
      (∀ y, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c y).symm)
        (fun z => ε ((c y).symm z)) (c y y) (b y)) →
      let Z := fun y z h => nativeDiscPatchEval 𝒜 i (m ∘ (c y).symm)
        (fun t => ε ((c y).symm t)) (v (b y)) (Away.isLocalizationElem (hv (b y)) (hv h)) z
      (∀ y, Function.Injective (fderiv ℂ (Z y) (c y y))) →
      (∀ x, r (j x) = a x.val ≫ p) → Continuous m →
      nativeDiscPointLift p a r j →
      nativeDiscPointSections F (fun z => r z (IsLocalRing.closedPoint ℂ))
        (fun z => nativeDiscPointEvaluation (r z)) →
      nativeDiscPointBack p F a r j

open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

variable {M X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V] [ChartedSpace F V]

private lemma back_inverse [FiniteDimensional ℂ F] {l : ℕ} (Z : F → Fin l → ℂ) (x : F)
    (hs : ContDiffAt ℂ ∞ Z x) (hr : Function.Injective (fderiv ℂ Z x)) :
    ∃ G : (Fin l → ℂ) → F, ContDiffAt ℂ ∞ G (Z x) ∧ G ∘ Z =ᶠ[𝓝 x] id := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨L, hL⟩ := (fderiv ℂ Z x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hr)
  let A := L.toContinuousLinearMap
  let H := A ∘ Z
  have hH : ContDiffAt ℂ ∞ H x := A.contDiff.contDiffAt.comp x hs
  have hD : HasFDerivAt H ((ContinuousLinearEquiv.refl ℂ F) : F →L[ℂ] F) x := by
    have h := A.hasFDerivAt.comp x (hs.differentiableAt (by simp)).hasFDerivAt
    have hid : A.comp (fderiv ℂ Z x) = (ContinuousLinearEquiv.refl ℂ F : F →L[ℂ] F) :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL v
    rw [hid] at h
    exact h
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hH.toOpenPartialHomeomorph H hD hn
  have he : x ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hD hn
  have hi : ContDiffAt ℂ ∞ e.symm (H x) := hH.to_localInverse hD hn
  refine ⟨e.symm ∘ A, hi.comp (Z x) A.contDiff.contDiffAt, ?_⟩
  exact (e.open_source.eventually_mem he).mono fun _ hy => e.left_inv hy

private lemma back_section (p : M ⟶ X) (a : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (k : V → Y) (z : V)
    (hm : Continuous (fun y => a y (IsLocalRing.closedPoint ℂ))) (hk : ContinuousAt k z)
    (he : ∀ᶠ t in 𝓝 z, r t = a (k t) ≫ p)
    (hs : nativeDiscPointSections F (fun t => r t (IsLocalRing.closedPoint ℂ))
      (fun t => nativeDiscPointEvaluation (r t)))
    (hi : IsIso (p.stalkMap (a (k z) (IsLocalRing.closedPoint ℂ))))
    (U : M.Opens) (hu : a (k z) (IsLocalRing.closedPoint ℂ) ∈ U) (u : Γ(M, U)) :
    ∃ f : V → ℂ, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f z ∧
      ∀ᶠ t in 𝓝 z, ∀ ht : a (k t) (IsLocalRing.closedPoint ℂ) ∈ U,
        f t = nativeDiscPointEvaluation (a (k t)) (M.presheaf.germ U _ ht u) := by
  let m := fun y => a y (IsLocalRing.closedPoint ℂ)
  let y := m (k z)
  obtain ⟨d, hd⟩ := (ConcreteCategory.bijective_of_isIso (p.stalkMap y)).surjective
    (M.presheaf.germ U y hu u)
  obtain ⟨O, ho, w, rfl⟩ := X.presheaf.exists_germ_eq d
  rw [p.germ_stalkMap_apply] at hd
  obtain ⟨W, hw, i, j, hh⟩ := M.presheaf.germ_eq y ho hu (p.app O w) u hd
  have hz : r z (IsLocalRing.closedPoint ℂ) ∈ O := by rw [he.self_of_nhds]; exact ho
  obtain ⟨E, -, hE⟩ := hs.1.2 O z hz
  refine ⟨fun t => E t w, hs.2 O z hz w _ (Eventually.of_forall fun t ht => hE t ht w), ?_⟩
  filter_upwards [he, (hm.continuousAt.comp hk).eventually (W.isOpen.eventually_mem hw)]
    with t ht ht' hu'
  have hx : r t (IsLocalRing.closedPoint ℂ) ∈ O := by rw [ht]; exact i.le ht'
  rw [hE t hx w]
  have h₁ := congrArg (M.presheaf.germ W (m (k t)) ht') hh
  rw [M.presheaf.germ_res_apply, M.presheaf.germ_res_apply] at h₁
  have h₂ (f : Spec (CommRingCat.of ℂ) ⟶ X) (hf : f = a (k t) ≫ p)
      (h : f (IsLocalRing.closedPoint ℂ) ∈ O) :
      nativeDiscPointEvaluation f (X.presheaf.germ O _ h w) =
        nativeDiscPointEvaluation (a (k t)) (M.presheaf.germ U _ hu' u) := by
    subst f
    have H := ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (a (k t)) p)
      (X.presheaf.germ O _ h w)
    refine H.trans (congrArg (nativeDiscPointEvaluation (a (k t))) ?_)
    exact (p.germ_stalkMap_apply O (m (k t)) h w).trans h₁
  exact h₂ _ ht hx

variable [ChartedSpace F Y]

private lemma back_patch [FiniteDimensional ℂ F] {σ : Type*} {A : Type}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (i : M ⟶ Proj 𝒜) {l : ℕ} (v : Fin l → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
    (k : V → Y) (z : V) (c : OpenPartialHomeomorph Y F) (b : Fin l)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y) (hz : k z ∈ c.source)
    (hw : nativeDiscRegularPatch 𝒜 i v hv (m ∘ c.symm) (fun t => ε (c.symm t)) (c (k z)) b)
    (hm : Continuous m) (hk : ContinuousAt k z)
    (hs : ∀ (U : M.Opens), m (k z) ∈ U → ∀ u : Γ(M, U),
      ∃ f : V → ℂ, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f z ∧
        ∀ᶠ t in 𝓝 z, ∀ ht : m (k t) ∈ U, f t = ε (k t) (M.presheaf.germ U _ ht u)) :
    let Z := fun x h => nativeDiscPatchEval 𝒜 i (m ∘ c.symm)
      (fun t => ε (c.symm t)) (v b) (Away.isLocalizationElem (hv b) (hv h)) x
    Function.Injective (fderiv ℂ Z (c (k z))) → ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ k z := by
  intro Z hZ
  let O := Proj.basicOpen 𝒜 (v b)
  let U := i ⁻¹ᵁ O
  let u := fun h => i.app O (Proj.awayToSection 𝒜 (v b)
    (Away.isLocalizationElem (hv b) (hv h)))
  have hu : m (k z) ∈ U := by
    have h : m (c.symm (c (k z))) ∈ U := hw.1.self_of_nhds
    rwa [c.left_inv hz] at h
  choose f hF he using fun h => hs U hu (u h)
  let P := fun t h => f h t
  have hP : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin l → ℂ) ∞ P z := contMDiffAt_pi_space.mpr hF
  have hvZ : P =ᶠ[𝓝 z] Z ∘ c ∘ k := by
    filter_upwards [eventually_all.mpr he, hk.eventually (c.open_source.eventually_mem hz),
      (hm.continuousAt.comp hk).eventually (U.isOpen.eventually_mem hu)] with t h ht hu'
    funext j
    refine (h j hu').trans ?_
    change _ = nativeDiscPatchEval 𝒜 i m ε (v b)
      (Away.isLocalizationElem (hv b) (hv j)) (c.symm (c (k t)))
    rw [c.left_inv ht, nativeDiscPatchEval, dite_eq_left (show i (m (k t)) ∈ O from hu')]
  obtain ⟨G, hG, hg⟩ := back_inverse Z _ (contDiffAt_pi.mpr hw.2.2) hZ
  have h₀ : P z = Z (c (k z)) := hvZ.self_of_nhds
  have h' : G ∘ P =ᶠ[𝓝 z] c ∘ k := by
    filter_upwards [hvZ, ((c.continuousAt hz).comp hk).eventually hg] with t ht ht'
    rw [Function.comp_apply, ht]
    exact ht'
  have hc' : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (c ∘ k) z := by
    rw [← h₀] at hG
    exact ((contMDiffAt_iff_contDiffAt.mpr hG).comp z hP).congr_of_eventuallyEq h'.symm
  have hd := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hz)
  apply (hd.comp z hc').congr_of_eventuallyEq
  filter_upwards [hk.eventually (c.open_source.eventually_mem hz)] with t ht
  exact (c.left_inv ht).symm

/-- Use a single inverse on the open image and transport the resolution
coordinates through the actual stalk isomorphism at each of its points. -/
theorem native_disc_marking_pointback : nativeDiscMarkingPointbackContract := by
  intro σ A _ _ _ 𝒜 _ M X p i l v hv F _ _ _ Y V _ _ _ _ _ a r m ε Ω j c b
    hc hw Z hZ hj hm hl hs
  obtain ⟨-, hinj, hopen⟩ := hl
  let k : V → Y := Function.extend j (Subtype.val : Ω → Y) (fun _ => Classical.arbitrary Y)
  have hleft (x : Ω) : k (j x) = x.val := hinj.extend_apply _ _ x
  refine ⟨k, hleft, ?_⟩
  intro x
  have hk : ContinuousAt k (j x) := by
    rw [ContinuousAt, hleft]
    exact (show Tendsto k (map j (𝓝 x)) (𝓝 x.val) by
      rw [tendsto_map'_iff, show k ∘ j = Subtype.val from funext hleft]
      exact continuous_subtype_val.continuousAt).mono_left (hopen.nhds_le x)
  have he : ∀ᶠ z in 𝓝 (j x), r z = a (k z) ≫ p := by
    filter_upwards [hopen.isOpen_range.mem_nhds (Set.mem_range_self x)] with z hz
    obtain ⟨u, rfl⟩ := hz
    rw [hleft, hj]
  have hi : IsIso (p.stalkMap (m (k (j x)))) := by
    rw [hleft]
    obtain ⟨O, hO, hI⟩ : ∃ O : X.Opens, p (m x.val) ∈ O ∧ IsIso (p ∣_ O) :=
      interior_subset (s := {y | ∃ U : X.Opens, p (m y) ∈ U ∧ IsIso (p ∣_ U)}) x.property
    exact original_iso p O ⟨m x.val, hO⟩
  let y := k (j x)
  exact ⟨back_patch 𝒜 i v hv m ε k (j x) (c y) (b y) (hc y).1 (hc y).2 (hw y) hm hk
    (back_section p a r k (j x) hm hk he hs hi) (hZ y), he⟩

end DifferentialGeometry.PDE.RicciFlow
end
