/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGermFaithful
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Projective coordinates at the center of each regular chart -/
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

open FCapacityReferenceVolumeRicciProof

/-- Check one projective patch and its differential at each chart center. -/
def nativeDiscPointImmersion {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {X : Scheme.{0}} (i : X ⟶ Proj 𝒜) {β : Type*}
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    (z : V → X) (ε : ∀ y, X.presheaf.stalk (z y) →+* ℂ) : Prop :=
  ∀ y, let c := chartAt F y
    ∃ b, nativeDiscRegularPatch 𝒜 i v hv (z ∘ c.symm) (fun t => ε (c.symm t)) (c y) b ∧
      let Z := fun t l => nativeDiscPatchEval 𝒜 i (z ∘ c.symm) (fun w => ε (c.symm w)) (v b)
        (Away.isLocalizationElem (hv b) (hv l)) t
      Function.Injective (fderiv ℂ Z (c y))

/-- Recover Hausdorffness, the regular sections, neighborhoods of all
patches and local coordinate inverses from the single-center condition. -/
def nativeDiscMarkingPointchartsplitContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}}
    (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] {β : Type*} [Fintype β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
      (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
      (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)),
      let z := fun y => r y (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (r y)
      Function.Injective r → (∀ y, r y ≫ s = 𝟙 _) →
      nativeDiscPointImmersion 𝒜 i v hv F z ε →
        T2Space V ∧ nativeDiscPointSections F z ε ∧
        (∀ y : V, let d := chartAt F y
          ∀ w ∈ d.target, ∃ b, ∀ᶠ t in 𝓝 w,
            nativeDiscRegularPatch 𝒜 i v hv (z ∘ d.symm) (fun t => ε (d.symm t)) t b) ∧
        (∀ y, nativeDiscPointParameters z ε (chartAt F y) (chartAt F y y))

open private rank_inverse from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrank
open private lift_common lift_closed from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlift

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}} (i : X ⟶ Proj 𝒜)
  {β : Type*} [Finite β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
  (m : V → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)

omit [Finite β] [TopologicalSpace V] [ChartedSpace F V] in
include hv in
private lemma split_degree (a : 𝒜 0) :
    ∃ g : V → ℂ, ∀ (b : β) (x : V), i (m x) ∈ Proj.basicOpen 𝒜 (v b) →
      nativeDiscPatchEval 𝒜 i m ε (v b) (algebraMap (𝒜 0) (Away 𝒜 (v b)) a) x = g x := by
  obtain ⟨u, hu⟩ := native_disc_marking_base 𝒜 i a
  refine ⟨fun y => ε y (X.presheaf.germ ⊤ (m y) (by simp) u), ?_⟩
  intro b x hx
  let U := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v b)
  have h : m x ∈ U := hx
  have eq := congrArg (X.presheaf.germ U (m x) h) (hu (v b) (hv b) U le_rfl)
  rw [CommRingCat.comp_apply, ← i.app_eq_appLE, X.presheaf.germ_res_apply] at eq
  rw [nativeDiscPatchEval, dite_eq_left hx]
  exact congrArg (ε x) eq

omit [Finite β] in
private lemma split_patch (hs : nativeDiscPointSections F m ε)
    (hi : nativeDiscPointImmersion 𝒜 i v hv F m ε)
    (c : OpenPartialHomeomorph V F) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ V)
    (x : F) (hx : x ∈ c.target) (b : β) (hb : i (m (c.symm x)) ∈ Proj.basicOpen 𝒜 (v b)) :
    nativeDiscRegularPatch 𝒜 i v hv (m ∘ c.symm) (fun t => ε (c.symm t)) x b := by
  let U := Proj.basicOpen 𝒜 (v b)
  have hn : ∀ᶠ t in 𝓝 x, i (m (c.symm t)) ∈ U :=
    (i.continuous.continuousAt.comp
      (hs.1.1.continuousAt.comp (c.continuousAt_symm hx))).eventually (U.isOpen.eventually_mem hb)
  refine ⟨hn, ?_, ?_⟩
  · intro a
    obtain ⟨g, hg⟩ := split_degree 𝒜 i v hv m ε a
    let y := c.symm x
    let d := chartAt F y
    obtain ⟨j, hj, -⟩ := hi y
    have hy : y ∈ d.source := mem_chart_source _ _
    have hlim : Tendsto d (𝓝 y) (𝓝 (d y)) := d.continuousAt hy
    have he : ∀ᶠ t in 𝓝 y, g t = g y := by
      filter_upwards [d.open_source.eventually_mem hy, hlim.eventually hj.1,
        hlim.eventually (hj.2.1 a)] with t ht ht' he
      let e := nativeDiscPatchEval 𝒜 i m ε (v j) (algebraMap (𝒜 0) (Away 𝒜 (v j)) a)
      change e (d.symm (d t)) = e (d.symm (d y)) at he
      change i (m (d.symm (d t))) ∈ Proj.basicOpen 𝒜 (v j) at ht'
      have hy' : i (m (d.symm (d y))) ∈ Proj.basicOpen 𝒜 (v j) := hj.1.self_of_nhds
      rw [d.left_inv ht, d.left_inv hy] at he
      rw [d.left_inv ht] at ht'
      rw [d.left_inv hy] at hy'
      exact (hg j t ht').symm.trans (he.trans (hg j y hy'))
    filter_upwards [hn, (c.continuousAt_symm hx).eventually he] with t ht heq
    exact (hg b _ ht).trans (heq.trans (hg b _ hb).symm)
  intro l
  let a := Away.isLocalizationElem (hv b) (hv l)
  let f := nativeDiscPatchEval 𝒜 i m ε (v b) a
  have hf : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f (c.symm x) := by
    apply hs.2 (i ⁻¹ᵁ U) _ hb (i.app U (Proj.awayToSection 𝒜 (v b) a))
    filter_upwards with t ht
    unfold f nativeDiscPatchEval
    rw [dite_eq_left (show i (m t) ∈ Proj.basicOpen 𝒜 (v b) from ht)]
  exact contMDiffAt_iff_contDiffAt.mp
    (hf.comp x (contMDiffAt_symm_of_mem_maximalAtlas hc hx))

private lemma split_parameters [FiniteDimensional ℂ F]
    (hi : nativeDiscPointImmersion 𝒜 i v hv F m ε) (p : V) :
    nativeDiscPointParameters m ε (chartAt F p) (chartAt F p p) := by
  let := Fintype.ofFinite β
  let c := chartAt F p
  let x := c p
  obtain ⟨b, hb, hr⟩ := hi p
  let Z := fun t l => nativeDiscPatchEval 𝒜 i (m ∘ c.symm) (fun w => ε (c.symm w)) (v b)
    (Away.isLocalizationElem (hv b) (hv l)) t
  have hs : ContDiffAt ℂ ∞ Z x := contDiffAt_pi.mpr hb.2.2
  let d := Fintype.card β
  let e : Fin d ≃ β := (Fintype.equivFin β).symm
  let L : (β → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : β => ℂ) e).symm
  have hL : Function.Injective (fderiv ℂ (L ∘ Z) x) := by
    rw [fderiv_comp _ L.differentiableAt (hs.differentiableAt (by simp)), L.fderiv]
    exact L.injective.comp hr
  obtain ⟨G, hG, hg⟩ := rank_inverse (L ∘ Z) x (L.contDiff.contDiffAt.comp x hs) hL
  let D := Proj.basicOpen 𝒜 (v b)
  let U := i ⁻¹ᵁ D
  let u := fun j => i.app D (Proj.awayToSection 𝒜 (v b)
    (Away.isLocalizationElem (hv b) (hv (e j))))
  have hp : m (c.symm x) ∈ U := hb.1.self_of_nhds
  have he (y) (hy : m (c.symm y) ∈ U) :
      (fun j => ε (c.symm y) (X.presheaf.germ U (m (c.symm y)) hy (u j))) = L (Z y) := by
    funext j
    have h : i ((m ∘ c.symm) y) ∈ Proj.basicOpen 𝒜 (v b) := hy
    change _ = Z y (e j)
    unfold Z nativeDiscPatchEval
    rw [dite_eq_left h]
    rfl
  refine ⟨U, hp, d, u, G, ?_, ?_⟩
  · change DifferentiableAt ℂ G (L (Z x)) at hG
    rw [← he x hp] at hG
    exact hG
  filter_upwards [hg] with y hy
  exact fun hy' => (congrArg G (he y hy')).trans hy

/-- The incidence relation for the two identical point maps is the diagonal.
The chart changes use the same global degree-zero section on both patches. -/
theorem native_disc_marking_pointchartsplit : nativeDiscMarkingPointchartsplitContract := by
  intro σ A _ _ _ 𝒜 _ X i _ β _ v hv ha s _ E _ _ _ Y _ _ _ r z ε hinj hr hi
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (r y)
  have hs : nativeDiscPointSections E z ε := by
    apply native_disc_marking_pointsections 𝒜 i v hv ha E z ε
    intro y
    obtain ⟨b, hb, -⟩ := hi y
    exact ⟨chartAt E y, b, IsManifold.chart_mem_maximalAtlas y, mem_chart_source _ _, hb⟩
  refine ⟨?_, hs, ?_, split_parameters 𝒜 i v hv z ε hi⟩
  · have h := lift_closed s (lift_common 𝒜 i v hv ha) r r hr hr hs.1 hs.1
    have he : {p : Y × Y | r p.1 = r p.2} = Set.diagonal Y := by
      ext p
      exact hinj.eq_iff
    exact t2_iff_isClosed_diagonal.mpr (he ▸ h)
  intro y c w hw
  obtain ⟨b, hb⟩ := (native_disc_proj_cover 𝒜 v hv ha).1 (i (z (c.symm w)))
  have hn := (i.continuous.continuousAt.comp
    (hs.1.1.continuousAt.comp (c.continuousAt_symm hw))).eventually
      ((Proj.basicOpen 𝒜 (v b)).isOpen.eventually_mem hb)
  refine ⟨b, ?_⟩
  filter_upwards [c.open_target.eventually_mem hw, hn] with t ht ht'
  exact split_patch 𝒜 i v hv z ε hs hi c (IsManifold.chart_mem_maximalAtlas y) t ht b ht'

end DifferentialGeometry.PDE.RicciFlow
end
