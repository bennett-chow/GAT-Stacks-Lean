/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointback
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Biholomorphic comparison before any metric pullback -/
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

/-- The lift itself is biholomorphic onto its open image. -/
def nativeDiscPointForward (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace F U] [ChartedSpace F V] (j : U → V) : Prop :=
  ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ j ∧
    ∃ (D : TopologicalSpace.Opens V) (e : U ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ D),
      (D : Set V) = Set.range j ∧ ∀ x, (e x).val = j x

/-- The actual section parameters on X detect every direction in the
inverse map. This forces the forward map to be holomorphic. -/
def nativeDiscMarkingPointforwardContract : Prop :=
  ∀ {M X : Scheme.{0}} (p : M ⟶ X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    [ChartedSpace F Y] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [IsManifold 𝓘(ℂ, F) ∞ V]
    (a : Y → (Spec (CommRingCat.of ℂ) ⟶ M)) (r : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    {Ω : TopologicalSpace.Opens Y} (j : Ω → V),
    nativeDiscPointSections F (fun y => a y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (a y)) →
    nativeDiscPointLift p a r j → nativeDiscPointBack p F a r j →
    (∀ x : Ω, nativeDiscPointParameters (fun z => r z (IsLocalRing.closedPoint ℂ))
      (fun z => nativeDiscPointEvaluation (r z)) (chartAt F (j x)) (chartAt F (j x) (j x))) →
    nativeDiscPointForward F j

variable {M X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
  [ChartedSpace F Y]

private lemma forward_detect (p : M ⟶ X) (a : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    (r : V → (Spec (CommRingCat.of ℂ) ⟶ X)) (k : V → Y) (z : V)
    (hs : nativeDiscPointSections F (fun y => a y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (a y)))
    (hk : ContinuousAt k z) (he : ∀ᶠ t in 𝓝 z, r t = a (k t) ≫ p)
    (d : OpenPartialHomeomorph V F) (hz : z ∈ d.source)
    (hpar : nativeDiscPointParameters (fun t => r t (IsLocalRing.closedPoint ℂ))
      (fun t => nativeDiscPointEvaluation (r t)) d (d z)) :
    ∃ L : Y → F, MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) L (k z) ∧
      L ∘ k ∘ d.symm =ᶠ[𝓝 (d z)] id := by
  obtain ⟨U, hU, n, u, G, hG, hg⟩ := hpar
  let m := fun y => a y (IsLocalRing.closedPoint ℂ)
  let W := p ⁻¹ᵁ U
  have hw : m (k z) ∈ W := by
    change r (d.symm (d z)) (IsLocalRing.closedPoint ℂ) ∈ U at hU
    rw [d.left_inv hz, he.self_of_nhds] at hU
    exact hU
  obtain ⟨E, -, hE⟩ := hs.1.2 W (k z) hw
  let P := fun y i => E y (p.app U (u i))
  have hP : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin n → ℂ) ∞ P (k z) :=
    contMDiffAt_pi_space.mpr fun i =>
      hs.2 W _ hw (p.app U (u i)) _ (Eventually.of_forall fun y hy => hE y hy _)
  have hv (t : V) (ht : r t = a (k t) ≫ p) (h : m (k t) ∈ W) :
      r t (IsLocalRing.closedPoint ℂ) ∈ U := by rw [ht]; exact h
  have hval (t : V) (ht : r t = a (k t) ≫ p) (h : m (k t) ∈ W) :
      P (k t) = fun i => nativeDiscPointEvaluation (r t)
        (X.presheaf.germ U _ (hv t ht h) (u i)) := by
    funext i
    have H (f : Spec (CommRingCat.of ℂ) ⟶ X) (hf : f = a (k t) ≫ p)
        (h' : f (IsLocalRing.closedPoint ℂ) ∈ U) :
        P (k t) i = nativeDiscPointEvaluation f (X.presheaf.germ U _ h' (u i)) := by
      subst f
      change E (k t) (p.app U (u i)) = _
      rw [hE _ h, ← p.germ_stalkMap_apply U (m (k t)) h (u i)]
      exact (ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (a (k t)) p) _).symm
    exact H _ ht _
  have ht : Tendsto d.symm (𝓝 (d z)) (𝓝 z) := by
    simpa only [d.left_inv hz] using (d.continuousAt_symm (d.map_source hz)).tendsto
  have he' : ∀ᶠ w in 𝓝 (d z), ∃ h : r (d.symm w) (IsLocalRing.closedPoint ℂ) ∈ U,
      P (k (d.symm w)) = fun i => nativeDiscPointEvaluation (r (d.symm w))
        (X.presheaf.germ U _ h (u i)) := by
    filter_upwards [ht.eventually he,
      ht.eventually ((hs.1.1.continuousAt.comp hk).eventually (W.isOpen.eventually_mem hw))]
      with w h h'
    exact ⟨hv _ h h', hval _ h h'⟩
  have hG' : DifferentiableAt ℂ G (P (k z)) := by
    obtain ⟨h, eq⟩ := he'.self_of_nhds
    rw [← d.left_inv hz, eq]
    exact hG
  refine ⟨G ∘ P, (mdifferentiableAt_iff_differentiableAt.mpr hG').comp _
    (hP.mdifferentiableAt (by simp)), ?_⟩
  filter_upwards [hg, he'] with w h h'
  obtain ⟨hw', eq⟩ := h'
  exact (congrArg G eq).trans (h hw')

private lemma forward_invert [FiniteDimensional ℂ F] (A B : F → F) (x : F)
    (ha : ContDiffAt ℂ ∞ A x) (hb : DifferentiableAt ℂ B (A x))
    (he : B ∘ A =ᶠ[𝓝 x] id) :
    ∃ R : F → F, R (A x) = x ∧ ContDiffAt ℂ ∞ R (A x) ∧
      ∀ᶠ y in 𝓝 (A x), A (R y) = y := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  let D := fderiv ℂ A x
  have hd : fderiv ℂ (B ∘ A) x = fderiv ℂ id x := he.fderiv_eq
  rw [fderiv_comp _ hb (ha.differentiableAt (by simp)), fderiv_id] at hd
  have hl : Function.LeftInverse (fderiv ℂ B (A x)) D := fun v => DFunLike.congr_fun hd v
  let e := (D.toLinearMap.linearEquivOfInjective hl.injective rfl).toContinuousLinearEquiv
  have hD : HasFDerivAt A (e : F →L[ℂ] F) x := (ha.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨ha.localInverse hD hn, ha.localInverse_apply_image hD hn, ha.to_localInverse hD hn,
    (ha.hasStrictFDerivAt' hD hn).eventually_right_inverse⟩

variable [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ Y]

private lemma forward_step [FiniteDimensional ℂ F] {Ω : TopologicalSpace.Opens Y}
    (j : Ω → V) (k : V → Y) (hopen : IsOpenMap j) (hleft : ∀ x, k (j x) = x.val)
    (x : Ω) (hk : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ k (j x))
    (L : Y → F) (hL : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) L (k (j x)))
    (he : L ∘ k ∘ (chartAt F (j x)).symm =ᶠ[𝓝 (chartAt F (j x) (j x))] id) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ j x := by
  let z := j x
  let c := chartAt F (k z)
  let d := chartAt F z
  let t := d z
  have hc : k z ∈ c.source := mem_chart_source _ _
  have hd : z ∈ d.source := mem_chart_source _ _
  have h₀ : d.symm t = z := d.left_inv hd
  let A := c ∘ k ∘ d.symm
  have ha : A t = c (k z) := by simp only [A, Function.comp_apply, h₀]
  have hd₀ : d ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ V := IsManifold.chart_mem_maximalAtlas z
  have hcM : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y := IsManifold.chart_mem_maximalAtlas (k z)
  have hd' := contMDiffAt_symm_of_mem_maximalAtlas hd₀ (d.map_source hd)
  have hc' := contMDiffAt_of_mem_maximalAtlas hcM hc
  have hkd : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (k ∘ d.symm) t := by
    apply ContMDiffAt.comp _ _ hd'
    rw [h₀]
    exact hk
  have hA : ContDiffAt ℂ ∞ A t := by
    apply contMDiffAt_iff_contDiffAt.mp
    apply ContMDiffAt.comp _ _ hkd
    rw [Function.comp_apply, h₀]
    exact hc'
  have hb : DifferentiableAt ℂ (L ∘ c.symm) (A t) := by
    rw [ha]
    have h := contMDiffAt_symm_of_mem_maximalAtlas
      hcM (c.map_source hc)
    apply mdifferentiableAt_iff_differentiableAt.mp
    apply MDifferentiableAt.comp _ _ (h.mdifferentiableAt (by simp))
    rw [c.left_inv hc]
    exact hL
  have hks : (k ∘ d.symm) t ∈ c.source := by rw [Function.comp_apply, h₀]; exact hc
  have hi : (L ∘ c.symm) ∘ A =ᶠ[𝓝 t] id := by
    filter_upwards [he, hkd.continuousAt.eventually (c.open_source.eventually_mem hks)]
      with u hu hu'
    change L (c.symm (c ((k ∘ d.symm) u))) = _
    rw [c.left_inv hu']
    exact hu
  obtain ⟨R, hr, hR, hinv⟩ := forward_invert A _ t hA hb hi
  have hc₀ : c x.val = A t := by rw [ha, show k z = x.val from hleft x]
  have hcx : x.val ∈ c.source := hleft x ▸ hc
  have hsc : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (c ∘ (Subtype.val : Ω → Y)) x :=
    (contMDiffAt_of_mem_maximalAtlas hcM hcx).comp x
      (contMDiff_subtype_val x)
  have hsr : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (R ∘ c ∘ (Subtype.val : Ω → Y)) x := by
    apply ContMDiffAt.comp _ _ hsc
    rw [Function.comp_apply, hc₀]
    exact contMDiffAt_iff_contDiffAt.mpr hR
  let S := R ∘ c ∘ (Subtype.val : Ω → Y)
  have hst : S x = t := by simp only [S, Function.comp_apply, hc₀, hr]
  have hsd : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (d.symm ∘ S) x := by
    apply ContMDiffAt.comp _ _ hsr
    change ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ d.symm (S x)
    rw [hst]
    exact hd'
  have hs₁ : Tendsto S (𝓝 x) (𝓝 t) := hst ▸ hsr.continuousAt.tendsto
  have hs₂ : Tendsto (c ∘ (Subtype.val : Ω → Y)) (𝓝 x) (𝓝 (A t)) := by
    rw [← hc₀]
    exact hsc.continuousAt
  have hs₃ : Tendsto (d.symm ∘ S) (𝓝 x) (𝓝 z) := by
    have ht : (d.symm ∘ S) x = z := by rw [Function.comp_apply, hst, h₀]
    exact ht ▸ hsd.continuousAt.tendsto
  apply hsd.congr_of_eventuallyEq
  filter_upwards [hs₁.eventually (hkd.continuousAt.eventually (c.open_source.eventually_mem hks)),
    hs₂.eventually hinv, hs₃.eventually (hopen.isOpen_range.eventually_mem (Set.mem_range_self x)),
    continuous_subtype_val.continuousAt.eventually (c.open_source.eventually_mem hcx)]
    with u h₁ h₂ h₃ h₄
  obtain ⟨y, hy⟩ := h₃
  have heq : k ((d.symm ∘ S) u) = u.val := c.injOn h₁ h₄ h₂
  rw [← hy, hleft] at heq
  exact (congrArg j (Subtype.ext heq)).symm.trans hy

/-- The inverse differential is detected by the local regular coordinates
of X. Inverting this square differential identifies the given lift locally,
and injectivity gives the single biholomorphism onto the open range. -/
theorem native_disc_marking_pointforward : nativeDiscMarkingPointforwardContract := by
  intro M X p F _ _ _ Y V _ _ _ _ _ _ a r Ω j hs hl hb hp
  obtain ⟨-, hinj, hopen⟩ := hl
  obtain ⟨k, hleft, hk⟩ := hb
  have hj : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ j := by
    intro x
    obtain ⟨L, hL, he⟩ := forward_detect p a r k (j x) hs (hk x).1.continuousAt (hk x).2
      (chartAt F (j x)) (mem_chart_source _ _) (hp x)
    exact forward_step j k hopen hleft x (hk x).1 L hL he
  let D : TopologicalSpace.Opens V := ⟨Set.range j, hopen.isOpen_range⟩
  let e : Ω ≃ D := Equiv.ofInjective j hinj
  have hsymm : (Subtype.val : Ω → Y) ∘ e.symm = k ∘ (Subtype.val : D → V) := by
    funext z
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [Function.comp_apply, e.symm_apply_apply]
    exact (hleft x).symm
  have h₁ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ e :=
    (ContMDiff.subtypeVal_comp_iff D e).mp hj
  have h₂ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ e.symm := by
    apply (ContMDiff.subtypeVal_comp_iff Ω e.symm).mp
    rw [hsymm]
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    exact (hk x).1.comp (e x) (contMDiff_subtype_val (e x))
  exact ⟨hj, D, ⟨e, h₁, h₂⟩, rfl, fun _ => rfl⟩

end DifferentialGeometry.PDE.RicciFlow
end
