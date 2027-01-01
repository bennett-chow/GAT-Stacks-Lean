/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingAtlas
import OriginalDiscMarkingSeparateSources

/-! # Marked graph charts from resolution data -/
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

/-- On the supplied resolution, construct the exact sampling
graph charts for the normalized marking from its projective ratios. -/
def nativeDiscIsoMarkingAtlasContract : Prop :=
  ∀ {τ : Type*} {B : Type} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ]
    (v : β → A) (hv : ∀ l, v l ∈ 𝒜 1) (w : γ → B) (hw : ∀ l, w l ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M : Scheme.{0}} [IsIntegral M] (i : M ⟶ Proj 𝒜) [IsClosedImmersion i]
      (p : M ⟶ Proj ℬ)
      {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
      (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)], nativeDiscLocalValues m ε →
    (∀ W : M.Opens, IsAffineOpen W →
      ∃ _ : Algebra ℂ Γ(M, W), ∃ e : {v : Y // m v ∈ W} → Γ(M, W) →ₐ[ℂ] ℂ,
        Function.Bijective e ∧
        ∀ v s, e v s = ε v.val (M.presheaf.germ W (m v.val) v.property s)) →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y)
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (o : Y → β) (b : Y → γ),
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
    (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
      (fun y => ε ((c p).symm y)) z (o p)) →
    (∀ y, nativeDiscRegularPatch ℬ p w hw (m ∘ (c y).symm)
      (fun z => ε ((c y).symm z)) (c y y) (b y)) →
    (∀ p, ∀ z ∈ U p, ∃ (V : M.Opens) (hV : m ((c p).symm z) ∈ V)
      (d : ℕ) (u : Fin d → Γ(M, V)) (F : (Fin d → ℂ) → E),
      let t := fun y => (c p).symm y
      let ξ := fun y (hy : m (t y) ∈ V) l =>
        ε (t y) (M.presheaf.germ V (m (t y)) hy (u l))
      DifferentiableAt ℂ F (ξ z hV) ∧
        ∀ᶠ y in 𝓝 z, ∀ hy : m (t y) ∈ V, F (ξ y hy) = y) →
    ∀ F : Y → γ → γ → ℂ, Continuous F →
    (∀ y k, (F y k k ≠ 0 ↔ p (m y) ∈ Proj.basicOpen ℬ (w k)) ∧
      ∀ h : p (m y) ∈ Proj.basicOpen ℬ (w k), ∀ l,
        F y l k / F y k k = nativeDiscProjValue ℬ p (m y) (ε y) (hw k) h (hw l)) →
    (∀ y k, F y k k ≠ 0 → nativeDiscProjector (fun l => F y l k / F y k k) = F y) →
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    let : MetricSpace Y := MetricSpace.ofT0PseudoMetricSpace Y
    ∀ t, nativeMarkedGraphCharts F t

/-- Construct the source projector from the regular patches.
Use its injectivity for compact separation and the prescribed
target projector only for the frozen coordinates. -/
theorem native_disc_iso_marking_atlas : nativeDiscIsoMarkingAtlasContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β γ _ _ _ v hv w hw had hbw M _ i _ p Y _ _ _ _ m ε _ hm hcov
    E _ _ _ _ _ h c U o b hc hu hi hp hξ F hF hf hnorm
  have hi₀ := fun a => hi a _ (hu a).2.2.2
  have hc₀ := fun a => (hu a).1
  have h₁ (a : Y) : i (m a) ∈ Proj.basicOpen 𝒜 (v (o a)) := by
    simpa only [Function.comp_apply, (c a).left_inv (hc₀ a)] using (hi₀ a).1.self_of_nhds
  have h₂ (a : Y) : p (m a) ∈ Proj.basicOpen ℬ (w (b a)) := by
    simpa only [Function.comp_apply, (c a).left_inv (hc₀ a)] using (hp a).1.self_of_nhds
  obtain ⟨G, ⟨hg, hchart, hr⟩, _⟩ := native_disc_iso_projector 𝒜 i v hv m ε c U o hc hu hi
  have hsep := native_disc_iso_marking_separate 𝒜 i v hv had m ε (by
    intro W hW
    obtain ⟨alg, e, hbij, he⟩ := hcov W hW
    exact ⟨alg, e, hbij.1, he⟩) c o hc₀ hi₀
  have hinj : Function.Injective G := by
    intro x y he
    have hy := (hr x (o x)).1.mpr (h₁ x)
    rw [he] at hy
    have hy' := (hr y (o x)).1.mp hy
    refine hsep x y (o x) (h₁ x) hy' ?_
    intro l
    rw [← (hr x _).2 (h₁ x), ← (hr y _).2 hy', he]
  have hrec (y : Y) (k : β) (hk : G y k k ≠ 0) :
      nativeDiscProjector (fun l => G y l k / G y k k) = G y := by
    have he := hchart y _ (hu y).2.2.2
    rw [(c y).left_inv (hc₀ y)] at he
    have hl := native_disc_regular_lifts 𝒜 i v hv (m ∘ (c y).symm)
      (fun z => ε ((c y).symm z)) (U y) (o y) (hu y).2.1 (hi y)
    have hn := (hl.2.1 _ (hu y).2.2.2).trans_ne one_ne_zero
    rw [he] at hk ⊢
    exact (native_disc_marking_column _ k (((native_disc_projector _ (o y) hn).2.2.1 k).mp hk)).1
  have hloc := native_disc_iso_marking_locus 𝒜 ℬ v hv w hw had hbw i p m ε hm (by
    intro W hW
    obtain ⟨alg, e, hbij, he⟩ := hcov W hW
    exact ⟨alg, e, hbij.2, he⟩) c o b hc₀ hi₀ hp
  have hdist := native_disc_iso_marking_inverse 𝒜 i v hv had m ε h c U o hm.1 hc hu hi hξ
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  let : MetricSpace Y := MetricSpace.ofT0PseudoMetricSpace Y
  refine native_disc_iso_marking_graph G F hg.continuous hinj hF ?_
  intro a
  let W := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v (o a)) ⊓ p ⁻¹ᵁ Proj.basicOpen ℬ (w (b a))
  let O := {y | m y ∈ W}
  obtain ⟨hO, d, I, J, φ, S, hφ, he, hS⟩ := hloc a (o a) (b a) ⟨h₁ a, h₂ a⟩
  refine ⟨o a, b a, d, I, J, φ, O, S, hO, hφ, ?_, hS, ?_⟩
  · intro y hy
    obtain ⟨hI, hJ⟩ := he y hy
    have hn := (hr y (o a)).1.mpr hy.1
    have hn' := (hf y (b a)).1.mpr hy.2
    have hi' := fun l => (hI l).trans ((hr y _).2 hy.1 l).symm
    have hj' := fun l => (hJ l).trans ((hf y _).2 hy.2 l).symm
    refine ⟨?_, ?_, hn', ?_, hj'⟩
    · rw [hi', div_self hn]
      exact one_ne_zero
    · exact (congrArg nativeDiscProjector (funext hi')).trans (hrec y (o a) hn)
    exact (congrArg nativeDiscProjector (funext hj')).trans (hnorm y (b a) hn')
  obtain ⟨V, hV, hsub, _, H, hH, hD⟩ := hdist a
  let ψ := fun y (l : {l : β // l ≠ o a}) => nativeDiscPatchEval 𝒜 i (m ∘ (c a).symm)
    (fun z => ε ((c a).symm z)) (v (o a))
    (Away.isLocalizationElem (hv (o a)) (hv l)) (c a y)
  refine ⟨O ∩ V, inter_mem hO hV, H, hH,
    native_disc_marking_atlas φ ψ (fun l => I l.val) O V H hH ?_ hD⟩
  intro y hy l
  rw [(he y hy.1).1 l.val]
  have hleft := (c a).left_inv (hsub hy.2)
  change nativeDiscPatchEval 𝒜 i m ε (v (o a))
    (Away.isLocalizationElem (hv (o a)) (hv l)) ((c a).symm (c a y)) = _
  rw [hleft]
  unfold nativeDiscPatchEval
  rw [dite_eq_left (show i (m y) ∈ Proj.basicOpen 𝒜 (v (o a)) from hy.1.1)]
  rfl

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_marking_atlas))

end DifferentialGeometry.PDE.RicciFlow
end
