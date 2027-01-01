/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLeviInjection
import OriginalDiscChartAnalyticSources

/-! # Projective immersion from the pole charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

/-- The regular patches and the positive projective reference
form give the normalized immersion atlas used by all projections.
Use the actual complex chart transitions on the compact model. -/
def nativeDiscProjectiveImmersionContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β : Type*} [Fintype β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    ∀ {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] (m : X → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
      [∀ y, IsLocalHom (ε y)] (T : X → OpenPartialHomeomorph X E)
      (U : X → Set E) (k : X → β),
      (∀ p, p ∈ (T p).source ∧ IsOpen (U p) ∧ U p ⊆ (T p).target ∧ T p p ∈ U p) →
      (∀ p q, ∀ x ∈ (T p).source, x ∈ (T q).source →
        DifferentiableAt ℂ (T q ∘ (T p).symm) (T p x)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) z (k p)) →
      let W := fun p z j => nativeDiscPatchEval 𝒜 i (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) (v (k p))
        (Away.isLocalizationElem (hv (k p)) (hv j)) z
      (∀ p, ∀ w, w ≠ 0 →
        0 < nativeDiscLevi (fun z => Real.log (∑ j, ‖W p z j‖ ^ 2)) (T p p) w) →
      nativeDiscImmersionAtlas T U W k

private lemma disc_change_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (f g : E → E) (x : E)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] id) : (fderiv ℂ f x).det ≠ 0 := by
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x hg hf, fderiv_id] at hd
  have hm : (fderiv ℂ g (f x)).det * (fderiv ℂ f x).det = 1 := by
    change LinearMap.det (fderiv ℂ g (f x)).toLinearMap *
      LinearMap.det (fderiv ℂ f x).toLinearMap = _
    rw [← LinearMap.det_comp]
    change ((fderiv ℂ g (f x)).comp (fderiv ℂ f x)).det = _
    rw [hd]
    exact LinearMap.det_id
  exact right_ne_zero_of_mul_eq_one hm

/-- Use one degree-one ratio for the entire change of frame.
Both charts evaluate at the same point throughout the overlap. -/
theorem native_disc_projective_immersion : nativeDiscProjectiveImmersionContract 𝒜 := by
  intro M i β _ v hv X E _ _ _ _ m ε _ T U k hu ht hr W hlev p
  obtain ⟨hp, ho, hs, hz⟩ := hu p
  obtain ⟨ha, h₁, h₂⟩ := native_disc_regular_lifts 𝒜 i v hv (m ∘ (T p).symm)
    (fun z => ε ((T p).symm z)) (U p) (k p) ho (hr p)
  refine ⟨hp, ho, hs, hz, ha, h₁, native_disc_levi_injection (W p) (T p p) (ha _ hz)
    ⟨k p, fun h => one_ne_zero ((h₁ _ hz).symm.trans h)⟩ (hlev p), ?_⟩
  intro x hx hxp
  let ψ := T x ∘ (T p).symm
  let a := fun z => W p z (k x)
  have hψ : ψ (T p x) = T x x := congrArg (T x) ((T p).left_inv hx)
  have hd : DifferentiableAt ℂ ψ (T p x) := ht _ _ _ hx (hu x).1
  have he : ∀ᶠ z in 𝓝 (T p x), z ∈ U p ∧ (T p).symm z ∈ (T x).source ∧ ψ z ∈ U x := by
    have h₃ : Tendsto (T p).symm (𝓝 (T p x)) (𝓝 x) := by
      simpa only [(T p).left_inv hx] using
        ((T p).symm.continuousAt (hs hxp)).tendsto
    exact (ho.eventually_mem hxp).and ((h₃.eventually
      ((T x).open_source.eventually_mem (hu x).1)).and
        (hd.continuousAt.eventually ((hu x).2.1.eventually_mem (hψ.symm ▸ (hu x).2.2.2))))
  have hreg (z) (hm : (T p).symm z ∈ (T x).source) (hn : ψ z ∈ U x) :
      i (m ((T p).symm z)) ∈ Proj.basicOpen 𝒜 (v (k x)) := by
    have h := (hr x (ψ z) hn).1.self_of_nhds
    simpa only [Function.comp_apply, ψ, (T x).left_inv hm] using h
  let π₀ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : β => ℂ) (k x)
  refine ⟨a, ψ, π₀.differentiableAt.comp _ (ha _ hxp).differentiableAt,
    hd, (h₂ _ hxp (k x)).1.mpr
      (hreg _ he.self_of_nhds.2.1 he.self_of_nhds.2.2), ?_, hψ, ?_⟩
  · apply disc_change_det ψ (T p ∘ (T x).symm) _ hd
    · rw [hψ]
      exact ht _ _ _ (hu x).1 hx
    filter_upwards [he] with z h
    simp only [Function.comp_apply, ψ, (T x).left_inv h.2.1, (T p).right_inv (hs h.1), id]
  filter_upwards [he] with z h
  funext j
  have H := hreg z h.2.1 h.2.2
  let w := fun y => nativeDiscPatchEval 𝒜 i m ε (v (k x))
    (Away.isLocalizationElem (hv (k x)) (hv j)) y
  change W p z j = a z * w ((T x).symm (T x ((T p).symm z)))
  rw [(T x).left_inv h.2.1]
  have hw : w ((T p).symm z) =
      nativeDiscProjValue 𝒜 i (m ((T p).symm z)) (ε ((T p).symm z)) (hv (k x)) H (hv j) := by
    simp only [w, nativeDiscPatchEval, dite_eq_left H, nativeDiscProjValue]
  rw [hw]
  exact (h₂ z h.1 (k x)).2 H j

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_projective_immersion))

end DifferentialGeometry.PDE.RicciFlow
end
