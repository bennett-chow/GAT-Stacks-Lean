/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Smoothness of a map solving `f(p, F(p, x)) = g(p, x)` (parametrised local inverse)

Let `f, g : P × X → M` be maps into a manifold `M` modelled on `E`, with
`dim X = dim E` and `P`, `X`, `E` finite-dimensional, and let `F : P × X → X` satisfy
`f(p, F(p, x)) = g(p, x)` near `q₀`. If `f` is `C^∞` at `(p₀, F q₀)` with injective partial
derivative in `x` there, `g` is `C^∞` at `q₀`, and `f(p, ·)` is injective on the slices of a
neighbourhood `T` of `(p₀, F q₀)` containing the points `(p, F(p, x))`, then `F` is `C^∞` at `q₀`
(`contDiffAt_of_param_comp_eq`). No continuity of `F` is assumed: by the inverse function
theorem for `(p, x) ↦ (p, f(p, x))` (read in a chart of `M`) there is a smooth local solution
`G` with `G(q₀) = F(q₀)`, and the slice injectivity on `T` identifies `F` with `G` near `q₀`.

* `blockEquiv`: `(dp, dx) ↦ (dp, A(dp, dx))` is a linear equivalence when `A(0, ·)` is injective
  and `dim X = dim E`;
* `contDiffAt_of_param_comp_eq_of_contDiffAt`: the normed-space core;
* `contDiffAt_of_param_comp_eq`: the manifold form;
* `contDiffAt_of_comp_eq`: the form without parameter;
* `eventually_forall_mem_of_forall_nhds`: a local-uniform eventual property holds uniformly on
  compacta;
* `eventually_pos_of_uniform_approx`: functions uniformly close on `S × sphere` to a continuous
  positive function on a compact `S × sphere` are eventually positive there.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold.ParamLocalInverse

section Linear

variable {P X E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
/-- The block map `(dp, dx) ↦ (dp, A(dp, dx))` is injective when `A(0, ·)` is. -/
theorem blockMap_injective (A : P × X →L[ℝ] E)
    (hA : Injective (A.comp (ContinuousLinearMap.inr ℝ P X))) :
    Injective ((ContinuousLinearMap.fst ℝ P X).prod A) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have h1 : v.1 = 0 := congrArg Prod.fst hv
  have h2 : A v = 0 := congrArg Prod.snd hv
  have hv' : v = (0, v.2) := Prod.ext h1 rfl
  have h3 : A.comp (ContinuousLinearMap.inr ℝ P X) v.2 = 0 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← hv', h2]
  have h4 : v.2 = 0 := hA (h3.trans (map_zero _).symm)
  exact Prod.ext h1 h4

/-- **The block equivalence** `(dp, dx) ↦ (dp, A(dp, dx))`, for `A(0, ·)` injective and
`dim X = dim E`. -/
def blockEquiv (A : P × X →L[ℝ] E) (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (hA : Injective (A.comp (ContinuousLinearMap.inr ℝ P X))) : (P × X) ≃L[ℝ] (P × E) :=
  (LinearEquiv.ofBijective (((ContinuousLinearMap.fst ℝ P X).prod A :
      (P × X) →L[ℝ] (P × E)) : (P × X) →ₗ[ℝ] (P × E))
    ⟨blockMap_injective A hA,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_prod, Module.finrank_prod, hdim])).mp
        (blockMap_injective A hA)⟩).toContinuousLinearEquiv

theorem blockEquiv_coe (A : P × X →L[ℝ] E) (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (hA : Injective (A.comp (ContinuousLinearMap.inr ℝ P X))) :
    ((blockEquiv A hdim hA : (P × X) ≃L[ℝ] (P × E)) : (P × X) →L[ℝ] (P × E)) =
      (ContinuousLinearMap.fst ℝ P X).prod A :=
  ContinuousLinearMap.ext fun _ => rfl

end Linear

section Core

variable {P X E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Parametrised local inverse, normed-space core.** If `φ(p, F(p, x)) = γ(p, x)` near `q₀`,
with `φ` smooth at `(p₀, F q₀)` and injective partial derivative in `x` there, `γ` smooth at
`q₀`, `dim X = dim E`, and `φ(p, ·)` injective on the slices of a neighbourhood `T` of
`(p₀, F q₀)` containing the points `(p, F(p, x))` near `q₀`, then `F` is smooth at `q₀`. -/
theorem contDiffAt_of_param_comp_eq_of_contDiffAt
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E) {φ γ : P × X → E} {F : P × X → X}
    {q₀ : P × X} {T : Set (P × X)} (hφ : ContDiffAt ℝ ∞ φ (q₀.1, F q₀))
    (hγ : ContDiffAt ℝ ∞ γ q₀)
    (hd : Injective ((fderiv ℝ φ (q₀.1, F q₀)).comp (ContinuousLinearMap.inr ℝ P X)))
    (hT : T ∈ 𝓝 (q₀.1, F q₀))
    (hinj : ∀ p x y, (p, x) ∈ T → (p, y) ∈ T → φ (p, x) = φ (p, y) → x = y)
    (hF : ∀ᶠ q in 𝓝 q₀, (q.1, F q) ∈ T ∧ φ (q.1, F q) = γ q) :
    ContDiffAt ℝ ∞ F q₀ := by
  set q₁ : P × X := (q₀.1, F q₀) with hq₁
  set Φ : P × X → P × E := fun q => (q.1, φ q) with hΦdef
  have hΦ : ContDiffAt ℝ ∞ Φ q₁ := contDiffAt_fst.prodMk hφ
  have hφd : HasFDerivAt φ (fderiv ℝ φ q₁) q₁ :=
    (hφ.differentiableAt (by simp)).hasFDerivAt
  set e := blockEquiv (fderiv ℝ φ q₁) hdim hd with he
  have hΦd : HasFDerivAt Φ ((e : (P × X) ≃L[ℝ] (P × E)) : (P × X) →L[ℝ] (P × E)) q₁ := by
    rw [he, blockEquiv_coe]
    exact hasFDerivAt_fst.prodMk hφd
  have hs : HasStrictFDerivAt Φ ((e : (P × X) ≃L[ℝ] (P × E)) : (P × X) →L[ℝ] (P × E)) q₁ :=
    hΦ.hasStrictFDerivAt' hΦd (by simp)
  set h := hs.toOpenPartialHomeomorph Φ with hh
  have hcoe : (h : P × X → P × E) = Φ := rfl
  have hsrc : q₁ ∈ h.source := hs.mem_toOpenPartialHomeomorph_source
  have htgt : Φ q₁ ∈ h.target := hs.image_mem_toOpenPartialHomeomorph_target
  have hleft : h.symm (Φ q₁) = q₁ := by
    rw [← hcoe]
    exact h.left_inv hsrc
  have hsymm : ContDiffAt ℝ ∞ h.symm (Φ q₁) := by
    refine h.contDiffAt_symm (f₀' := e) htgt ?_ ?_
    · rw [hleft, hcoe]
      exact hΦd
    · rw [hleft, hcoe]
      exact hΦ
  have h0 := hF.self_of_nhds
  set Γ : P × X → P × E := fun q => (q.1, γ q) with hΓdef
  have hΓ0 : Γ q₀ = Φ q₁ := by
    simp only [hΓdef, hΦdef, hq₁]
    rw [h0.2]
  have hΓ : ContDiffAt ℝ ∞ Γ q₀ := contDiffAt_fst.prodMk hγ
  set G : P × X → X := fun q => (h.symm (Γ q)).2 with hGdef
  have hG : ContDiffAt ℝ ∞ G q₀ := by
    have hs' : ContDiffAt ℝ ∞ h.symm (Γ q₀) := by rw [hΓ0]; exact hsymm
    exact contDiffAt_snd.comp q₀ (hs'.comp q₀ hΓ)
  have hcont : ContinuousAt (fun q => h.symm (Γ q)) q₀ := by
    have hs' : ContinuousAt h.symm (Γ q₀) := by rw [hΓ0]; exact hsymm.continuousAt
    exact hs'.comp hΓ.continuousAt
  have hval : h.symm (Γ q₀) = q₁ := by rw [hΓ0, hleft]
  have hTev : ∀ᶠ q in 𝓝 q₀, h.symm (Γ q) ∈ T := by
    have := hcont.preimage_mem_nhds (by rw [hval]; exact hT)
    exact this
  have htev : ∀ᶠ q in 𝓝 q₀, Γ q ∈ h.target := by
    have := hΓ.continuousAt.preimage_mem_nhds
      (h.open_target.mem_nhds (by rw [hΓ0]; exact htgt))
    exact this
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [hF, hTev, htev] with q hq hqT hqt
  have hr : Φ (h.symm (Γ q)) = Γ q := by
    rw [← hcoe]
    exact h.right_inv hqt
  have hr1 : (h.symm (Γ q)).1 = q.1 := by
    have := congrArg Prod.fst hr
    exact this
  have hr2 : φ (h.symm (Γ q)) = γ q := by
    have := congrArg Prod.snd hr
    exact this
  have hpair : h.symm (Γ q) = (q.1, G q) := Prod.ext hr1 rfl
  rw [hpair] at hqT hr2
  exact (hinj q.1 (F q) (G q) hq.1 hqT (hq.2.trans hr2.symm))

end Core

section Manifold

variable {P X E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
/-- The manifold derivative of a map from a normed space into a manifold modelled on a normed
space is the derivative of its chart read at the image point. -/
theorem mfderiv_eq_fderiv_extChartAt {f : X → M} {x : X}
    (hf : MDifferentiableAt 𝓘(ℝ, X) 𝓘(ℝ, E) f x) :
    mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) f x = fderiv ℝ (extChartAt 𝓘(ℝ, E) (f x) ∘ f) x := by
  rw [hf.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ, id_eq]
  exact ContinuousLinearMap.ext fun v => rfl

/-- **Parametrised local inverse on a manifold** (generic). Let `f, g : P × X → M`, `M`
modelled on `E` with `dim X = dim E`, and `F : P × X → X` with `f(p, F(p, x)) = g(p, x)` and
`(p, F(p, x)) ∈ T` near `q₀`. If `f` is smooth at `(p₀, F q₀)` with injective derivative of
`f(p₀, ·)` at `F q₀`, `g` is smooth at `q₀`, `T` is a neighbourhood of `(p₀, F q₀)` and
`f(p, ·)` is injective on the slices of `T`, then `F` is smooth at `q₀`. -/
theorem contDiffAt_of_param_comp_eq
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E) {f g : P × X → M} {F : P × X → X}
    {q₀ : P × X} {T : Set (P × X)}
    (hf : ContMDiffAt 𝓘(ℝ, P × X) 𝓘(ℝ, E) ∞ f (q₀.1, F q₀))
    (hg : ContMDiffAt 𝓘(ℝ, P × X) 𝓘(ℝ, E) ∞ g q₀)
    (hd : Injective (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) (fun x => f (q₀.1, x)) (F q₀)))
    (hT : T ∈ 𝓝 (q₀.1, F q₀))
    (hinj : ∀ p x y, (p, x) ∈ T → (p, y) ∈ T → f (p, x) = f (p, y) → x = y)
    (hF : ∀ᶠ q in 𝓝 q₀, (q.1, F q) ∈ T ∧ f (q.1, F q) = g q) :
    ContDiffAt ℝ ∞ F q₀ := by
  set q₁ : P × X := (q₀.1, F q₀) with hq₁
  set m : M := f q₁ with hm
  have h0 := hF.self_of_nhds
  have hgm : g q₀ = m := h0.2.symm
  set φ : P × X → E := extChartAt 𝓘(ℝ, E) m ∘ f with hφdef
  set γ : P × X → E := extChartAt 𝓘(ℝ, E) m ∘ g with hγdef
  have hφ : ContDiffAt ℝ ∞ φ q₁ :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := m)).comp q₁ hf).contDiffAt
  have hγ : ContDiffAt ℝ ∞ γ q₀ := by
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) m) (g q₀) := by
      rw [hgm]; exact contMDiffAt_extChartAt
    exact (hc.comp q₀ hg).contDiffAt
  -- the partial derivative
  have hsl : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun x => f (q₀.1, x)) (F q₀) :=
    hf.comp (F q₀) (contMDiffAt_const.prodMk_space contMDiffAt_id)
  have hφd : HasFDerivAt φ (fderiv ℝ φ q₁) q₁ := (hφ.differentiableAt (by simp)).hasFDerivAt
  have hpart : (fderiv ℝ φ q₁).comp (ContinuousLinearMap.inr ℝ P X) =
      fderiv ℝ (fun x => φ (q₀.1, x)) (F q₀) := by
    have h1 : HasFDerivAt (fun x : X => ((q₀.1, x) : P × X))
        (ContinuousLinearMap.inr ℝ P X) (F q₀) := hasFDerivAt_prodMk_right _ _
    exact ((hφd.comp (F q₀) h1).fderiv).symm
  have hd' : Injective ((fderiv ℝ φ q₁).comp (ContinuousLinearMap.inr ℝ P X)) := by
    rw [hpart]
    have := mfderiv_eq_fderiv_extChartAt (hsl.mdifferentiableAt (by simp))
    rw [this] at hd
    exact hd
  -- the shrunk neighbourhood
  have hsrc : f ⁻¹' (extChartAt 𝓘(ℝ, E) m).source ∈ 𝓝 q₁ :=
    hf.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source m).mem_nhds (mem_extChartAt_source m))
  have hgsrc : g ⁻¹' (extChartAt 𝓘(ℝ, E) m).source ∈ 𝓝 q₀ :=
    hg.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source m).mem_nhds (by rw [hgm]; exact mem_extChartAt_source m))
  refine contDiffAt_of_param_comp_eq_of_contDiffAt
    (T := T ∩ f ⁻¹' (extChartAt 𝓘(ℝ, E) m).source) hdim hφ hγ hd' (inter_mem hT hsrc) ?_ ?_
  · intro p x y hx hy hxy
    exact hinj p x y hx.1 hy.1 ((extChartAt 𝓘(ℝ, E) m).injOn hx.2 hy.2 hxy)
  · filter_upwards [hF, hgsrc] with q hq hqg
    refine ⟨⟨hq.1, ?_⟩, ?_⟩
    · rw [mem_preimage, hq.2]; exact hqg
    · simp only [hφdef, hγdef, Function.comp_apply, hq.2]

/-- **Local inverse on a manifold, without parameter** (generic). Let `f, g : X → M`, `M`
modelled on `E` with `dim X = dim E`, and `F : X → X` with `F x ∈ T` and `f (F x) = g x` near
`x₀`. If `f` is smooth at `F x₀` with injective derivative there, `g` is smooth at `x₀`, `T` is
a neighbourhood of `F x₀` and `f` is injective on `T`, then `F` is smooth at `x₀`. -/
theorem contDiffAt_of_comp_eq
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E) {f g : X → M} {F : X → X} {x₀ : X}
    {T : Set X} (hf : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ f (F x₀))
    (hg : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ g x₀)
    (hd : Injective (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) f (F x₀))) (hT : T ∈ 𝓝 (F x₀))
    (hinj : InjOn f T) (hF : ∀ᶠ x in 𝓝 x₀, F x ∈ T ∧ f (F x) = g x) :
    ContDiffAt ℝ ∞ F x₀ := by
  have hf' : ContMDiffAt 𝓘(ℝ, ℝ × X) 𝓘(ℝ, E) ∞ (fun q : ℝ × X => f q.2) ((0 : ℝ), F x₀) :=
    hf.comp ((0 : ℝ), F x₀) contDiffAt_snd.contMDiffAt
  have hg' : ContMDiffAt 𝓘(ℝ, ℝ × X) 𝓘(ℝ, E) ∞ (fun q : ℝ × X => g q.2) ((0 : ℝ), x₀) :=
    hg.comp ((0 : ℝ), x₀) contDiffAt_snd.contMDiffAt
  have hmain : ContDiffAt ℝ ∞ (fun q : ℝ × X => F q.2) ((0 : ℝ), x₀) := by
    refine contDiffAt_of_param_comp_eq (P := ℝ) (f := fun q => f q.2) (g := fun q => g q.2)
      (F := fun q : ℝ × X => F q.2) (q₀ := ((0 : ℝ), x₀))
      (T := univ ×ˢ T) hdim hf' hg' hd (prod_mem_nhds univ_mem hT) ?_ ?_
    · intro p x y hx hy hxy
      exact hinj hx.2 hy.2 hxy
    · have hc : Tendsto (Prod.snd : ℝ × X → X) (𝓝 ((0 : ℝ), x₀)) (𝓝 x₀) :=
        continuous_snd.continuousAt
      filter_upwards [hc.eventually hF] with q hq
      exact ⟨⟨mem_univ _, hq.1⟩, hq.2⟩
  have hin : ContDiffAt ℝ ∞ (fun x : X => ((0 : ℝ), x)) x₀ :=
    contDiffAt_const.prodMk contDiffAt_id
  exact hmain.comp x₀ hin

end Manifold

section Uniform

/-- **A locally uniform eventual property holds uniformly on compacta** (generic): if every
point of a compact `K` has a neighbourhood on which `P k` eventually holds, then eventually
`P k` holds on `K`. -/
theorem eventually_forall_mem_of_forall_nhds {Y ι : Type*} [TopologicalSpace Y] {l : Filter ι}
    {K : Set Y} (hK : IsCompact K) {P : ι → Y → Prop}
    (h : ∀ x ∈ K, ∃ N ∈ 𝓝 x, ∀ᶠ k in l, ∀ y ∈ N, P k y) : ∀ᶠ k in l, ∀ y ∈ K, P k y := by
  refine hK.induction_on (p := fun S => ∀ᶠ k in l, ∀ y ∈ S, P k y) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ _ hy => absurd hy (notMem_empty _)
  · intro s t hst ht
    exact ht.mono fun k hk y hy => hk y (hst hy)
  · intro s t hs ht
    exact (hs.and ht).mono fun k hk y hy => hy.elim (hk.1 y) (hk.2 y)
  · intro x hx
    obtain ⟨N, hN, hk⟩ := h x hx
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hk⟩

/-- **Uniform approximation of a positive function** (generic): if `Φ` is continuous and
positive on `S × sphere 0 1` with `S` compact, and `Φ_k → Φ` uniformly there, then `Φ_k` is
eventually positive there. -/
theorem eventually_pos_of_uniform_approx {Y V ι : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {l : Filter ι} {S : Set Y}
    (hS : IsCompact S) {Φk : ι → Y → V → ℝ} {Φ : Y → V → ℝ}
    (hconv : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in l, ∀ y ∈ S, ∀ v ∈ Metric.sphere (0 : V) 1, |Φk k y v - Φ y v| ≤ ε)
    (hcont : ContinuousOn (fun q : Y × V => Φ q.1 q.2) (S ×ˢ Metric.sphere (0 : V) 1))
    (hpos : ∀ y ∈ S, ∀ v ∈ Metric.sphere (0 : V) 1, 0 < Φ y v) :
    ∀ᶠ k in l, ∀ y ∈ S, ∀ v ∈ Metric.sphere (0 : V) 1, 0 < Φk k y v := by
  rcases (S ×ˢ Metric.sphere (0 : V) 1).eq_empty_or_nonempty with he | hne
  · exact Eventually.of_forall fun k y hy v hv =>
      absurd (he ▸ (mk_mem_prod hy hv : (y, v) ∈ S ×ˢ Metric.sphere (0 : V) 1))
        (notMem_empty _)
  obtain ⟨q₀, hq₀, hmin⟩ := (hS.prod (isCompact_sphere (0 : V) 1)).exists_isMinOn hne hcont
  have hm : 0 < Φ q₀.1 q₀.2 := hpos _ hq₀.1 _ hq₀.2
  filter_upwards [hconv _ (half_pos hm)] with k hk y hy v hv
  have h1 : Φ q₀.1 q₀.2 ≤ Φ y v := hmin (mk_mem_prod hy hv)
  have h2 := (abs_le.mp (hk y hy v hv)).1
  linarith

end Uniform

end RicciFlow.Analysis.Manifold.ParamLocalInverse
