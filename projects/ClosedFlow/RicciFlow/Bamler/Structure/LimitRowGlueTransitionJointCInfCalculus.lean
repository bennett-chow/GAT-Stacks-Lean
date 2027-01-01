/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowGramSmoothProof

/-! # Calculus for space-time reads: mixed coefficients and the chain rule

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a), (b)), gluing of the chartwise maps.

For a map `Ψ : ℝ × V → M` into a manifold and a metric `G` on `M`:

* `contDiffAt_timeCoefficient_partial`: if `Ψ` is jointly smooth and `g` is a smooth metric
  family, the mixed coefficient `(σ, z, v) ↦ g(τ + σ)(∂_σ Ψ, d_z Ψ v)(Ψ(σ, z))` is smooth;
* `spaceCoefficient_eq_comp`, `timeCoefficient_eq_comp`: if `Ψ(σ, z) = Ψ'(σ, F(σ, z))` near
  `q`, the spatial and mixed coefficients of `Ψ` at `q` are those of `Ψ'` at `(σ, F q)` along
  `d_z F` and `∂_σ F`: `G(∂_σ Ψ, d_z Ψ v) = G(∂_σ Ψ', d_z Ψ' (d_z F v)) +
  G(d_z Ψ' (∂_σ F), d_z Ψ' (d_z F v))`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature Bundle
open Bamler Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure

section Joint

variable {V E M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- **The time differential of a jointly smooth map is a smooth section.** For
`F : ℝ × V → M` smooth at `p₀`, `p ↦ (F p, ∂_σ F(·, p.2)(p.1))` is smooth at `p₀` as a section
of `Hom(ℝ, TM)` along `F`. -/
theorem contMDiffAt_partial_time_mfderiv {F : ℝ × V → M} {p₀ : ℝ × V}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) ∞ F p₀) :
    ContMDiffAt 𝓘(ℝ, ℝ × V) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ →L[ℝ] E)) ∞
      (fun p => (⟨F p, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => F (σ, p.2)) p.1⟩ :
        TotalSpace (ℝ →L[ℝ] E)
          (fun m => Bundle.Trivial M ℝ m →L[ℝ] TangentSpace 𝓘(ℝ, E) m))) p₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨hF, ?_⟩
  have hpr : ContMDiffAt (𝓘(ℝ, ℝ × V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × V) ∞
      (fun x : (ℝ × V) × ℝ => (x.2, x.1.2)) (p₀, p₀.1) :=
    contMDiffAt_snd.prodMk_space ((contDiff_snd.contMDiff.contMDiffAt).comp _ contMDiffAt_fst)
  have hu : ContMDiffAt (𝓘(ℝ, ℝ × V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (Function.uncurry fun (p : ℝ × V) (σ : ℝ) => F (σ, p.2)) (p₀, p₀.1) :=
    hF.comp (p₀, p₀.1) hpr
  have hd := ContMDiffAt.mfderiv (fun (p : ℝ × V) (σ : ℝ) => F (σ, p.2)) (fun p => p.1) hu
    contDiff_fst.contMDiff.contMDiffAt (m := ∞) (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [] with y
  refine ContinuousLinearMap.ext fun v => ?_
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def]
  rfl

/-- **Joint smoothness of the mixed coefficient along a jointly smooth map.** For a smooth
metric family `g`, an open set `T` of regular times and `F : ℝ × V → M` smooth at `p₀` with
`τ + p₀.1 ∈ T`, the function `(σ, z, v) ↦ g(τ + σ)(∂_σ F, d_z F v)(F(σ, z))` is smooth at
`(p₀, v₀)` for every `v₀`. -/
theorem contDiffAt_timeCoefficient_partial {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} (hG : MetricFamilySmoothOn D g)
    {T : Set ℝ} (hT : IsOpen T) (hTD : T ⊆ D.regular) (τ : ℝ)
    {F : ℝ × V → M} {p₀ : ℝ × V} (hF : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) ∞ F p₀)
    (hp₀ : τ + p₀.1 ∈ T) (v₀ : V) :
    ContDiffAt ℝ ∞ (fun x : ℝ × V × V => (g (τ + x.1)).inner (F (x.1, x.2.1))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => F (σ, x.2.1)) x.1 1)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => F (x.1, z)) x.2.1 x.2.2)) (p₀.1, p₀.2, v₀) := by
  have hDt := contMDiffAt_partial_time_mfderiv hF
  have hDz := contMDiffAt_partial_mfderiv hF
  have hsec := MetricFamilySmoothOn.metricCLMSection_contMDiffOn hG hTD
  have hsecAt := hsec.contMDiffAt ((hT.prod isOpen_univ).mem_nhds
    (⟨hp₀, mem_univ _⟩ : (τ + p₀.1, F p₀) ∈ T ×ˢ (univ : Set M)))
  have hτ : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × V => τ + q.1) p₀ :=
    (contDiff_const.add contDiff_fst).contMDiff.contMDiffAt
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × V => (τ + q.1, F q)) p₀ :=
    hτ.prodMk hF
  have hG' : ContMDiffAt 𝓘(ℝ, ℝ × V)
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × V => (⟨F q, (g (τ + q.1)).inner (F q)⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))) p₀ :=
    hsecAt.comp p₀ hmap
  have hB := hG'.clm_bundle_bilinearComp
    (U₁ := TangentSpace 𝓘(ℝ, E)) (U₂ := TangentSpace 𝓘(ℝ, E)) (U₃ := Bundle.Trivial M ℝ)
    (U₄ := Bundle.Trivial M ℝ) (U₅ := Bundle.Trivial M V) hDt hDz
  have h := (contMDiffAt_totalSpace.mp hB).2
  have hΦ : ContDiffAt ℝ ∞ (fun p : ℝ × V => ((g (τ + p.1)).inner (F p)).bilinearComp
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => F (σ, p.2)) p.1)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => F (p.1, z)) p.2)) p₀ := by
    refine h.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [] with y
    refine ContinuousLinearMap.ext fun s => ContinuousLinearMap.ext fun w => ?_
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
  have hφ := hΦ.comp (p₀.1, p₀.2, v₀)
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  have h1 := ContDiffAt.clm_apply (g := fun _ : ℝ × V × V => (1 : ℝ)) hφ contDiffAt_const
  have h2 := ContDiffAt.clm_apply (g := fun x : ℝ × V × V => x.2.2) h1
    (contDiff_snd.comp contDiff_snd).contDiffAt
  exact h2

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **The chain rule along a curve into `ℝ × V`.** If `Φ = Ψ ∘ γ` near `x`, then
`dΦ_x u = dΨ_{γ x}(dγ_x u)`. -/
theorem mfderiv_apply_of_eventuallyEq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ψ : ℝ × V → M} {Φ : X → M} {γ : X → ℝ × V} {x : X} (hid : Φ =ᶠ[𝓝 x] Ψ ∘ γ)
    (hΨ : MDifferentiableAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) Ψ (γ x)) (hγ : DifferentiableAt ℝ γ x)
    (u : X) :
    mfderiv 𝓘(ℝ, X) 𝓘(ℝ, E) Φ x u =
      mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) Ψ (γ x) (fderiv ℝ γ x u) := by
  rw [hid.mfderiv_eq, mfderiv_comp x hΨ (mdifferentiableAt_iff_differentiableAt.mpr hγ),
    mfderiv_eq_fderiv]
  rfl

/-- The derivative of `z ↦ (σ, f z)`. -/
theorem fderiv_const_prodMk_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (σ : ℝ) {f : X → V} {x : X} (hf : DifferentiableAt ℝ f x) (u : X) :
    fderiv ℝ (fun z => (σ, f z)) x u = (0, fderiv ℝ f x u) := by
  have h : HasFDerivAt (fun z => (σ, f z)) ((0 : X →L[ℝ] ℝ).prod (fderiv ℝ f x)) x :=
    (hasFDerivAt_const σ x).prodMk hf.hasFDerivAt
  rw [h.fderiv]
  simp

/-- The derivative of `s ↦ (s, f s)` at `1`. -/
theorem fderiv_id_prodMk_apply {f : ℝ → V} {s : ℝ} (hf : DifferentiableAt ℝ f s) :
    fderiv ℝ (fun s' => (s', f s')) s 1 = (1, fderiv ℝ f s 1) := by
  have h : HasFDerivAt (fun s' => (s', f s')) ((ContinuousLinearMap.id ℝ ℝ).prod
      (fderiv ℝ f s)) s :=
    (hasFDerivAt_id s).prodMk hf.hasFDerivAt
  rw [h.fderiv]
  simp

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **Spatial differentials under a reparametrisation** `Ψ(σ, z) = Ψ'(σ, F(σ, z))` near `q`. -/
theorem mfderiv_space_eq_comp {Ψ Ψ' : ℝ × V → M} {F : ℝ × V → V} {q : ℝ × V}
    (hid : Ψ =ᶠ[𝓝 q] fun q' => Ψ' (q'.1, F q'))
    (hΨ' : MDifferentiableAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) Ψ' (q.1, F q)) (hF : DifferentiableAt ℝ F q)
    (v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ (q.1, z)) q.2 v =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ' (q.1, z)) (F q)
        (fderiv ℝ (fun z => F (q.1, z)) q.2 v) := by
  obtain ⟨σ, z⟩ := q
  dsimp only at hid hΨ' hF ⊢
  have hFz : DifferentiableAt ℝ (fun z' => F (σ, z')) z :=
    hF.comp z ((differentiableAt_const σ).prodMk differentiableAt_fun_id)
  have ht : Tendsto (fun z' : V => (σ, z')) (𝓝 z) (𝓝 (σ, z)) :=
    ((continuous_const.prodMk continuous_id).tendsto z)
  have h1 := mfderiv_apply_of_eventuallyEq (γ := fun z' => (σ, F (σ, z'))) (Ψ := Ψ')
    (hid.comp_tendsto ht) hΨ' ((differentiableAt_const σ).prodMk hFz) v
  have h2 := mfderiv_apply_of_eventuallyEq (γ := fun z' : V => (σ, z')) (Ψ := Ψ')
    (Φ := fun z' => Ψ' (σ, z')) (x := F (σ, z)) EventuallyEq.rfl hΨ'
    ((differentiableAt_const σ).prodMk differentiableAt_fun_id)
    (fderiv ℝ (fun z' => F (σ, z')) z v)
  rw [fderiv_const_prodMk_apply σ hFz] at h1
  rw [fderiv_const_prodMk_apply (f := fun z' : V => z') σ differentiableAt_fun_id,
    fderiv_fun_id] at h2
  exact h1.trans h2.symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **The time differential under a reparametrisation** `Ψ(σ, z) = Ψ'(σ, F(σ, z))` near `q`:
`∂_σ Ψ = ∂_σ Ψ' + d_z Ψ' (∂_σ F)`. -/
theorem mfderiv_time_eq_comp {Ψ Ψ' : ℝ × V → M} {F : ℝ × V → V} {q : ℝ × V}
    (hid : Ψ =ᶠ[𝓝 q] fun q' => Ψ' (q'.1, F q'))
    (hΨ' : MDifferentiableAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) Ψ' (q.1, F q)) (hF : DifferentiableAt ℝ F q) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => Ψ (σ, q.2)) q.1 1 =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => Ψ' (σ, F q)) q.1 1 +
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ' (q.1, z)) (F q)
          (fderiv ℝ (fun σ => F (σ, q.2)) q.1 1) := by
  obtain ⟨σ, z⟩ := q
  dsimp only at hid hΨ' hF ⊢
  have hFσ : DifferentiableAt ℝ (fun s => F (s, z)) σ :=
    hF.comp σ (differentiableAt_fun_id.prodMk (differentiableAt_const z))
  have ht : Tendsto (fun s : ℝ => (s, z)) (𝓝 σ) (𝓝 (σ, z)) :=
    ((continuous_id.prodMk continuous_const).tendsto σ)
  have h1 := mfderiv_apply_of_eventuallyEq (γ := fun s => (s, F (s, z))) (Ψ := Ψ')
    (hid.comp_tendsto ht) hΨ' (differentiableAt_fun_id.prodMk hFσ) 1
  have h2 := mfderiv_apply_of_eventuallyEq (γ := fun s : ℝ => (s, F (σ, z))) (Ψ := Ψ')
    (Φ := fun s => Ψ' (s, F (σ, z))) (x := σ) EventuallyEq.rfl hΨ'
    (differentiableAt_fun_id.prodMk (differentiableAt_const _)) 1
  have h3 := mfderiv_apply_of_eventuallyEq (γ := fun z' : V => (σ, z')) (Ψ := Ψ')
    (Φ := fun z' => Ψ' (σ, z')) (x := F (σ, z)) EventuallyEq.rfl hΨ'
    ((differentiableAt_const σ).prodMk differentiableAt_fun_id)
    (fderiv ℝ (fun s => F (s, z)) σ 1)
  rw [fderiv_id_prodMk_apply hFσ] at h1
  rw [fderiv_id_prodMk_apply (f := fun _ : ℝ => F (σ, z)) (differentiableAt_const _),
    fderiv_fun_const, Pi.zero_apply, zero_apply] at h2
  rw [fderiv_const_prodMk_apply (f := fun z' : V => z') σ differentiableAt_fun_id,
    fderiv_fun_id] at h3
  have hsplit : ((1 : ℝ), fderiv ℝ (fun s => F (s, z)) σ 1) =
      ((1 : ℝ), (0 : V)) + ((0 : ℝ), fderiv ℝ (fun s => F (s, z)) σ 1) := by simp
  have h1' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => Ψ (s, z)) σ 1 = _ := h1
  simp only [ContinuousLinearMap.id_apply] at h3
  rw [h1']
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) Ψ' (σ, F (σ, z))) hsplit).trans ?_
  refine ((mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) Ψ' (σ, F (σ, z))).map_add _ _).trans ?_
  exact congrArg₂ (· + ·) h2.symm h3.symm

omit [FiniteDimensional ℝ E] in
/-- **Spatial coefficients under a reparametrisation** `Ψ(σ, z) = Ψ'(σ, F(σ, z))` near `q`. -/
theorem spaceCoefficient_eq_comp (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Ψ Ψ' : ℝ × V → M}
    {F : ℝ × V → V} {q : ℝ × V} (hid : Ψ =ᶠ[𝓝 q] fun q' => Ψ' (q'.1, F q'))
    (hΨ' : MDifferentiableAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) Ψ' (q.1, F q)) (hF : DifferentiableAt ℝ F q)
    (v w : V) :
    G.inner (Ψ q) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ (q.1, z)) q.2 v)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ (q.1, z)) q.2 w) =
      G.inner (Ψ' (q.1, F q)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ' (q.1, z)) (F q)
          (fderiv ℝ (fun z => F (q.1, z)) q.2 v))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ' (q.1, z)) (F q)
          (fderiv ℝ (fun z => F (q.1, z)) q.2 w)) := by
  rw [mfderiv_space_eq_comp hid hΨ' hF v, mfderiv_space_eq_comp hid hΨ' hF w]
  have hq : Ψ q = Ψ' (q.1, F q) := hid.self_of_nhds
  rw [hq]

omit [FiniteDimensional ℝ E] in
/-- **Mixed coefficients under a reparametrisation** `Ψ(σ, z) = Ψ'(σ, F(σ, z))` near `q`:
`G(∂_σ Ψ, d_z Ψ v) = G(∂_σ Ψ', d_z Ψ'(d_z F v)) + G(d_z Ψ'(∂_σ F), d_z Ψ'(d_z F v))`. -/
theorem timeCoefficient_eq_comp (G : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Ψ Ψ' : ℝ × V → M}
    {F : ℝ × V → V} {q : ℝ × V} (hid : Ψ =ᶠ[𝓝 q] fun q' => Ψ' (q'.1, F q'))
    (hΨ' : MDifferentiableAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) Ψ' (q.1, F q)) (hF : DifferentiableAt ℝ F q)
    (v : V) :
    G.inner (Ψ q) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => Ψ (σ, q.2)) q.1 1)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ (q.1, z)) q.2 v) =
      G.inner (Ψ' (q.1, F q)) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ => Ψ' (σ, F q)) q.1 1)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ' (q.1, z)) (F q)
            (fderiv ℝ (fun z => F (q.1, z)) q.2 v)) +
        G.inner (Ψ' (q.1, F q)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ' (q.1, z)) (F q)
            (fderiv ℝ (fun σ => F (σ, q.2)) q.1 1))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun z => Ψ' (q.1, z)) (F q)
            (fderiv ℝ (fun z => F (q.1, z)) q.2 v)) := by
  rw [mfderiv_space_eq_comp hid hΨ' hF v, mfderiv_time_eq_comp hid hΨ' hF]
  have hq : Ψ q = Ψ' (q.1, F q) := hid.self_of_nhds
  rw [hq, map_add, add_apply]

end Joint

end RicciFlow.Bamler.Structure
