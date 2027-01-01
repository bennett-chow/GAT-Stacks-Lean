/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowLinePotentialConstProof
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariableJoint

/-! # Theorem 15.69, child (iv): the kernel factor `λ^{-n/2}` along flow lines

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, (15.71) (TeX l.5589), used in the proof of
Theorem 15.69 at l.5722–5724. This file proves `Thm1569SurvivorKernelScalingStatement'`
(`Thm1569SurvivorMeasureTransportSplit.lean`) outright.

* `hasDerivAt_comp_prodMk_curves`: the derivative of `t ↦ G(c₁ t, c₂ t)` on a product of manifolds
  is the sum of the two partial derivatives along the curves.
* `thm1569_kernel_flowLine_hasDerivAt`: for flow lines `γ`, `β` of `∂_𝔱 - ∇f`, the function
  `k(t) = K(γ t; β(t - a(-t)))` has a derivative `k'` at `σ` with `-σ k' = (n/2) k(σ)`. In regular
  charts around both points `K` is jointly smooth (`contMDiffOn_regularPartHeatKernel_chartProd`,
  journal Theorem 9.12(f)); the chain rule gives
  `k' = [∂_𝔱 K - ⟨∇f, ∇_x K⟩] + (1 + a)[∂_𝔱 K - ⟨∇f, ∇_y K⟩]`, and the binder
  `Thm1569KernelIdentity` (with `τ_x = -σ`, `τ_y = -(1+a)σ`) is `-σ k' = (n/2) k`.
* `thm1569SurvivorKernelScaling'`: `(a(-σ))^{n/2} k(σ)` has derivative `0` on `[σ₁, σ₂]`, hence is
  constant.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The chain rule along a pair of curves -/

/-- **Chain rule for `t ↦ G(c₁ t, c₂ t)`** on a product of manifolds: the derivative is the sum of
the derivatives of `t ↦ G(c₁ t, c₂ σ)` and `t ↦ G(c₁ σ, c₂ t)`. -/
theorem hasDerivAt_comp_prodMk_curves
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {G : M₁ × M₂ → ℝ} {c₁ : ℝ → M₁} {c₂ : ℝ → M₂} {σ A B : ℝ}
    (hG : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ, ℝ) G (c₁ σ, c₂ σ))
    (h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ c₁ σ) (h₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ c₂ σ)
    (hA : HasDerivAt (fun t => G (c₁ t, c₂ σ)) A σ)
    (hB : HasDerivAt (fun t => G (c₁ σ, c₂ t)) B σ) :
    HasDerivAt (fun t => G (c₁ t, c₂ t)) (A + B) σ := by
  have hfull := hG.hasMFDerivAt.comp σ (h₁.hasMFDerivAt.prodMk h₂.hasMFDerivAt)
  have hG₁ : MDifferentiableAt I₁ 𝓘(ℝ, ℝ) (fun z => G (z, c₂ σ)) (c₁ σ) :=
    hG.comp (c₁ σ) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hG₂ : MDifferentiableAt I₂ 𝓘(ℝ, ℝ) (fun z => G (c₁ σ, z)) (c₂ σ) :=
    hG.comp (c₂ σ) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hcA : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => G (c₁ t, c₂ σ)) σ =
      (mfderiv I₁ 𝓘(ℝ, ℝ) (fun z => G (z, c₂ σ)) (c₁ σ)).comp (mfderiv 𝓘(ℝ, ℝ) I₁ c₁ σ) :=
    (hG₁.hasMFDerivAt.comp σ h₁.hasMFDerivAt).mfderiv
  have hcB : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => G (c₁ σ, c₂ t)) σ =
      (mfderiv I₂ 𝓘(ℝ, ℝ) (fun z => G (c₁ σ, z)) (c₂ σ)).comp (mfderiv 𝓘(ℝ, ℝ) I₂ c₂ σ) :=
    (hG₂.hasMFDerivAt.comp σ h₂.hasMFDerivAt).mfderiv
  have eA : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => G (c₁ t, c₂ σ)) σ (show ℝ from 1) : ℝ) = A := by
    rw [(hasMFDerivAt_iff_hasFDerivAt.2 hA.hasFDerivAt).mfderiv]
    exact one_smul ℝ A
  have eB : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => G (c₁ σ, c₂ t)) σ (show ℝ from 1) : ℝ) = B := by
    rw [(hasMFDerivAt_iff_hasFDerivAt.2 hB.hasFDerivAt).mfderiv]
    exact one_smul ℝ B
  rw [hcA] at eA
  rw [hcB] at eB
  refine hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1 hfull).congr_fderiv ?_)
  refine ContinuousLinearMap.ext_ring ?_
  refine (mfderiv_prod_eq_add_apply hG).trans ?_
  change ((mfderiv I₁ 𝓘(ℝ, ℝ) (fun z => G (z, c₂ σ)) (c₁ σ)).comp (mfderiv 𝓘(ℝ, ℝ) I₁ c₁ σ)
      (show ℝ from 1) : ℝ) +
    ((mfderiv I₂ 𝓘(ℝ, ℝ) (fun z => G (c₁ σ, z)) (c₂ σ)).comp (mfderiv 𝓘(ℝ, ℝ) I₂ c₂ σ)
      (show ℝ from 1) : ℝ) = (1 : ℝ) • (A + B)
  rw [eA, eB, one_smul]
  rfl

/-! ## The derivative of the kernel along a pair of flow lines -/

/-- **`-σ k' = (n/2) k` along flow lines.** For flow lines `γ` (at `σ ∈ J`) and `β` (at
`σ - a(-σ) ∈ J'`) of `∂_𝔱 - ∇f`, `J ⊆ Iio 0`, `a > 0`, the function
`k(t) = K(γ t; β(t - a(-t)))` has a derivative `k'` at `σ` with
`-σ k' = (n/2) K(γ σ; β(σ - a(-σ)))`. -/
theorem thm1569_kernel_flowLine_hasDerivAt {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0)
    (hK : Thm1569KernelIdentity R.flow n x₀) {J J' : Set ℝ} {γ β : ℝ → R.flow.SpaceTime}
    (hγ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J)
    (hβ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J')
    (hJ : J ⊆ Iio 0) {a σ : ℝ} (ha : 0 < a) (hσ : σ ∈ J) (hσ' : σ - a * -σ ∈ J') :
    ∃ k', HasDerivAt (fun t => R.flow.regularPartHeatKernel (γ t) (β (t - a * -t))) k' σ ∧
      -σ * k' = (n : ℝ) / 2 * R.flow.regularPartHeatKernel (γ σ) (β (σ - a * -σ)) := by
  have hσ0 : σ < 0 := hJ hσ
  set s := σ - a * -σ with hs_def
  have hsσ : s < σ := by rw [hs_def]; nlinarith
  -- the chart through `γ σ`
  obtain ⟨ht₁, hr₁, hc₁⟩ := hγ σ hσ
  obtain ⟨c₁, hc₁N, ⟨p₁, t₁⟩, hp₁⟩ := hr₁
  have hts₁ : (t₁ : ℝ) = σ := by rw [← ht₁, ← hp₁]; rfl
  have hcn₁ : c₁.times ∈ 𝓝 σ := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hσ0), ← ht₁]
    exact hc₁N
  have hint₁ : σ ∈ interior c₁.times := mem_interior_iff_mem_nhds.2 hcn₁
  have hγσ : c₁.toSpaceTime (p₁, ⟨σ, interior_subset hint₁⟩) = γ σ := by
    rw [show (⟨σ, interior_subset hint₁⟩ : c₁.times) = t₁ from Subtype.ext hts₁.symm]
    exact hp₁
  obtain ⟨b₁, hb₁, hev₁, hbd₁⟩ := hc₁ c₁ hint₁ p₁ hγσ
  subst hb₁
  -- the chart through `β s`
  have hs0 : s < 0 := hsσ.trans hσ0
  obtain ⟨ht₀, hr₀, hc₀⟩ := hβ s hσ'
  obtain ⟨c₀, hc₀N, ⟨p₀, t₀⟩, hp₀⟩ := hr₀
  have hts₀ : (t₀ : ℝ) = s := by rw [← ht₀, ← hp₀]; rfl
  have hcn₀ : c₀.times ∈ 𝓝 s := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hs0), ← ht₀]
    exact hc₀N
  have hint₀ : s ∈ interior c₀.times := mem_interior_iff_mem_nhds.2 hcn₀
  have hβs : c₀.toSpaceTime (p₀, ⟨s, interior_subset hint₀⟩) = β s := by
    rw [show (⟨s, interior_subset hint₀⟩ : c₀.times) = t₀ from Subtype.ext hts₀.symm]
    exact hp₀
  obtain ⟨b₀, hb₀, hev₀, hbd₀⟩ := hc₀ c₀ hint₀ p₀ hβs
  subst hb₀
  -- joint smoothness of `K` in the product chart near `((σ, b₁ σ), (s, b₀ s))`
  have h0T : (0 : ℝ) ∈ R.times := by rw [hT]; exact mem_Iic.2 le_rfl
  have hj := contMDiffOn_regularPartHeatKernel_chartProd (thm1569_ordConnected_times hT)
    (thm1569_exists_lt_times hT) c₁ c₀ h0T
  set G : (ℝ × c₁.Carrier) × (ℝ × c₀.Carrier) → ℝ := fun q =>
    c₁.chartValue (fun x => c₀.chartValue (R.flow.regularPartHeatKernel x) q.2.1 q.2.2)
      q.1.1 q.1.2 with hG_def
  have hnhds : {q : (ℝ × c₁.Carrier) × (ℝ × c₀.Carrier) | q.1.1 ∈ c₁.openTimes ∧
      q.2.1 ∈ c₀.openTimes ∧ q.2.1 < q.1.1 ∧ q.1.1 < 0} ∈ 𝓝 ((σ, b₁ σ), (s, b₀ s)) := by
    have e1 : ∀ᶠ q : (ℝ × c₁.Carrier) × (ℝ × c₀.Carrier) in 𝓝 ((σ, b₁ σ), (s, b₀ s)),
        q.1.1 ∈ interior c₁.times :=
      (continuous_fst.comp continuous_fst).continuousAt.eventually_mem
        (isOpen_interior.mem_nhds hint₁)
    have e2 : ∀ᶠ q : (ℝ × c₁.Carrier) × (ℝ × c₀.Carrier) in 𝓝 ((σ, b₁ σ), (s, b₀ s)),
        q.2.1 ∈ interior c₀.times :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually_mem
        (isOpen_interior.mem_nhds hint₀)
    have e3 : ∀ᶠ q : (ℝ × c₁.Carrier) × (ℝ × c₀.Carrier) in 𝓝 ((σ, b₁ σ), (s, b₀ s)),
        q.2.1 < q.1.1 :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually_lt
        (continuous_fst.comp continuous_fst).continuousAt hsσ
    have e4 : ∀ᶠ q : (ℝ × c₁.Carrier) × (ℝ × c₀.Carrier) in 𝓝 ((σ, b₁ σ), (s, b₀ s)),
        q.1.1 < 0 :=
      (continuous_fst.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hσ0
    filter_upwards [e1, e2, e3, e4] with q h1 h2 h3 h4
    exact ⟨thm1569_mem_openTimes h1, thm1569_mem_openTimes h2, h3, h4⟩
  have hGd : MDifferentiableAt ((𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim)))
      𝓘(ℝ, ℝ) G ((σ, b₁ σ), (s, b₀ s)) :=
    (hj.contMDiffAt hnhds).mdifferentiableAt (by simp)
  -- the two curves
  have hℓ : HasDerivAt (fun t : ℝ => t - a * -t) (1 - a * -1) σ :=
    (hasDerivAt_id' σ).sub ((hasDerivAt_id' σ).neg.const_mul a)
  have hℓm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - a * -t) σ :=
    mdifferentiableAt_iff_differentiableAt.2 hℓ.differentiableAt
  have hmd₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)) (fun t => (t, b₁ t)) σ :=
    ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) σ).prodMk hbd₁).mdifferentiableAt
  have hmd₀ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim))
      (fun t => (t - a * -t, b₀ (t - a * -t))) σ :=
    hℓm.prodMk (hbd₀.mdifferentiableAt.comp σ hℓm)
  -- the partial derivative along `γ`
  have hF₁ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 c₁.dim)) 𝓘(ℝ, ℝ)
      (fun z : ℝ × c₁.Carrier => G ((z.1, z.2), (s, b₀ s))) (σ, b₁ σ) :=
    hGd.comp (σ, b₁ σ) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hd₁ : DifferentiableAt ℝ (fun t => G ((t, b₁ σ), (s, b₀ s))) σ :=
    mdifferentiableAt_iff_differentiableAt.1
      (hF₁.comp σ (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  have hch₁ := hasDerivAt_timeSpace_comp (F := fun t p => G ((t, p), (s, b₀ s))) hF₁ hbd₁
    hd₁.hasDerivAt
  -- the partial derivative along `β`
  have hF₀ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 c₀.dim)) 𝓘(ℝ, ℝ)
      (fun z : ℝ × c₀.Carrier => G ((σ, b₁ σ), (z.1, z.2))) (s, b₀ s) :=
    hGd.comp (s, b₀ s) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hd₀ : DifferentiableAt ℝ (fun t => G ((σ, b₁ σ), (t, b₀ s))) s :=
    mdifferentiableAt_iff_differentiableAt.1
      (hF₀.comp s (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  have hch₀ := hasDerivAt_timeSpace_comp (F := fun t q => G ((σ, b₁ σ), (t, q))) hF₀ hbd₀
    hd₀.hasDerivAt
  have hB := hch₀.comp σ hℓ
  have hfull := hasDerivAt_comp_prodMk_curves (G := G) (c₁ := fun t => (t, b₁ t))
    (c₂ := fun t => (t - a * -t, b₀ (t - a * -t))) hGd hmd₁ hmd₀ hch₁ hB
  refine ⟨_, hfull.congr_of_eventuallyEq ?_, ?_⟩
  · have hℓt : Tendsto (fun t : ℝ => t - a * -t) (𝓝 σ) (𝓝 s) := hℓ.continuousAt
    filter_upwards [hev₁, hcn₁, hℓt.eventually hev₀, hℓt hcn₀] with t h1 h2 h3 h4
    change _ = c₁.chartValue (fun x => c₀.chartValue (R.flow.regularPartHeatKernel x)
      (t - a * -t) (b₀ (t - a * -t))) t (b₁ t)
    rw [c₁.chartValue_of_mem _ h2]
    rw [c₀.chartValue_of_mem _ h4, h1 h2, h3 h4]
  · have hcv₁ : ∀ (f : R.flow.SpaceTime → ℝ) (p : c₁.Carrier),
        c₁.chartValue f σ p = f (c₁.toSpaceTime (p, ⟨σ, interior_subset hint₁⟩)) :=
      fun f p => c₁.chartValue_of_mem f _ p
    have hcv₀ : ∀ (f : R.flow.SpaceTime → ℝ) (p : c₀.Carrier),
        c₀.chartValue f s p = f (c₀.toSpaceTime (p, ⟨s, interior_subset hint₀⟩)) :=
      fun f p => c₀.chartValue_of_mem f _ p
    have hid := hK c₁ c₀ σ s hint₁ hint₀ hsσ (by rw [hx₀]; exact hσ0) (b₁ σ) (b₀ s)
    have hs' : (x₀.time : ℝ) - s = -σ * (1 - a * -1) := by rw [hx₀, hs_def]; ring
    have hσ' : (x₀.time : ℝ) - σ = -σ := by rw [hx₀]; ring
    rw [hs', hσ', (c₁.metric σ).symm, (c₀.metric s).symm] at hid
    rw [← hγσ, ← hβs]
    simp only [hG_def, hcv₀, hcv₁]
    rw [map_neg, map_neg, ← inner_gradientFun (c₁.metric σ), ← inner_gradientFun (c₀.metric s)]
    linear_combination hid

/-! ## The node -/

/-- **Child (iv) of the survivor measure transport, proved**: the kernel factor `λ^{-n/2}`
(linear form of (15.71), TeX l.5589). By `thm1569_kernel_flowLine_hasDerivAt`,
`h(σ) = (a(-σ))^{n/2} K(γ σ; β(σ - a(-σ)))` has derivative
`-a(n/2)(a(-σ))^{n/2-1} k + (a(-σ))^{n/2} k' = (a(-σ))^{n/2-1} a (-σ k' - (n/2) k) = 0` at every
`σ ∈ [σ₁, σ₂] ⊆ J` (then `σ - a(-σ) ∈ [s₁, s₂] ⊆ J'`), so `h(σ₂) = h(σ₁)`. -/
theorem thm1569SurvivorKernelScaling' {n Δ : ℕ} :
    Thm1569SurvivorKernelScalingStatement'.{u} E n Δ := by
  intro _ _ _ _ _ _ _ _ R _ hR _ x₀ hx₀ _ _ _ _ hK J γ _ hJc hJneg hγ a ha σ₁ hσ₁ σ₂ hσ₂ J' β _
    hJ'sub _ hβ
  have hT : R.times = Iic 0 := hR.2.1
  have hx0 : (x₀.time : ℝ) = 0 := hx₀
  rw [(hγ σ₁ hσ₁).1, (hγ σ₂ hσ₂).1] at hJ'sub ⊢
  have hmono : ∀ u v : ℝ, u ≤ v → u - a * -u ≤ v - a * -v := fun u v h => by nlinarith
  have hd : ∀ σ ∈ uIcc σ₁ σ₂, HasDerivAt (fun t => (a * -t) ^ ((n : ℝ) / 2) *
      R.flow.regularPartHeatKernel (γ t) (β (t - a * -t))) 0 σ := by
    intro σ hσ
    have hσJ : σ ∈ J := hJc.uIcc_subset hσ₁ hσ₂ hσ
    have hσJ' : σ - a * -σ ∈ J' := by
      apply hJ'sub
      rcases le_total σ₁ σ₂ with h | h
      · rw [uIcc_of_le h] at hσ
        rw [uIcc_of_le (hmono _ _ h)]
        exact ⟨hmono _ _ hσ.1, hmono _ _ hσ.2⟩
      · rw [uIcc_of_ge h] at hσ
        rw [uIcc_of_ge (hmono _ _ h)]
        exact ⟨hmono _ _ hσ.1, hmono _ _ hσ.2⟩
    have hσ0 : σ < 0 := hJneg hσJ
    obtain ⟨k', hk', hrel⟩ :=
      thm1569_kernel_flowLine_hasDerivAt hT hx0 hK hγ hβ hJneg ha hσJ hσJ'
    have hX : 0 < a * -σ := mul_pos ha (neg_pos.2 hσ0)
    have hXd : HasDerivAt (fun t : ℝ => a * -t) (a * -1) σ :=
      (hasDerivAt_id' σ).neg.const_mul a
    have hPQ : (a * -σ) ^ ((n : ℝ) / 2) = (a * -σ) ^ ((n : ℝ) / 2 - 1) * (a * -σ) := by
      rw [← Real.rpow_add_one hX.ne']
      congr 1
      ring
    refine ((hXd.rpow_const (p := (n : ℝ) / 2) (Or.inl hX.ne')).mul hk').congr_deriv ?_
    linear_combination ((a * -σ) ^ ((n : ℝ) / 2 - 1) * a) * hrel + k' * hPQ
  have hconst : ∀ u v : ℝ, u ≤ v → Icc u v ⊆ uIcc σ₁ σ₂ →
      (a * -v) ^ ((n : ℝ) / 2) * R.flow.regularPartHeatKernel (γ v) (β (v - a * -v)) =
        (a * -u) ^ ((n : ℝ) / 2) * R.flow.regularPartHeatKernel (γ u) (β (u - a * -u)) :=
    fun u v huv hsub => constant_of_has_deriv_right_zero
      (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hsub (Ico_subset_Icc_self hx))).hasDerivWithinAt) v ⟨huv, le_rfl⟩
  rcases le_total σ₁ σ₂ with h | h
  · exact hconst σ₁ σ₂ h (by rw [uIcc_of_le h])
  · exact (hconst σ₂ σ₁ h (by rw [uIcc_of_ge h])).symm

end RicciFlow.Bamler.Structure
