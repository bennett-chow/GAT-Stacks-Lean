/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartGradientFlowProof
import RicciFlow.Bamler.Structure.Thm1569EntropyConstancyProof

/-! # Theorem 15.69: continuation of flow lines of `∂_𝔱 - ∇f`, over an endpoint-limit child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (TeX l.5581), proof
paragraph "Next, suppose that `Δ ≥ 3`" (TeX l.5722–5726), l.5725: "As before, using
Theorem 15.45, we obtain that `γ` is defined on all of `ℝ`", with the reduction in the proof of
Claim 15.65 (TeX l.5521–5522).

The frozen child `Thm1569ContinuationStatement` (`Thm1569CompletenessProof.lean`) is closed in
`thm1569Continuation_of_endpointLimit` over one child:

* `Thm1569EndpointLimitStatement` — at a finite endpoint `σ* < 0` of the interval, a flow line
  with constant entropies converges in `ℛ` (Theorem 15.45(b),(c), Lemma 15.27(b4), (15.70)).

## The glue (proved here)

1. `thm1569_exists_endpoint`: an open interval `J ⊊ (-∞, 0)` has a finite endpoint `σ* < 0`.
2. The proved local flow line `thm1569LocalFlowLine` through the limit point `y` gives `η` on a
   window around `σ*`.
3. `thm1569_glue_endpoint`: `γ` on `J`, then `η` off `J`, is a flow line on `J ∪ window`. Off
   `σ*` this is locality (`thm1569IsFlowLine_congr`). At `σ*` it is
   `thm1569IsFlowLine_of_punctured`: in each regular chart the lift of the glued curve (through
   the chart's open embedding) is continuous at `σ*` and an integral curve of the continuous
   field `-∇f` on a punctured neighbourhood, so it is one at `σ*`
   (`hasMFDerivAt_of_eventually_ne`, from Mathlib's `hasDerivWithinAt_Ici_of_tendsto_deriv`).
   No uniqueness of flow lines is used.

`thm1569Completeness_of_endpointLimit` and `thm1569Completeness_of_leaves` feed this, the proved
local flow lines and entropy constancy into `thm1569Completeness_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Derivatives across a point -/

section Generic

/-- A real-variable curve that is continuous at `x` and has derivative `g y` on a punctured
neighbourhood of `x`, with `g` continuous at `x`, has derivative `g x` at `x`. -/
theorem hasDerivAt_of_eventually_hasDerivAt_ne {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : ℝ → F} {x : ℝ} (hd : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  set s := {y | HasDerivAt f (g y) y}
  have hs : s ∈ 𝓝[≠] x := hd
  have hsr : s ∈ 𝓝[>] x := nhdsWithin_mono _ (fun y hy => ne_of_gt hy) hs
  have hsl : s ∈ 𝓝[<] x := nhdsWithin_mono _ (fun y hy => ne_of_lt hy) hs
  have hdiff : DifferentiableOn ℝ f s := fun y hy => hy.differentiableAt.differentiableWithinAt
  have A : HasDerivWithinAt f (g x) (Ici x) x := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hf.continuousWithinAt hsr ?_
    refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hsr] with y hy using hy.deriv.symm
  have B : HasDerivWithinAt f (g x) (Iic x) x := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hf.continuousWithinAt hsl ?_
    refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hsl] with y hy using hy.deriv.symm
  simpa using B.union A

/-- **Integral curves across a point.** On a manifold modelled on `ℝᵈ`, let `V` be a
time-dependent vector field whose section `(s, x) ↦ (x, V s x)` of the tangent bundle is continuous
at `(s₀, β s₀)`. If a curve `β` is continuous at `s₀` and is an integral curve of `V` at every
time of a punctured neighbourhood of `s₀`, then it is an integral curve of `V` at `s₀` too. -/
theorem hasMFDerivAt_of_eventually_ne {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (V : ℝ → (x : M) → TangentSpace (𝓡 d) x) {β : ℝ → M} {s₀ : ℝ}
    (hV : ContinuousAt (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle (𝓡 d) M))
      (s₀, β s₀))
    (hβ : ContinuousAt β s₀)
    (hd : ∀ᶠ σ in 𝓝[≠] s₀, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β σ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V σ (β σ)))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) β s₀ ((1 : ℝ →L[ℝ] ℝ).smulRight (V s₀ (β s₀))) := by
  set p := β s₀ with hp
  set φ := extChartAt (𝓡 d) p with hφ
  have hsrc : ∀ᶠ σ in 𝓝 s₀, β σ ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p).source :=
    hβ.preimage_mem_nhds (chart_source_mem_nhds _ p)
  set e := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) p with he
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun σ => (e ⟨β σ, V σ (β σ)⟩).2
  have hg_eq : ∀ σ, β σ ∈ (chartAt (EuclideanSpace ℝ (Fin d)) p).source →
      mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) φ (β σ) (V σ (β σ)) = g σ := by
    intro σ hσ
    have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 d) hσ
    have h2 := Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hσ (V σ (β σ))
    exact (DFunLike.congr_fun h1 (V σ (β σ))).symm.trans h2
  have hg : ContinuousAt g s₀ := by
    have hS : ContinuousAt (fun σ => (⟨β σ, V σ (β σ)⟩ : TangentBundle (𝓡 d) M)) s₀ :=
      hV.comp (f := fun σ => (σ, β σ)) (continuousAt_id.prodMk hβ)
    have hmem : (⟨p, V s₀ p⟩ : TangentBundle (𝓡 d) M) ∈ e.source :=
      e.mem_source.2 (mem_chart_source _ p)
    exact continuous_snd.continuousAt.comp
      (ContinuousAt.comp (x := s₀) (e.continuousOn.continuousAt (e.open_source.mem_nhds hmem))
        hS)
  have hg0 : g s₀ = V s₀ p :=
    (hg_eq s₀ (mem_chart_source _ p)).symm.trans
      (DFunLike.congr_fun (mfderiv_extChartAt_self (I := 𝓡 d) (x := p)) (V s₀ p))
  have hu : ContinuousAt (φ ∘ β) s₀ := (continuousAt_extChartAt p).comp hβ
  have hd' : ∀ᶠ σ in 𝓝[≠] s₀, HasDerivAt (φ ∘ β) (g σ) σ := by
    filter_upwards [hd, nhdsWithin_le_nhds hsrc] with σ h1 h2
    rw [hasDerivAt_iff_hasFDerivAt]
    have h3 := ((mdifferentiableAt_extChartAt h2).hasMFDerivAt.comp σ h1).hasFDerivAt
    refine h3.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    change mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) φ (β σ) ((1 : ℝ) • V σ (β σ)) =
      (1 : ℝ) • g σ
    rw [one_smul, one_smul]
    exact hg_eq σ h2
  have key := hasDerivAt_of_eventually_hasDerivAt_ne hd' hu hg
  rw [hg0] at key
  refine ⟨hβ, ?_⟩
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id,
    hasFDerivWithinAt_univ, id]
  exact key.hasFDerivAt

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Chart lifts of flow lines -/

section Chart

variable {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- A flow line is continuous (in the natural topology) at each of its negative times. -/
theorem thm1569IsFlowLine_continuousAt (hT : R.times = Iic 0) {f : R.flow.SpaceTime → ℝ}
    {γ : ℝ → R.flow.SpaceTime} {J : Set ℝ} (h : Thm1569IsFlowLine R.flow f γ J) {s : ℝ}
    (hs : s ∈ J) (hs0 : s < 0) : ContinuousAt γ s := by
  classical
  obtain ⟨ht, hr, hc⟩ := h s hs
  obtain ⟨c, hcN, ⟨p, t⟩, hp⟩ := hr
  have hts : (t : ℝ) = s := by rw [← ht, ← hp]; rfl
  have hcn : c.times ∈ 𝓝 s := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hs0), ← ht]
    exact hcN
  have hint : s ∈ interior c.times := mem_interior_iff_mem_nhds.2 hcn
  have ht' : (⟨s, interior_subset hint⟩ : c.times) = t := Subtype.ext hts.symm
  obtain ⟨β, -, hev, hd⟩ := hc c hint p (by rw [ht']; exact hp)
  let k : ℝ → c.Carrier × c.times := fun σ => (β σ, if h : σ ∈ c.times then ⟨σ, h⟩ else t)
  have hk2 : ContinuousAt (fun σ => (k σ).2) s := by
    refine (Topology.IsInducing.subtypeVal (t := c.times)).continuousAt_iff.2 ?_
    refine continuousAt_id.congr ?_
    filter_upwards [hcn] with σ hσ
    simp only [k, Function.comp_apply, dite_eq_left hσ, id]
  have hk : ContinuousAt k s := hd.continuousAt.prodMk hk2
  have he : c.toSpaceTime ∘ k =ᶠ[𝓝 s] γ := by
    filter_upwards [hev, hcn] with σ h1 h2
    simp only [Function.comp_apply, k, dite_eq_left h2]
    exact h1 h2
  exact (c.isOpenEmbedding_toSpaceTime.continuous.continuousAt.comp hk).congr he

/-- **Flow lines across a point.** Let `s₀ < 0`. If `γ` is a flow line of `∂_𝔱 - ∇f` on a
punctured neighbourhood of `s₀`, continuous at `s₀`, with `γ s₀ ∈ ℛ` at time `s₀`, then `γ` is a
flow line at `s₀` as well. In each regular chart the lift of `γ` (through the chart's open
embedding) is an integral curve on the punctured neighbourhood, and the field is continuous at
`(s₀, γ s₀)` (`negGradient_contMDiffAt`), so `hasMFDerivAt_of_eventually_ne` applies. -/
theorem thm1569IsFlowLine_of_punctured (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0) {γ : ℝ → R.flow.SpaceTime} {s₀ : ℝ} (hs₀ : s₀ < 0)
    {U : Set ℝ} (hU : U ∈ 𝓝[≠] s₀)
    (hfl : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ U)
    (hγ : ContinuousAt γ s₀) (ht : ((γ s₀).time : ℝ) = s₀) (hr : γ s₀ ∈ R.flow.regularPart) :
    Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ {s₀} := by
  classical
  intro σ hσ
  rw [mem_singleton_iff] at hσ
  subst hσ
  refine ⟨ht, hr, ?_⟩
  intro c hσ p hp
  -- the field in the chart is continuous at `(σ, p)`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Iio)
    σ ⟨hσ, hs₀⟩
  obtain ⟨δ, hδ0, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ ≤ ε := ⟨ε / 4, by positivity, by linarith⟩
  have hO : Ioo (σ - 2 * δ) (σ + 2 * δ) ⊆ interior c.times ∩ Iio 0 := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hOk : ∀ s ∈ Ioo (σ - 2 * δ) (σ + 2 * δ), s ∈ c.kernelTimes x₀.time := fun s hs =>
    thm1569_mem_kernelTimes hT x₀ c (hO hs).1 (by rw [hx₀]; exact (hO hs).2)
  have hamem : σ - δ ∈ Ioo (σ - 2 * δ) (σ + 2 * δ) := ⟨by linarith, by linarith⟩
  have hbmem : σ + δ ∈ Ioo (σ - 2 * δ) (σ + 2 * δ) := ⟨by linarith, by linarith⟩
  have hab : Ioo (σ - δ) (σ + δ) ⊆ Ioo (σ - 2 * δ) (σ + 2 * δ) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hsm : MetricFamilyLocallySmoothOn c.metric (σ - δ) (σ + δ) :=
    c.isRicciFlowOn.locallySmooth _ (interior_subset (hO hamem).1) _
      (interior_subset (hO hbmem).1) (by linarith)
  have hF := thm1569_chartValue_potential_contMDiffOn hT n x₀ c (hOk _ hamem) (hOk _ hbmem)
    (by linarith) fun s hs => thm1569_mem_openTimes (hO (hab hs)).1
  have hV := (negGradient_contMDiffAt hsm hF (σ := σ) ⟨by linarith, by linarith⟩ p).continuousAt
  -- the chart lift of `γ`
  have : Nonempty (c.Carrier × c.times) := ⟨(p, ⟨σ, interior_subset hσ⟩)⟩
  set H := c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c.toSpaceTime with hH
  let β : ℝ → c.Carrier := fun s => (H.symm (γ s)).1
  have hβ0 : β σ = p := by
    simp only [β, hH, ← hp, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hσr : γ σ ∈ range c.toSpaceTime := ⟨_, hp⟩
  have hrange : ∀ᶠ s in 𝓝 σ, γ s ∈ range c.toSpaceTime :=
    hγ.preimage_mem_nhds (c.isOpen_range_toSpaceTime.mem_nhds hσr)
  have hβc : ContinuousAt β σ := by
    have hsymm : ContinuousAt H.symm (γ σ) := H.continuousAt_symm (by
      rw [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hσr)
    exact continuous_fst.continuousAt.comp (hsymm.comp hγ)
  have hlift : ∀ s, γ s ∈ range c.toSpaceTime → ((γ s).time : ℝ) = s →
      ∀ h : s ∈ c.times, c.toSpaceTime (β s, ⟨s, h⟩) = γ s := by
    intro s hs hts h
    have e1 : c.toSpaceTime (H.symm (γ s)) = γ s :=
      c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph_right_inv c.toSpaceTime hs
    have e2 : (H.symm (γ s)).2 = ⟨s, h⟩ := by
      apply Subtype.ext
      change ((H.symm (γ s)).2 : ℝ) = s
      exact (congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) e1).trans hts
    calc c.toSpaceTime (β s, ⟨s, h⟩) = c.toSpaceTime (H.symm (γ s)) := by rw [← e2]
      _ = γ s := e1
  have hU' : ∀ᶠ s in 𝓝 σ, s ≠ σ → s ∈ U := eventually_nhdsWithin_iff.1 hU
  have htime : ∀ᶠ s in 𝓝 σ, ((γ s).time : ℝ) = s := by
    filter_upwards [hU'] with s hs
    by_cases e : s = σ
    · rw [e]; exact ht
    · exact (hfl s (hs e)).1
  have hL : ∀ᶠ s in 𝓝 σ, ∀ h : s ∈ c.times, c.toSpaceTime (β s, ⟨s, h⟩) = γ s := by
    filter_upwards [hrange, htime] with s h1 h2 using hlift s h1 h2
  have hcv : ∀ s (h : s ∈ c.times), c.chartValue (thm1569Potential R.flow n x₀) s =
      fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, h⟩)) := fun s h =>
    funext fun q => c.chartValue_of_mem _ h q
  refine ⟨β, hβ0, hL, ?_⟩
  have hd : ∀ᶠ s in 𝓝[≠] σ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 c.dim) β s ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) (β s))) := by
    filter_upwards [hU, nhdsWithin_le_nhds (isOpen_interior.mem_nhds hσ),
      nhdsWithin_le_nhds hrange, nhdsWithin_le_nhds htime,
      nhdsWithin_le_nhds hL.eventually_nhds] with s hsU hsI h1 h2 h3
    obtain ⟨-, -, hc'⟩ := hfl s hsU
    obtain ⟨β', hβ'0, hev', hd'⟩ := hc' c hsI (β s) (hlift s h1 h2 (interior_subset hsI))
    have heq : β =ᶠ[𝓝 s] β' := by
      filter_upwards [hev', h3, isOpen_interior.mem_nhds hsI] with τ k1 k2 k3
      have hτ := interior_subset k3
      exact congrArg Prod.fst (c.injective_toSpaceTime ((k2 hτ).trans (k1 hτ).symm))
    rw [hcv s (interior_subset hsI)]
    rw [← hβ'0]
    exact hd'.congr_of_eventuallyEq heq
  have key := hasMFDerivAt_of_eventually_ne
    (fun s x => -gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) x)
    (by rw [hβ0]; exact hV) hβc hd
  rw [hcv σ (interior_subset hσ)] at key
  exact key

/-- **Gluing a flow line through an endpoint.** Let `J` be an open interval of negative times
with an endpoint `σ* ∉ J`, `σ* ∈ closure J`, let `η` be a flow line on the window
`W = (σ* - δ, σ* + δ)`, and let `γ` be a flow line on `J` with `γ σ → η σ*` as `σ → σ*` in `J`.
If no point of `W ∖ J` other than `σ*` is adherent to `J`, then `γ` on `J` followed by `η` off
`J` is a flow line on `J ∪ W`. No uniqueness of flow lines is used. -/
theorem thm1569_glue_endpoint (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0) {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected)
    (hJs : J ⊆ Iio 0) {σs δ : ℝ} (hδ : 0 < δ) (hW0 : Ioo (σs - δ) (σs + δ) ⊆ Iio 0)
    (hcl : σs ∈ closure J) (hnot : σs ∉ J)
    (hfar : ∀ σ ∈ Ioo (σs - δ) (σs + δ), σ ∉ J → σ ≠ σs → ∀ᶠ τ in 𝓝 σ, τ ∉ J)
    {γ η : ℝ → R.flow.SpaceTime}
    (hfl : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J)
    (hη : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) η (Ioo (σs - δ) (σs + δ)))
    (hlim : Tendsto γ (𝓝[J] σs) (𝓝 (η σs))) :
    ∃ (J' : Set ℝ) (γ' : ℝ → R.flow.SpaceTime), IsOpen J' ∧ J'.OrdConnected ∧
      J ⊂ J' ∧ J' ⊆ Iio 0 ∧ EqOn γ' γ J ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ' J' := by
  classical
  set W := Ioo (σs - δ) (σs + δ) with hWdef
  have hσW : σs ∈ W := ⟨by linarith, by linarith⟩
  let γ' : ℝ → R.flow.SpaceTime := fun σ => if σ ∈ J then γ σ else η σ
  have hJ'o : IsOpen (J ∪ W) := hJo.union isOpen_Ioo
  have hJW : (J ∩ W).Nonempty := by
    obtain ⟨z, hz⟩ := mem_closure_iff_nhds.1 hcl W (isOpen_Ioo.mem_nhds hσW)
    exact ⟨z, hz.2, hz.1⟩
  have hJ'c : (J ∪ W).OrdConnected := isPreconnected_iff_ordConnected.1
    ((isPreconnected_iff_ordConnected.2 hJc).union' hJW
      (isPreconnected_iff_ordConnected.2 ordConnected_Ioo))
  -- the flow-line property off `σs`
  have hpunct : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ' ((J ∪ W) \ {σs}) := by
    intro σ hσ
    by_cases hσJ : σ ∈ J
    · refine thm1569IsFlowLine_congr hfl (fun σ' hσ' => ?_) σ hσJ
      filter_upwards [hJo.mem_nhds hσ'] with τ hτ using ite_eq_left hτ
    · have hσW' : σ ∈ W := hσ.1.resolve_left hσJ
      have hne : σ ≠ σs := hσ.2
      refine thm1569IsFlowLine_congr (hη.mono (singleton_subset_iff.2 hσW')) (fun σ' hσ' => ?_)
        σ rfl
      rw [mem_singleton_iff] at hσ'
      subst hσ'
      filter_upwards [hfar σ' hσW' hσJ hne] with τ hτ using ite_eq_right hτ
  have hγ's : γ' σs = η σs := ite_eq_right hnot
  have hcont : ContinuousAt γ' σs := by
    rw [← continuousWithinAt_univ, ← union_compl_self J]
    refine ContinuousWithinAt.union ?_ ?_
    · change Tendsto γ' (𝓝[J] σs) (𝓝 (γ' σs))
      rw [hγ's]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ using (ite_eq_left hτ).symm
    · refine ((thm1569IsFlowLine_continuousAt hT hη hσW (hW0 hσW)).continuousWithinAt).congr
        (fun τ hτ => ite_eq_right hτ) hγ's
  have hU : (J ∪ W) \ {σs} ∈ 𝓝[≠] σs := sdiff_mem_nhdsWithin_compl (hJ'o.mem_nhds (Or.inr hσW)) _
  obtain ⟨htη, hrη, -⟩ := hη σs hσW
  have hat := thm1569IsFlowLine_of_punctured hT hx₀ (hW0 hσW) hU hpunct hcont
    (by rw [hγ's]; exact htη) (by rw [hγ's]; exact hrη)
  refine ⟨J ∪ W, γ', hJ'o, hJ'c, (ssubset_iff_of_subset subset_union_left).2
    ⟨σs, Or.inr hσW, hnot⟩, union_subset hJs hW0, fun σ hσ => ite_eq_left hσ, ?_⟩
  intro σ hσ
  by_cases e : σ = σs
  · subst e; exact hat σ rfl
  · exact hpunct σ ⟨hσ, e⟩

end Chart

/-! ## Finite endpoints -/

/-- **A proper open interval of negative times has a finite negative endpoint.** If
`J ⊊ (-∞, 0)` is a nonempty open interval, then some `σ* < 0` lies in `closure J ∖ J`, and for
some `δ₁ > 0` no point of `(σ* - δ₁, σ* + δ₁) ∖ J` other than `σ*` is adherent to `J`. -/
theorem thm1569_exists_endpoint {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected)
    (hJne : J.Nonempty) (hJs : J ⊆ Iio 0) (hJ : J ≠ Iio 0) :
    ∃ σs ∈ closure J, σs ∉ J ∧ σs < 0 ∧ ∃ δ₁ > 0, ∀ σ ∈ Ioo (σs - δ₁) (σs + δ₁), σ ∉ J →
      σ ≠ σs → ∀ᶠ τ in 𝓝 σ, τ ∉ J := by
  obtain ⟨σ₁, hσ₁⟩ := hJne
  by_cases hb : BddBelow J
  · set α := sInf J with hα
    have hαle : ∀ x ∈ J, α ≤ x := fun x hx => csInf_le hb hx
    have hnot : α ∉ J := by
      intro h
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo α h
      have : α - ε / 2 ∈ J := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      linarith [hαle _ this]
    have hlt : α < σ₁ := lt_of_le_of_ne (hαle _ hσ₁) (fun e => hnot (e ▸ hσ₁))
    refine ⟨α, csInf_mem_closure ⟨σ₁, hσ₁⟩ hb, hnot, hlt.trans (hJs hσ₁), σ₁ - α,
      by linarith, ?_⟩
    intro σ hσ hσJ hne
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [Iio_mem_nhds h] with τ hτ hτJ
      exact absurd (hαle _ hτJ) (not_le.2 hτ)
    · exfalso
      obtain ⟨j, hj, hjσ⟩ := exists_lt_of_csInf_lt ⟨σ₁, hσ₁⟩ h
      exact hσJ (hJc.out hj hσ₁ ⟨hjσ.le, by linarith [hσ.2]⟩)
  · have hba : BddAbove J := ⟨0, fun x hx => le_of_lt (hJs hx)⟩
    set β := sSup J with hβ
    have hleβ : ∀ x ∈ J, x ≤ β := fun x hx => le_csSup hba hx
    have hnot : β ∉ J := by
      intro h
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo β h
      have : β + ε / 2 ∈ J := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      linarith [hleβ _ this]
    have hβ0 : β ≤ 0 := csSup_le ⟨σ₁, hσ₁⟩ fun x hx => le_of_lt (hJs hx)
    have hβneg : β < 0 := by
      refine lt_of_le_of_ne hβ0 fun e => hJ ?_
      ext σ
      refine ⟨fun h => hJs h, fun h => ?_⟩
      obtain ⟨j, hj, hσj⟩ := exists_lt_of_lt_csSup ⟨σ₁, hσ₁⟩ (show σ < β by rw [e]; exact h)
      obtain ⟨j', hj', hj'σ⟩ := not_bddBelow_iff.1 hb σ
      exact hJc.out hj' hj ⟨hj'σ.le, hσj.le⟩
    have hlt : σ₁ < β := lt_of_le_of_ne (hleβ _ hσ₁) (fun e => hnot (e ▸ hσ₁))
    refine ⟨β, csSup_mem_closure ⟨σ₁, hσ₁⟩ hba, hnot, hβneg, β - σ₁, by linarith, ?_⟩
    intro σ hσ hσJ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exfalso
      obtain ⟨j, hj, hσj⟩ := exists_lt_of_lt_csSup ⟨σ₁, hσ₁⟩ h
      exact hσJ (hJc.out hσ₁ hj ⟨by linarith [hσ.1], hσj.le⟩)
    · filter_upwards [Ioi_mem_nhds h] with τ hτ hτJ
      exact absurd (hleβ _ hτJ) (not_le.2 hτ)

/-! ## The endpoint-limit child -/

variable (E) in
/-- **Child (convergence at a finite endpoint).** In the setting of
`Thm1569ContinuationStatement`, let `γ` be a flow line of `∂_𝔱 - ∇f` on a nonempty open
interval `J ⊊ (-∞, 0)` along which `σ ↦ 𝒩_{γ σ}(a|σ|)` is constant for every `a > 0`. Then at
every finite endpoint `σ* < 0` of `J` (`σ* ∈ closure J ∖ J`), `γ σ` converges in the natural
topology, as `σ → σ*` in `J`, to a regular point at time `σ*`.

Source: Bamler III, arXiv:2009.03243v2, TeX l.5725 ("As before, using Theorem 15.45, we obtain
that `γ` is defined on all of `ℝ`"), referring to the reduction in the proof of Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, TeX l.5521–5522: Theorem 15.45(b) and Lemma 15.16(g)) and to
Lemma 15.27(b4). *Why true:* fix `σ₀ ∈ J`; by 15.45(c) (`NashTransferCoreStatement`) some
`r₀ > 0` has `𝒩_{γ σ₀}(r₀²) ≥ -ε₀`, so with `a = r₀²/|σ₀|` the constancy gives
`𝒩_{γ σ}(a|σ|) ≥ -ε₀` on `J`; by 15.45(b) (`Thm1545bStatement'`, on far-tail windows through
`limitRowWindowNashSupportRow'`; the kernel null condition is automatic for `Δ ≥ 3`, Thm
15.28(b)) the parabolic neighbourhoods `P(γ σ; ε₀ √(a|σ|))` are unscathed in `ℛ` with
`|Rm| ≤ (ε₀² a|σ|)⁻¹`. As `|σ| → |σ*| > 0` this is a uniform regularity scale near `σ*`. With
the bound on `|∇f|` there ((15.70), and `f` invariant along the dilation flow by (15.71)) the
curve has bounded speed in these neighbourhoods, and with Lem 15.27(b4) (relative compactness
of `{η_r > 0} ∩ B`) it has a limit in `ℛ` at time `σ*`. -/
def Thm1569EndpointLimitStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E → Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement.{u} E → (∀ [NeZero n], Lem1527Statement.{u, u} n Δ) →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J.Nonempty →
          J ⊆ Iio 0 → J ≠ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          (∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J,
            limitPointedNash R.flow n (γ σ₁) (a * -σ₁) =
              limitPointedNash R.flow n (γ σ₂) (a * -σ₂)) →
          ∀ σs ∈ closure J, σs ∉ J → σs < 0 →
            ∃ y ∈ R.flow.regularPart, (y.time : ℝ) = σs ∧ Tendsto γ (𝓝[J] σs) (𝓝 y)

/-! ## The closure -/

/-- **Continuation of flow lines (Theorem 15.69, `Δ ≥ 3`), over the endpoint-limit child.**
A finite endpoint `σ* < 0` exists (`thm1569_exists_endpoint`); `γ` converges there to a regular
point `y` (the child); the proved local flow line `thm1569LocalFlowLine` through `y` is glued on
past `σ*` (`thm1569_glue_endpoint`). -/
theorem thm1569Continuation_of_endpointLimit {n Δ : ℕ}
    (hA : Thm1569EndpointLimitStatement.{u} E n Δ) : Thm1569ContinuationStatement.{u} E n Δ := by
  intro _ h1545 hn hΔ h3 hN hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJne
    hJs hJ hfl hent
  have hT : R.times = Iic 0 := hZ.2.1
  obtain ⟨σs, hcl, hnot, hneg, δ₁, hδ₁, hfar⟩ := thm1569_exists_endpoint hJo hJc hJne hJs hJ
  obtain ⟨y, hy, hyt, hyl⟩ := hA h1545 hn hΔ h3 hN hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc
    hker J γ hJo hJc hJne hJs hJ hfl hent σs hcl hnot hneg
  obtain ⟨J₀, hJ₀o, -, hyJ₀, hJ₀s, η, hη0, hηfl⟩ := thm1569LocalFlowLine E hn hΔ h3 hN hL Y Z
    hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker y hy (by rw [hyt]; exact hneg)
  rw [hyt] at hyJ₀ hη0
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.1 hJ₀o σs hyJ₀
  rw [Real.ball_eq_Ioo] at hball
  set δ := min δ₁ δ₂
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : Ioo (σs - δ) (σs + δ) ⊆ Ioo (σs - δ₁) (σs + δ₁) :=
    Ioo_subset_Ioo (by linarith [min_le_left δ₁ δ₂]) (by linarith [min_le_left δ₁ δ₂])
  have hsub₂ : Ioo (σs - δ) (σs + δ) ⊆ J₀ := (Ioo_subset_Ioo
    (by linarith [min_le_right δ₁ δ₂]) (by linarith [min_le_right δ₁ δ₂])).trans hball
  exact thm1569_glue_endpoint hT hx₀ hJo hJc hJs hδ0 (hsub₂.trans hJ₀s) hcl hnot
    (fun σ hσ => hfar σ (hsub₁ hσ)) hfl (hηfl.mono hsub₂) (by rw [hη0]; exact hyl)

/-- **Theorem 15.69, completeness of `∂_𝔱 - ∇f` (`Δ ≥ 3`)**, with the local flow line child
proved (`thm1569LocalFlowLine`) and continuation reduced to the endpoint-limit child, over
entropy constancy and Lane B's primed Theorem 15.45(b). -/
theorem thm1569Completeness_of_endpointLimit {n Δ : ℕ}
    (hEnt : Thm1569EntropyConstancyStatement.{u} E n Δ)
    (hA : Thm1569EndpointLimitStatement.{u} E n Δ)
    (h1545 : ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E) :
    Thm1569CompletenessStatement.{u} E n Δ :=
  thm1569Completeness_of_children (thm1569LocalFlowLine E) hEnt
    (thm1569Continuation_of_endpointLimit hA) h1545

/-- **Theorem 15.69, completeness (`Δ ≥ 3`)**, with entropy constancy over its leaves
(`thm1569EntropyConstancy_of_leaves`), local flow lines proved, and continuation over the
endpoint-limit child. -/
theorem thm1569Completeness_of_leaves {n Δ : ℕ}
    (hcov : Thm1528CoverStatement.{u} E n Δ) (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hback : Thm1569BackwardNonSurvivorNullStatement.{u} E n Δ)
    (hopen : Thm1569SurvivorsOpenStatement.{u} E n Δ)
    (hT : Thm1569SurvivorTransportStatement.{u} E n Δ)
    (hA : Thm1569EndpointLimitStatement.{u} E n Δ)
    (h1545 : ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E) :
    Thm1569CompletenessStatement.{u} E n Δ :=
  thm1569Completeness_of_endpointLimit
    (thm1569EntropyConstancy_of_leaves hcov hsel hback hopen hT) hA h1545

end RicciFlow.Bamler.Structure
