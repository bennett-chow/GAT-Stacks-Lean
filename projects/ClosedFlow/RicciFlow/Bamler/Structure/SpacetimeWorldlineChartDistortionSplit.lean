/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeWorldlinePullbackDistortionSplit

/-! # (Hi-2a-1) over the one-chart step of the worldline distortion

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804
("bounded distortion of distances"). The node (Hi-2a-1) `SpacetimeWorldlineChartDistortionStatement`
(`SpacetimeWorldlinePullbackDistortionSplit.lean`) is reduced to one child:

* (Hi-2a-1a) `SpacetimeWorldlineChartStepStatement` (open child): the chart representation with
  the distortion bound `SpacetimeWorldlineChartBoundAt` at a time `a` propagates to a time `b`
  farther from `t` (`a ∈ uIcc t b`) when one atlas chart `ψ` through `φ(c₀, t)(a)` contains the
  times between `a` and `b`.

The glue `spacetimeWorldlineChartDistortion_of_step` replaces the Lebesgue-number subdivision of
the J445 route by a connectedness induction on `uIcc t t'` (`IsPreconnected.induction₂'`) for
the prefix property "`SpacetimeWorldlineChartBoundAt` holds at every time between `t` and `s`":
near every `s` of the segment one atlas chart through `φ(c₀, t)(s)` covers a small interval of
times, and inside it (Hi-2a-1a) moves the bound from `s` (or from the nearby time) outwards.
The base case `s = t` is the chart `φ` itself with `θ = id`.

Main results:
* `spacetimeWorldlineChartDistortion_of_step` : (Hi-2a-1) ⇐ (Hi-2a-1a);
* `regularParabolicBallSliceDepth_of_chartStep` : (ii-b) ⇐ (Hi-2a-1a);
* `nashRowLimitCurvatureRadiusFloor'_of_rebase_exit_chartStep` :
  B1-iii ⇐ (S-1) + (S-2) + (Hi-2a-1a).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry RicciFlow.Geometry
open scoped Topology Manifold ContDiff

universe u uE

namespace RicciFlow.Bamler.Structure

/-- **The worldline distortion bound at time `s`.** For a Ricci flow spacetime `𝓢`, an atlas
chart `φ`, `t ∈ I'_φ`, `c₀ ∈ M'_φ`, `W ⊆ M'_φ` and `K`: there are an open `V ∋ c₀`, `V ⊆ W`, an
atlas chart `ψ` with `s ∈ ψ.times` and a local diffeomorphism `θ : M'_φ → M'_ψ` on `V` with
`φ(c, t)(r) = ψ(θ c, r)` for `c ∈ V` and every `r ∈ ψ.times`, and
`g'_{ψ,s}(dθ v, dθ v) ≤ exp(2 n K |s - t|) g'_{φ,t}(v, v)` on `V` (`n = dim φ`). -/
def SpacetimeWorldlineChartBoundAt {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (K : ℝ) (φ : SpacetimeChart I 𝓜 𝓢.time) (t : ℝ)
    (ht : t ∈ φ.times) (c₀ : φ.Carrier) (W : Set φ.Carrier) (s : ℝ) : Prop :=
  ∃ V : TopologicalSpace.Opens φ.Carrier, c₀ ∈ V ∧ (V : Set φ.Carrier) ⊆ W ∧
    ∃ ψ ∈ 𝓢.atlas, s ∈ ψ.times ∧ ∃ θ : φ.Carrier → ψ.Carrier,
      IsLocalDiffeomorphOn (𝓡 φ.dim) (𝓡 ψ.dim) ∞ θ V ∧
      (∀ c ∈ (V : Set φ.Carrier), ∀ r (hr : r ∈ ψ.times),
        𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) r = ψ (θ c, ⟨r, hr⟩)) ∧
      ∀ c ∈ (V : Set φ.Carrier), ∀ v : TangentSpace (𝓡 φ.dim) c,
        (ψ.metric s).inner (θ c) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) θ c v)
            (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) θ c v) ≤
          Real.exp (2 * (φ.dim : ℝ) * K * |s - t|) * (φ.metric t).inner c v v

/-- **(Hi-2a-1a) One chart step of the worldline distortion bound.** Let `𝓢` be a Ricci flow
spacetime with `sup_P |Rm| ≤ K`, `φ` an atlas chart, `t ∈ I'_φ`, `c₀ ∈ W ⊆ M'_φ`, and `a`, `b`
times with `a` between `t` and `b`, such that for `c ∈ W` the point `φ(c, t)` survives on the
times between `a` and `b` with worldline in `P` there. Let `ψ` be an atlas chart whose time
interval contains the times between `a` and `b` and whose range contains `φ(c₀, t)(a)`. Then the
distortion bound `SpacetimeWorldlineChartBoundAt` at `a` gives the one at `b`.

*Why true.* From the representation `(V, ψ_a, θ_a)` at `a`, `exists_chartRep_of_chartRep`
(through `φ(c₀, t)(a) ∈ range ψ`) gives `θ' = χ ∘ θ_a`, a local diffeomorphism at `c₀`, with
`φ(c, t)(r) = ψ(θ' c, r)` for `c` near `c₀` and `r ∈ ψ.times`; shrink `V` to an open `V'` on which
`θ'` is a local diffeomorphism. (1) At time `a`, both `ψ_a(θ_a c, a)` and `ψ(θ' c, a)` equal
`φ(c, t)(a)`, so near `c` we have `θ' = χ_c ∘ θ_a` for the compatibility map `χ_c` of `ψ_a` and `ψ`
at `(θ_a c, a)` (injectivity of `ψ`), which pulls `g'_{ψ,a}` back to `g'_{ψ_a,a}`; the chain rule
gives `g'_{ψ,a}(dθ' v, dθ' v) = g'_{ψ_a,a}(dθ_a v, dθ_a v)`. (2) For `r` between `a` and `b`,
`ψ(θ' c, r) = φ(c, t)(r) ∈ P`, so `|Rm_{g'_{ψ,r}}|(θ' c) ≤ K` (`RmBoundedOn`), and
`IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le` gives
`g'_{ψ,b}(w, w) ≤ exp(2 n K |b - a|) g'_{ψ,a}(w, w)` with `n = dim ψ = dim φ` (`θ'` is a local
diffeomorphism). (3) Since `a` is between `t` and `b`, `|b - t| = |b - a| + |a - t|`, and the two
exponential factors multiply.

*Size.* 80–120 lines: (1) is a compatibility-isometry lemma (40–60), (2)–(3) the Grönwall read
in `ψ` (40–60). -/
def SpacetimeWorldlineChartStepStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (P : Set 𝓜)
    (K : ℝ), 𝓢.RmBoundedOn P K → ∀ φ ∈ 𝓢.atlas, ∀ (t : ℝ) (ht : t ∈ φ.times)
    (c₀ : φ.Carrier) (W : Set φ.Carrier) (a b : ℝ),
    (∀ c ∈ W, ∀ r ∈ uIcc a b, r ∈ 𝓢.survivalTimes (φ (c, ⟨t, ht⟩)) ∧
      𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) r ∈ P) →
    a ∈ uIcc t b → ∀ ψ ∈ 𝓢.atlas, uIcc a b ⊆ ψ.times →
    𝓢.survivalPoint (φ (c₀, ⟨t, ht⟩)) a ∈ range ψ →
    SpacetimeWorldlineChartBoundAt 𝓢 K φ t ht c₀ W a →
    SpacetimeWorldlineChartBoundAt 𝓢 K φ t ht c₀ W b

/-- Of two times `s`, `r` on one side of `t`, a time `x` between `t` and `r` lies between `t` and
`s`, or else `s` lies between `t` and `x` and `x` between `s` and `r`. -/
theorem mem_uIcc_or_between_of_mem_uIcc {t u s r x : ℝ} (hs : s ∈ uIcc t u)
    (hr : r ∈ uIcc t u) (hx : x ∈ uIcc t r) :
    x ∈ uIcc t s ∨ (s ∈ uIcc t x ∧ x ∈ uIcc s r) := by
  rcases le_total t u with htu | htu
  · rw [uIcc_of_le htu] at hs hr
    rw [uIcc_of_le hr.1] at hx
    rcases le_total x s with hxs | hsx
    · exact Or.inl (mem_uIcc.2 (Or.inl ⟨hx.1, hxs⟩))
    · exact Or.inr ⟨mem_uIcc.2 (Or.inl ⟨hs.1, hsx⟩), mem_uIcc.2 (Or.inl ⟨hsx, hx.2⟩)⟩
  · rw [uIcc_of_ge htu] at hs hr
    rw [uIcc_of_ge hr.2] at hx
    rcases le_total s x with hsx | hxs
    · exact Or.inl (mem_uIcc.2 (Or.inr ⟨hsx, hx.2⟩))
    · exact Or.inr ⟨mem_uIcc.2 (Or.inr ⟨hxs, hs.2⟩), mem_uIcc.2 (Or.inr ⟨hx.1, hxs⟩)⟩

/-- **(Hi-2a-1) ⇐ (Hi-2a-1a).** Let `R(s)` be `SpacetimeWorldlineChartBoundAt` at `s` and
`Q(s)` the prefix property "`R(s₁)` for every `s₁` between `t` and `s`". `Q(t)` holds with the
chart `φ` and `θ = id`. Near every `s` of `J = uIcc t t'` an atlas chart `ψ` through `φ(c₀, t)(s)`
contains the times of a small interval around `s` (open in `I ⊇ J`), and `φ(c₀, t)(r) ∈ range ψ`
there (`survivalPoint_eq_chart_of_mem_times`); for `r` in that interval, (Hi-2a-1a) moves `R` from
`s` to the times between `s` and `r` beyond `s`, and from `r` to those between `r` and `s` beyond
`r`, so `Q(s) ↔ Q(r)`. `J` is preconnected, so `Q(t')`, and `R(t')` is the conclusion. -/
theorem spacetimeWorldlineChartDistortion_of_step
    (hstep : SpacetimeWorldlineChartStepStatement.{u}) :
    SpacetimeWorldlineChartDistortionStatement.{u} := by
  intro I 𝓜 _ 𝓢 P K hRm φ hφ t ht t' c₀ W hW hwl
  set J : Set ℝ := uIcc t t' with hJdef
  set x₀ := φ (c₀, ⟨t, ht⟩) with hx₀
  have hJ : J.OrdConnected := ordConnected_uIcc
  have htime : ∀ c : φ.Carrier, 𝓢.time (φ (c, ⟨t, ht⟩)) = t := fun c => 𝓢.time_chart_apply _ _
  have hW' : ∀ c ∈ W, ∀ r ∈ J, r ∈ 𝓢.survivalTimes (φ (c, ⟨t, ht⟩)) ∧
      𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) r ∈ P := fun c hc r hr =>
    ⟨RicciFlowSpacetime.mem_survivalTimes_of_mem_uIcc (𝓢 := 𝓢) (hwl c hc).1
      (by rw [htime]; exact hr), (hwl c hc).2 r hr⟩
  have hc₀W : c₀ ∈ W := mem_of_mem_nhds hW
  let R : ℝ → Prop := SpacetimeWorldlineChartBoundAt 𝓢 K φ t ht c₀ W
  let Q : ℝ → Prop := fun s => ∀ s₁ ∈ uIcc t s, R s₁
  have hRt : R t := by
    refine ⟨⟨interior W, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hW, interior_subset,
      φ, hφ, ht, id,
      (Diffeomorph.refl (𝓡 φ.dim) φ.Carrier ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _,
      fun c _ r hr =>
        (RicciFlowSpacetime.survivesTo_chart_of_mem_times hφ c ht hr).survivalPoint_eq, ?_⟩
    intro c _ v
    rw [mfderiv_id, sub_self, abs_zero, mul_zero, Real.exp_zero, one_mul]
    exact le_rfl
  have hQt : Q t := by
    intro s₁ hs₁
    rw [uIcc_self, mem_singleton_iff] at hs₁
    rw [hs₁]
    exact hRt
  have hJI : J ⊆ I := fun r hr => 𝓢.survivalTimes_subset x₀ (hW' c₀ hc₀W r hr).1
  have step : ∀ a ∈ J, ∀ b ∈ J, a ∈ uIcc t b → ∀ ψ ∈ 𝓢.atlas, uIcc a b ⊆ ψ.times →
      𝓢.survivalPoint x₀ a ∈ range ψ → R a → R b :=
    fun a ha b hb hab ψ hψ habψ hmem hRa =>
      hstep 𝓢 P K hRm φ hφ t ht c₀ W a b
        (fun c hc r hr => hW' c hc r (hJ.uIcc_subset ha hb hr)) hab ψ hψ habψ hmem hRa
  have hloc : ∀ s ∈ J, ∀ᶠ r in 𝓝[J] s, (Q s → Q r) ∧ (Q r → Q s) := by
    intro s hs
    obtain ⟨ψ, hψ, ⟨b₀, ⟨s', hs'⟩⟩, hb₀⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint x₀ s)
    obtain rfl : s' = s :=
      (ψ.time_eq_of_apply_eq hb₀).symm.trans (𝓢.time_survivalPoint (hW' c₀ hc₀W s hs).1)
    obtain ⟨ε, hε, hεψ⟩ :=
      Metric.mem_nhdsWithin_iff.1 (nhdsWithin_mono s' hJI (ψ.times_mem_nhdsWithin s' hs'))
    have hN : (Metric.ball s' ε ∩ J).OrdConnected := by
      rw [Real.ball_eq_Ioo]
      exact ordConnected_Ioo.inter hJ
    filter_upwards [inter_mem_nhdsWithin J (Metric.ball_mem_nhds s' hε)] with r hr
    have hseg : uIcc s' r ⊆ ψ.times := fun x hx =>
      hεψ (hN.uIcc_subset ⟨Metric.mem_ball_self hε, hs⟩ ⟨hr.2, hr.1⟩ hx)
    have hsegJ : uIcc s' r ⊆ J := hJ.uIcc_subset hs hr.1
    have hmemψ : ∀ a ∈ uIcc s' r, 𝓢.survivalPoint x₀ a ∈ range ψ := fun a ha =>
      ⟨(b₀, ⟨a, hseg ha⟩), (RicciFlowSpacetime.survivalPoint_eq_chart_of_mem_times hψ hs'
        hb₀.symm (hseg ha)).symm⟩
    refine ⟨fun hQ s₁ hs₁ => ?_, fun hQ s₁ hs₁ => ?_⟩
    · rcases mem_uIcc_or_between_of_mem_uIcc hs hr.1 hs₁ with h | ⟨h₁, h₂⟩
      · exact hQ s₁ h
      · have hsub : uIcc s' s₁ ⊆ uIcc s' r := uIcc_subset_uIcc left_mem_uIcc h₂
        exact step s' hs s₁ (hsegJ (hsub right_mem_uIcc)) h₁ ψ hψ (hsub.trans hseg)
          (hmemψ s' left_mem_uIcc) (hQ s' right_mem_uIcc)
    · rcases mem_uIcc_or_between_of_mem_uIcc hr.1 hs hs₁ with h | ⟨h₁, h₂⟩
      · exact hQ s₁ h
      · have hsub : uIcc r s₁ ⊆ uIcc s' r := by
          rw [uIcc_comm s' r]
          exact uIcc_subset_uIcc left_mem_uIcc h₂
        exact step r hr.1 s₁ (hsegJ (hsub right_mem_uIcc)) h₁ ψ hψ (hsub.trans hseg)
          (hmemψ r right_mem_uIcc) (hQ r right_mem_uIcc)
  have hQt' : Q t' := isPreconnected_uIcc.induction₂' (fun a b => Q a → Q b) hloc
    (fun _ _ _ _ _ _ h₁ h₂ h => h₂ (h₁ h)) left_mem_uIcc right_mem_uIcc hQt
  obtain ⟨V, hc₀V, hVW, ψ, hψ, ht', θ, hθ, hrep, hbd⟩ := hQt' t' right_mem_uIcc
  exact ⟨V, hc₀V, hVW, ψ, hψ, ht', θ, hθ.contMDiffOn.of_le (by simp),
    fun c hc => hrep c hc t' ht', hbd⟩

/-- **(ii-b) ⇐ (Hi-2a-1a)**, through (Hi-2a-1) and (Hi-2a). -/
theorem regularParabolicBallSliceDepth_of_chartStep
    (hstep : SpacetimeWorldlineChartStepStatement.{u}) :
    RegularParabolicBallSliceDepthStatement.{u} :=
  regularParabolicBallSliceDepth_of_chartDistortion
    (spacetimeWorldlineChartDistortion_of_step hstep)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (S-1), (S-2), (Hi-2a-1a)**. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_rebase_exit_chartStep
    (hreb : RegularStarBoxSliceStepRebaseStatement.{u})
    (hexit : RegularStarBoxSliceStepExitStatement.{u})
    (hstep : SpacetimeWorldlineChartStepStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_rebase_exit_chartDistortion hreb hexit
    (spacetimeWorldlineChartDistortion_of_step hstep)

end RicciFlow.Bamler.Structure
