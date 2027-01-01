/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ContinuationProof
import RicciFlow.Analysis.Manifold.TimeDependentFlowSmoothFD

/-! # Theorem 15.69: the survivors of `∂_𝔱 - ∇f` are open

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (TeX l.5581), proof
paragraph "Next, suppose that `Δ ≥ 3`" (TeX l.5722–5724), with the mass count
`eq_int_t1_int_t2` of Claim 15.65 (TeX l.5537–5541), which needs the survivors `S₁` to be
measurable. This file proves the frozen child `Thm1569SurvivorsOpenStatement`
(`Thm1569EntropyConstancyProof.lean`) as `thm1569SurvivorsOpen`, with no open children.

## Proof

1. *Regular points are separated* (`thm1569_eq_of_inseparable_regular`): the natural topology
   is R1, and a regular chart image is an open Hausdorff neighbourhood.
2. *Uniqueness of flow lines* (`thm1569_flowLine_eqOn`): chart lifts solve the same smooth
   time-dependent ODE (Mathlib's local uniqueness for the suspension), and disagreement is open
   by step 1; connectedness concludes.
3. *Chart integral curves are flow lines in every chart* (`thm1569_isFlowLine_of_chart`), by
   compatibility of regular charts and naturality of the gradient under local isometries.
4. *Local flow box* (`thm1569_localFlowBox`): Lane C's jointly smooth local flow
   (`exists_smooth_timeDependent_localFlow_fd`) for `-∇f` in a regular chart.
5. *Continuity method* (`thm1569_isOpen_survivors`): along the compact interval `[s, s']` the
   property "a slice neighbourhood of `y` flows to time `t`, continuously at `y`" is locally
   constant, by steps 2 and 4 and gluing; so it holds at `s'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Flow

variable {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- **Regular points are separated.** A point inseparable from a regular point equals it: the
image of a regular chart is an open neighbourhood, homeomorphic to a Hausdorff space. -/
theorem thm1569_eq_of_inseparable_regular {I : Set ℝ} {F : MetricFlow.{u} I}
    {x y : F.SpaceTime} (hx : x ∈ F.regularPart) (hxy : Inseparable x y) : x = y := by
  obtain ⟨c, -, a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := (hxy.mem_open_iff c.isOpen_range_toSpaceTime).1 ⟨a, rfl⟩
  have h : Inseparable a b :=
    c.isOpenEmbedding_toSpaceTime.isInducing.inseparable_iff.1 hxy
  rw [h.eq]

/-- **A chart window.** Around an interior chart time `σ < 0` there is an interval `(a, b)` of
interior negative chart times on which the metric is jointly smooth and the potential is jointly
smooth in the chart. -/
theorem thm1569_chartWindow (hT : R.times = Iic 0) (n : ℕ) {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0) (c : R.flow.RegularChart) {σ : ℝ} (hσ : σ ∈ interior c.times)
    (hs₀ : σ < 0) :
    ∃ a b : ℝ, a < σ ∧ σ < b ∧ Ioo a b ⊆ interior c.times ∩ Iio 0 ∧
      MetricFamilyLocallySmoothOn c.metric a b ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × c.Carrier => c.chartValue (thm1569Potential R.flow n x₀) z.1 z.2)
        (Ioo a b ×ˢ univ) := by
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
  refine ⟨σ - δ, σ + δ, by linarith, by linarith, hab.trans hO, ?_, ?_⟩
  · exact c.isRicciFlowOn.locallySmooth _ (interior_subset (hO hamem).1) _
      (interior_subset (hO hbmem).1) (by linarith)
  · exact thm1569_chartValue_potential_contMDiffOn hT n x₀ c (hOk _ hamem) (hOk _ hbmem)
      (by linarith) fun s hs => thm1569_mem_openTimes (hO (hab hs)).1

/-- The negative gradient field of a jointly smooth function is jointly `C^∞` on the open slab
of a jointly smooth metric family. -/
theorem thm1569_negGradient_contMDiffOn {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 d) M} {a b : ℝ} (hg : MetricFamilyLocallySmoothOn g a b)
    {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2)
      (Ioo a b ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun z : ℝ × M => (⟨z.2, -gradientFun (g z.1) (F z.1) z.2⟩ : TangentBundle (𝓡 d) M))
      (Ioo a b ×ˢ univ) := by
  have hopen : IsOpen (Ioo a b ×ˢ (univ : Set M)) := isOpen_Ioo.prod isOpen_univ
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun s => -F s) (Ioo a b ×ˢ univ) := hF.neg
  have h := RicciFlow.Geometry.Metric.Family.contMDiffOn_gradient_family g
    (metricFamily_contMDiffOn_Ioo hg) hu
  refine h.congr fun z hz => ?_
  have hFz : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (F z.1) z.2 :=
    ((hF.contMDiffAt (hopen.mem_nhds hz)).comp z.2
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  simp only [gradientFun_neg (g z.1) hFz]

/-- **Chart lifts of a flow line are integral curves near the time.** If `γ` is a flow line on
a neighbourhood of `σ < 0` and `c(p, σ) = γ σ` for an interior chart time `σ`, the lift `β`
of `γ` through `p` solves `β' = -∇f` at all times near `σ`. -/
theorem thm1569_lift_eventually {n : ℕ} {x₀ : R.flow.SpaceTime}
    {γ : ℝ → R.flow.SpaceTime} {J : Set ℝ} (hJ : IsOpen J)
    (hfl : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J) {σ : ℝ} (hσJ : σ ∈ J)
    (c : R.flow.RegularChart) (hσ : σ ∈ interior c.times) (p : c.Carrier)
    (hp : c.toSpaceTime (p, ⟨σ, interior_subset hσ⟩) = γ σ) :
    ∃ β : ℝ → c.Carrier, β σ = p ∧
      (∀ᶠ τ in 𝓝 σ, ∀ h : τ ∈ c.times, c.toSpaceTime (β τ, ⟨τ, h⟩) = γ τ) ∧
      ∀ᶠ τ in 𝓝 σ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 c.dim) β τ ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun (c.metric τ) (c.chartValue (thm1569Potential R.flow n x₀) τ) (β τ))) := by
  obtain ⟨-, -, hc⟩ := hfl σ hσJ
  obtain ⟨β, hβ0, hL, -⟩ := hc c hσ p hp
  refine ⟨β, hβ0, hL, ?_⟩
  filter_upwards [hJ.mem_nhds hσJ, isOpen_interior.mem_nhds hσ, hL.eventually_nhds]
    with s hsJ hsI h3
  obtain ⟨-, -, hc'⟩ := hfl s hsJ
  obtain ⟨β', hβ'0, hev', hd'⟩ := hc' c hsI (β s) (h3.self_of_nhds (interior_subset hsI))
  have heq : β =ᶠ[𝓝 s] β' := by
    filter_upwards [hev', h3, isOpen_interior.mem_nhds hsI] with τ k1 k2 k3
    have hτ := interior_subset k3
    exact congrArg Prod.fst (c.injective_toSpaceTime ((k2 hτ).trans (k1 hτ).symm))
  have hcv : c.chartValue (thm1569Potential R.flow n x₀) s =
      fun q => thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨s, interior_subset hsI⟩)) :=
    funext fun q => c.chartValue_of_mem _ (interior_subset hsI) q
  rw [hcv, ← hβ'0]
  exact hd'.congr_of_eventuallyEq heq

/-- **Local uniqueness of flow lines.** Two flow lines on an open set of negative times which
agree at a time agree near it: their chart lifts solve the same smooth time-dependent ODE
(Mathlib's `isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless`, applied to the
suspension on `ℝ × M'`). -/
theorem thm1569_flowLine_eventuallyEq (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0) {γ₁ γ₂ : ℝ → R.flow.SpaceTime} {K : Set ℝ} (hK : IsOpen K)
    (hK0 : K ⊆ Iio 0)
    (h₁ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ₁ K)
    (h₂ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ₂ K) {σ : ℝ} (hσK : σ ∈ K)
    (heq : γ₁ σ = γ₂ σ) : γ₁ =ᶠ[𝓝 σ] γ₂ := by
  obtain ⟨ht, hr, -⟩ := h₁ σ hσK
  have hs0 : σ < 0 := hK0 hσK
  obtain ⟨c, hcN, ⟨p, t⟩, hp⟩ := hr
  have hts : (t : ℝ) = σ := by rw [← ht, ← hp]; rfl
  have hcn : c.times ∈ 𝓝 σ := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hs0), ← ht]
    exact hcN
  have hint : σ ∈ interior c.times := mem_interior_iff_mem_nhds.2 hcn
  have ht' : (⟨σ, interior_subset hint⟩ : c.times) = t := Subtype.ext hts.symm
  have hp₁ : c.toSpaceTime (p, ⟨σ, interior_subset hint⟩) = γ₁ σ := by rw [ht']; exact hp
  obtain ⟨β₁, hβ₁, hL₁, hd₁⟩ := thm1569_lift_eventually hK h₁ hσK c hint p hp₁
  obtain ⟨β₂, hβ₂, hL₂, hd₂⟩ := thm1569_lift_eventually hK h₂ hσK c hint p (hp₁.trans heq)
  obtain ⟨a, b, ha, hb, -, hsm, hF⟩ := thm1569_chartWindow hT n hx₀ c hint hs0
  set V : ℝ → (q : c.Carrier) → TangentSpace (𝓡 c.dim) q := fun τ q =>
    -gradientFun (c.metric τ) (c.chartValue (thm1569Potential R.flow n x₀) τ) q with hV
  have hVs := negGradient_contMDiffAt hsm hF (σ := σ) ⟨ha, hb⟩ p
  have hsusp := contMDiffAt_timeDependentSuspension (V := V) hVs
  have hlift : ∀ β : ℝ → c.Carrier, (∀ᶠ τ in 𝓝 σ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 c.dim) β τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V τ (β τ)))) →
      IsMIntegralCurveAt (fun τ => (τ, β τ)) (timeDependentSuspension V) σ := by
    intro β hβ
    filter_upwards [hβ] with τ hτ
    refine ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) τ).prodMk hτ).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring (Prod.ext ?_ ?_)
    · change (1 : ℝ) = (1 : ℝ) • (1 : ℝ)
      rw [one_smul]
    · rfl
  have hE := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    (γ := fun τ => (τ, β₁ τ)) (γ' := fun τ => (τ, β₂ τ))
    (by simp only [hβ₁]; exact hsusp) (hlift β₁ hd₁) (hlift β₂ hd₂)
    (by simp only [hβ₁, hβ₂])
  filter_upwards [hE, hL₁, hL₂, hcn] with τ e k1 k2 hτ
  have e' : β₁ τ = β₂ τ := congrArg Prod.snd e
  rw [← k1 hτ, ← k2 hτ, e']

/-- **Uniqueness of flow lines.** Two flow lines on an open set `K` of negative times which agree
at one time of a preconnected `C ⊆ K` agree on `C`. Agreement is open by local uniqueness;
disagreement is open since distinct regular points have disjoint neighbourhoods (the natural
topology is R1, `thm1569_eq_of_inseparable_regular`). -/
theorem thm1569_flowLine_eqOn (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0) {γ₁ γ₂ : ℝ → R.flow.SpaceTime} {K : Set ℝ} (hK : IsOpen K)
    (hK0 : K ⊆ Iio 0)
    (h₁ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ₁ K)
    (h₂ : Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ₂ K) {C : Set ℝ}
    (hC : IsPreconnected C) (hCK : C ⊆ K) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ C) (heq : γ₁ σ₀ = γ₂ σ₀) :
    EqOn γ₁ γ₂ C := by
  set u : Set ℝ := {σ | γ₁ =ᶠ[𝓝 σ] γ₂} with hu
  set v : Set ℝ := {σ | ∀ᶠ τ in 𝓝 σ, γ₁ τ ≠ γ₂ τ} with hv
  have huo : IsOpen u := isOpen_iff_mem_nhds.2 fun σ hσ => hσ.eventually_nhds
  have hvo : IsOpen v := isOpen_iff_mem_nhds.2 fun σ hσ => (hσ.eventually_nhds :)
  have hcover : C ⊆ u ∪ v := by
    intro σ hσ
    by_cases e : γ₁ σ = γ₂ σ
    · exact Or.inl (thm1569_flowLine_eventuallyEq hT hx₀ hK hK0 h₁ h₂ (hCK hσ) e)
    · right
      have hns : ¬ Inseparable (γ₁ σ) (γ₂ σ) := fun hi =>
        e (thm1569_eq_of_inseparable_regular (h₁ σ (hCK hσ)).2.1 hi)
      have hdis := disjoint_nhds_nhds_iff_not_inseparable.2 hns
      have c₁ := thm1569IsFlowLine_continuousAt hT h₁ (hCK hσ) (hK0 (hCK hσ))
      have c₂ := thm1569IsFlowLine_continuousAt hT h₂ (hCK hσ) (hK0 (hCK hσ))
      obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := Filter.disjoint_iff.1 hdis
      filter_upwards [c₁.preimage_mem_nhds hU₁, c₂.preimage_mem_nhds hU₂] with τ k1 k2 k3
      exact Set.disjoint_left.1 hUU k1 (k3 ▸ k2)
  have hdisj : C ∩ (u ∩ v) = ∅ := by
    ext σ
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    exact h2.self_of_nhds h1.eq_of_nhds
  rcases (isPreconnected_iff_subset_of_disjoint.1 hC) u v huo hvo hcover hdisj with h | h
  · exact fun σ hσ => (h hσ).eq_of_nhds
  · exact absurd heq (h hσ₀).self_of_nhds

/-- **Chart integral curves are flow lines.** If `β` solves `β' = -∇f` in a regular chart at
the times of an open `K` of negative interior chart times, then `γ τ = c(β τ, τ)` is a flow line
on `K`, in every regular chart: chart transitions are local isometries
(`hcompat`), so they carry the gradient to the gradient (`mfderiv_gradientFun_eq_of_isometry`).
This is the last step of `thm1569LocalFlowLine_of_chartGradientFlow`, isolated. -/
theorem thm1569_isFlowLine_of_chart (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (c : R.flow.RegularChart) {K : Set ℝ} (hK : IsOpen K) (hKc : K ⊆ interior c.times ∩ Iio 0)
    {β : ℝ → c.Carrier}
    (hβ : ∀ s ∈ K, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 c.dim) β s ((1 : ℝ →L[ℝ] ℝ).smulRight
        (-gradientFun (c.metric s) (c.chartValue (thm1569Potential R.flow n x₀) s) (β s))))
    {γ : ℝ → R.flow.SpaceTime}
    (hγ : ∀ s ∈ K, ∀ h : s ∈ c.times, γ s = c.toSpaceTime (β s, ⟨s, h⟩)) :
    Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ K := by
  intro s hs
  have hsI := (hKc hs).1
  have hs0 := (hKc hs).2
  have hsO := thm1569_mem_openTimes hsI
  refine ⟨by rw [hγ s hs hsO.1]; rfl, by rw [hγ s hs hsO.1]; exact c.isRegularPoint _ hsO.2, ?_⟩
  intro c' hσ' p' hp'
  have hsO' := thm1569_mem_openTimes hσ'
  have hpp : c.toSpaceTime (β s, ⟨s, hsO.1⟩) = c'.toSpaceTime (p', ⟨s, hsO'.1⟩) :=
    (hγ s hs hsO.1).symm.trans hp'.symm
  obtain ⟨χ, U, Jt, hU, hβU, hχp, hJt, hJc, hJc', hdiff, hiso, htr⟩ :=
    hcompat c c' (β s, ⟨s, hsO⟩) (p', ⟨s, hsO'⟩) (Subtype.ext hpp)
  have hJt' : Jt ∈ 𝓝 s := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hs0)]
    exact hJt
  have hsJt : s ∈ Jt := mem_of_mem_nhds hJt'
  have htr' : ∀ y ∈ U, ∀ s' (h1 : s' ∈ c.openTimes) (h2 : s' ∈ c'.openTimes), s' ∈ Jt →
      c.toSpaceTime (y, ⟨s', h1.1⟩) = c'.toSpaceTime (χ y, ⟨s', h2.1⟩) :=
    fun y hy s' h1 h2 h3 => congrArg Subtype.val (htr y hy s' h1 h2 h3)
  have hβs := hβ s hs
  let χ₀ : c.Carrier → c'.Carrier := χ
  refine ⟨χ₀ ∘ β, hχp, ?_, ?_⟩
  · have hU' : β ⁻¹' U ∈ 𝓝 s := hβs.continuousAt.preimage_mem_nhds (hU.mem_nhds hβU)
    filter_upwards [hJt', hU', hK.mem_nhds hs] with s' h1 h2 h3 hs'c'
    rw [hγ s' h3 (interior_subset (hKc h3).1)]
    exact (htr' (β s') h2 s' (hJc h1) (hJc' h1) h1).symm
  · have hd : IsLocalDiffeomorphAt (𝓡 c.dim) (𝓡 c'.dim) ∞ χ₀ (β s) := hdiff ⟨β s, hβU⟩
    have hmd : MDifferentiableAt (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) := hd.mdifferentiableAt (by simp)
    have hf' := (thm1569_potential_slice_contMDiff hT n x₀ c' hσ'
      (by rw [hx₀]; exact hs0)).mdifferentiableAt (by simp) (x := χ₀ (β s))
    have hff : c.chartValue (thm1569Potential R.flow n x₀) s =ᶠ[𝓝 (β s)]
        (fun q => thm1569Potential R.flow n x₀ (c'.toSpaceTime (q, ⟨s, interior_subset hσ'⟩)))
          ∘ χ₀ := by
      filter_upwards [hU.mem_nhds hβU] with y hy
      rw [c.chartValue_of_mem _ hsO.1]
      exact congrArg (thm1569Potential R.flow n x₀) (htr' y hy s hsO hsO' hsJt)
    have hnat := mfderiv_gradientFun_eq_of_isometry (c.metric s) (c'.metric s) hd
      (hiso s hsJt (β s) hβU) hf' hff
    refine (HasMFDerivAt.comp s hmd.hasMFDerivAt hβs).congr_mfderiv ?_
    have key : ∀ (r : ℝ) (v : TangentSpace (𝓡 c.dim) (β s)),
        mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) (r • -v) =
          r • -(mfderiv (𝓡 c.dim) (𝓡 c'.dim) χ₀ (β s) v) := fun r v => by
      rw [map_smul, map_neg]
    exact ContinuousLinearMap.ext fun (r : ℝ) =>
      (key r _).trans (congrArg (fun v => r • -v) hnat)

/-- **Local flow box of `∂_𝔱 - ∇f`.** Around a regular
point `x` with `𝔱(x) < 0` there are an open `U ∋ x`, `ε > 0` and `Ψ` such that `Ψ x'` is a flow
line through every `x' ∈ U` on `(𝔱(x') - ε, 𝔱(x') + ε) ⊆ (-∞, 0)`, and for every time `r` the
map `x' ↦ Ψ x' r` is continuous where `|r - 𝔱(x')| < ε`. In a regular chart this is Lane C's
`exists_smooth_timeDependent_localFlow_fd` for the field `-∇f`. -/
theorem thm1569_localFlowBox (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {x : R.flow.SpaceTime} (hx : x ∈ R.flow.regularPart) (hx0 : (x.time : ℝ) < 0) :
    ∃ U : Set R.flow.SpaceTime, IsOpen U ∧ x ∈ U ∧ ∃ ε > (0 : ℝ),
      ∃ Ψ : R.flow.SpaceTime → ℝ → R.flow.SpaceTime,
        (∀ x' ∈ U, Ψ x' x'.time = x' ∧ Ioo ((x'.time : ℝ) - ε) (x'.time + ε) ⊆ Iio 0 ∧
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) (Ψ x')
            (Ioo ((x'.time : ℝ) - ε) (x'.time + ε))) ∧
        ∀ r : ℝ, ContinuousOn (fun x' => Ψ x' r) (U ∩ {x' | |r - (x'.time : ℝ)| < ε}) := by
  classical
  obtain ⟨c, hcN, ⟨p, t⟩, hp⟩ := hx
  have hxσ : (x.time : ℝ) = t := by rw [← hp]; rfl
  have hσ0 : (t : ℝ) < 0 := hxσ ▸ hx0
  have hcn : c.times ∈ 𝓝 (t : ℝ) := by
    rw [← nhdsWithin_eq_nhds.2 (thm1569_times_mem_nhds hT hσ0), ← hxσ]
    exact hcN
  have hint : (t : ℝ) ∈ interior c.times := mem_interior_iff_mem_nhds.2 hcn
  obtain ⟨a, b, ha, hb, hab, hsm, hF⟩ := thm1569_chartWindow hT n hx₀ c hint hσ0
  set V : ℝ → (q : c.Carrier) → TangentSpace (𝓡 c.dim) q := fun τ q =>
    -gradientFun (c.metric τ) (c.chartValue (thm1569Potential R.flow n x₀) τ) q with hV
  have hVs := thm1569_negGradient_contMDiffOn hsm hF
  obtain ⟨W, hWo, hzW, ε, hε, Φ, hΦ0, hΦ, hΦs⟩ :=
    exists_smooth_timeDependent_localFlow_fd (V := V) (isOpen_Ioo.prod isOpen_univ) hVs
      (z₀ := ((t : ℝ), p)) ⟨⟨ha, hb⟩, mem_univ _⟩
  have : Nonempty (c.Carrier × c.times) := ⟨(p, t)⟩
  set H := c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph c.toSpaceTime with hH
  set sw : c.Carrier × c.times → ℝ × c.Carrier := fun w => ((w.2 : ℝ), w.1) with hsw
  have hswc : Continuous sw := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  set κ : R.flow.SpaceTime → ℝ × c.Carrier := fun x' => sw (H.symm x') with hκ
  set U := H.target ∩ H.symm ⁻¹' (sw ⁻¹' W) with hU
  have hUo : IsOpen U := H.isOpen_inter_preimage_symm (hWo.preimage hswc)
  have htgt : ∀ x' ∈ U, x' ∈ range c.toSpaceTime := fun x' hx' => by
    have h := hx'.1
    rwa [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  have hinv : ∀ x' ∈ U, c.toSpaceTime (H.symm x') = x' := fun x' hx' =>
    c.isOpenEmbedding_toSpaceTime.toOpenPartialHomeomorph_right_inv c.toSpaceTime (htgt x' hx')
  have htime : ∀ x' ∈ U, (κ x').1 = (x'.time : ℝ) := fun x' hx' =>
    (c.toSpaceTime_time _).symm.trans (congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ))
      (hinv x' hx'))
  have hκW : ∀ x' ∈ U, κ x' ∈ W := fun x' hx' => hx'.2
  have hxU : x ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨_, hp⟩
    · change sw (H.symm x) ∈ W
      rw [← hp, hH, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact hzW
  -- the times reached from `U`
  have hIv : ∀ x' ∈ U, ∀ τ ∈ Ioo ((x'.time : ℝ) - ε) (x'.time + ε),
      τ - (κ x').1 ∈ Ioo (-ε) ε ∧ τ ∈ interior c.times ∩ Iio 0 := by
    intro x' hx' τ hτ
    have h1 : τ - (κ x').1 ∈ Ioo (-ε) ε := by
      rw [htime x' hx']; constructor <;> linarith [hτ.1, hτ.2]
    refine ⟨h1, hab ?_⟩
    have h2 := ((hΦ (κ x') (hκW x' hx') _ h1).1).1
    rwa [add_sub_cancel] at h2
  let Ψ : R.flow.SpaceTime → ℝ → R.flow.SpaceTime := fun x' r =>
    if h : r ∈ c.times then c.toSpaceTime (Φ (κ x') (r - (κ x').1), ⟨r, h⟩) else x'
  have hΨ : ∀ x' r (h : r ∈ c.times),
      Ψ x' r = c.toSpaceTime (Φ (κ x') (r - (κ x').1), ⟨r, h⟩) :=
    fun x' r h => by simp only [Ψ, dite_eq_left h]
  refine ⟨U, hUo, hxU, ε, hε, Ψ, fun x' hx' => ⟨?_, ?_, ?_⟩, ?_⟩
  · have hm : ((H.symm x').2 : ℝ) ∈ c.times := (H.symm x').2.2
    rw [← htime x' hx']
    change Ψ x' ((H.symm x').2 : ℝ) = x'
    rw [hΨ x' _ hm]
    have h0 : ((H.symm x').2 : ℝ) - (κ x').1 = 0 := sub_self _
    rw [h0, hΦ0 _ (hκW x' hx')]
    exact hinv x' hx'
  · exact fun τ hτ => (hIv x' hx' τ hτ).2.2
  · refine thm1569_isFlowLine_of_chart hT hx₀ hcompat c isOpen_Ioo
      (fun τ hτ => (hIv x' hx' τ hτ).2) (β := fun τ => Φ (κ x') (τ - (κ x').1)) ?_
      (fun τ _ h => hΨ x' τ h)
    intro τ hτ
    obtain ⟨h1, -⟩ := hIv x' hx' τ hτ
    have hd := (hΦ (κ x') (hκW x' hx') _ h1).2
    rw [add_sub_cancel] at hd
    have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun τ : ℝ => τ - (κ x').1) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (1 : ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasDerivAt_id' τ).sub_const (κ x').1).hasFDerivAt
    refine (hd.comp τ hs).congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
    change (r * 1) • V τ (Φ (κ x') (τ - (κ x').1)) = r • V τ (Φ (κ x') (τ - (κ x').1))
    rw [mul_one]
  · intro r
    by_cases hr : r ∈ c.times
    · have hc1 : ContinuousOn (fun x' => (κ x', r - (κ x').1))
          (U ∩ {x' | |r - (x'.time : ℝ)| < ε}) := by
        have hk : ContinuousOn κ (U ∩ {x' | |r - (x'.time : ℝ)| < ε}) :=
          (hswc.comp_continuousOn H.continuousOn_symm).mono fun x' hx' => hx'.1.1
        exact hk.prodMk (continuousOn_const.sub (continuous_fst.comp_continuousOn hk))
      have hmaps : MapsTo (fun x' => (κ x', r - (κ x').1))
          (U ∩ {x' | |r - (x'.time : ℝ)| < ε}) (W ×ˢ Ioo (-ε) ε) := by
        intro x' hx'
        refine ⟨hκW x' hx'.1, ?_⟩
        have h := abs_lt.1 (show |r - (x'.time : ℝ)| < ε from hx'.2)
        change r - (κ x').1 ∈ Ioo (-ε) ε
        rw [htime x' hx'.1]
        exact ⟨h.1, h.2⟩
      have hc2 := (hΦs.continuousOn.comp hc1 hmaps)
      have hc3 : Continuous fun q : c.Carrier => c.toSpaceTime (q, ⟨r, hr⟩) :=
        c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
      refine (hc3.comp_continuousOn hc2).congr fun x' _ => ?_
      exact hΨ x' r hr
    · intro x' hx'
      exfalso
      have h := abs_lt.1 (show |r - (x'.time : ℝ)| < ε from hx'.2)
      exact hr (interior_subset (hIv x' hx'.1 r ⟨by linarith [h.2], by linarith [h.1]⟩).2.1)

/-- **The survivors of `∂_𝔱 - ∇f` are open.** For
`R.times = (-∞, 0]` with compatible regular charts and any `s`, `s'`, the points of `𝒳_s` surviving
along `∂_𝔱 - ∇f` until `s'` form an open subset of `𝒳_s`.

Around a survivor `y` with flow line `β₀`, let `P t` (for `t` between `s` and `s'`) say: on a
neighbourhood of `y`, every `y'` has a flow line on an open interval containing `[s, t]`, whose
value at `t` is a function of `y'` continuous at `y` and equal to `β₀ t` at `y`. `P s` holds by
the local flow box at `y`; `P` is locally constant along `[s, s']`, by the local flow box at
`β₀ t` (`thm1569_localFlowBox`), gluing (`thm1569_flowLine_eqOn`) and continuity of `β₀`; so `P`
holds on the connected interval, and `P s'` is the claim. -/
theorem thm1569_isOpen_survivors (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {s s' : ℝ} (hs : s ∈ R.times) :
    IsOpen (thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs s') := by
  classical
  set f := thm1569Potential R.flow n x₀ with hf
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨J', β₀, hJ'o, hJ', hJ'0, hβ₀s, hfl₀⟩ := hy
  let ι : R.flow.Slice ⟨s, hs⟩ → R.flow.SpaceTime := fun y' => ⟨⟨s, hs⟩, y'⟩
  have hι : Continuous ι := continuous_sliceInclusion _ _
    (isLeftAccumulationTime_of_leftOpen (thm1569_ordConnected_times hT)
      (thm1569_exists_lt_times hT) hs)
  let P : ℝ → Prop := fun t => ∃ N ∈ 𝓝 y, ∃ G : R.flow.Slice ⟨s, hs⟩ → R.flow.SpaceTime,
    ContinuousAt G y ∧ G y = β₀ t ∧ ∀ y' ∈ N, ∃ l h : ℝ, ∃ β : ℝ → R.flow.SpaceTime,
      uIcc s t ⊆ Ioo l h ∧ Ioo l h ⊆ Iio 0 ∧ β s = ι y' ∧
      Thm1569IsFlowLine R.flow f β (Ioo l h) ∧ β t = G y'
  have hreg : ∀ t ∈ uIcc s s', β₀ t ∈ R.flow.regularPart ∧ ((β₀ t).time : ℝ) = t ∧ t < 0 :=
    fun t ht => ⟨(hfl₀ t (hJ' ht)).2.1, (hfl₀ t (hJ' ht)).1, hJ'0 (hJ' ht)⟩
  -- the base case
  have hbase : P s := by
    obtain ⟨hr, ht, h0⟩ := hreg s left_mem_uIcc
    obtain ⟨U, hUo, hxU, ε, hε, Ψ, hΨ, -⟩ :=
      thm1569_localFlowBox hT hx₀ hcompat hr (by rw [ht]; exact h0)
    have hιy : ι y = β₀ s := hβ₀s.symm
    refine ⟨ι ⁻¹' U, hι.continuousAt.preimage_mem_nhds (hUo.mem_nhds (hιy ▸ hxU)), ι,
      hι.continuousAt, hιy, fun y' hy' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hΨ (ι y') hy'
    refine ⟨s - ε, s + ε, Ψ (ι y'), ?_, h2, h1, h3, h1⟩
    rw [uIcc_self, singleton_subset_iff]
    exact ⟨by linarith, by linarith⟩
  -- local constancy
  have hstep : ∀ t ∈ uIcc s s', ∃ δ > (0 : ℝ), ∀ t₁ ∈ uIcc s s', ∀ t₂ ∈ uIcc s s',
      |t₁ - t| < δ → |t₂ - t| < δ → P t₁ → P t₂ := by
    intro t ht
    obtain ⟨hr, htt, ht0⟩ := hreg t ht
    obtain ⟨U, hUo, hxU, ε, hε, Ψ, hΨ, hΨc⟩ :=
      thm1569_localFlowBox hT hx₀ hcompat hr (by rw [htt]; exact ht0)
    have hc₀ := thm1569IsFlowLine_continuousAt hT hfl₀ (hJ' ht) ht0
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1 (hc₀.preimage_mem_nhds (hUo.mem_nhds hxU))
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (by positivity), ?_⟩
    intro t₁ ht₁ t₂ ht₂ h1 h2 hP
    obtain ⟨N, hN, G, hGc, hGy, hW⟩ := hP
    have hd1 : |t₁ - t| < δ₁ := h1.trans_le (min_le_left _ _)
    have hd2 : |t₂ - t₁| < ε := by
      have e1 := abs_lt.1 (h1.trans_le (min_le_right _ _))
      have e2 := abs_lt.1 (h2.trans_le (min_le_right _ _))
      rw [abs_lt]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    have ht₁U : β₀ t₁ ∈ U := hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hd1)
    have hGt : ∀ y' ∈ N, ((G y').time : ℝ) = t₁ := by
      intro y' hy'
      obtain ⟨l, h, β, hsub, -, -, hβfl, hβt⟩ := hW y' hy'
      rw [← hβt]
      exact (hβfl t₁ (hsub right_mem_uIcc)).1
    set S := U ∩ {x' : R.flow.SpaceTime | |t₂ - (x'.time : ℝ)| < ε} with hS
    have hN₁ : N ∩ G ⁻¹' U ∈ 𝓝 y :=
      inter_mem hN (hGc.preimage_mem_nhds (hUo.mem_nhds (hGy ▸ ht₁U)))
    have hGS : ∀ y' ∈ N ∩ G ⁻¹' U, G y' ∈ S := fun y' hy' =>
      ⟨hy'.2, by change |t₂ - ((G y').time : ℝ)| < ε; rw [hGt y' hy'.1]; exact hd2⟩
    let G₂ : R.flow.Slice ⟨s, hs⟩ → R.flow.SpaceTime := fun y' => Ψ (G y') t₂
    have hB : ∀ x' ∈ U, ((x'.time : ℝ)) = t₁ →
        Ψ x' t₁ = x' ∧ Ioo (t₁ - ε) (t₁ + ε) ⊆ Iio 0 ∧
          Thm1569IsFlowLine R.flow f (Ψ x') (Ioo (t₁ - ε) (t₁ + ε)) := by
      intro x' hx' e
      obtain ⟨k1, k2, k3⟩ := hΨ x' hx'
      rw [e] at k1 k2 k3
      exact ⟨k1, k2, k3⟩
    have ht₂B : t₂ ∈ Ioo (t₁ - ε) (t₁ + ε) := by
      have e := abs_lt.1 hd2; constructor <;> linarith [e.1, e.2]
    have huB : uIcc t₁ t₂ ⊆ Ioo (t₁ - ε) (t₁ + ε) :=
      (ordConnected_Ioo).uIcc_subset ⟨by linarith, by linarith⟩ ht₂B
    refine ⟨N ∩ G ⁻¹' U, hN₁, G₂, ?_, ?_, ?_⟩
    · have hT' : Tendsto G (𝓝 y) (𝓝[S] (G y)) :=
        tendsto_nhdsWithin_iff.2 ⟨hGc, Filter.mem_of_superset hN₁ hGS⟩
      exact (hΨc t₂ (G y) (hGS y (mem_of_mem_nhds hN₁))).tendsto.comp hT'
    · -- the flow from `β₀ t₁` is `β₀`
      obtain ⟨k1, k2, k3⟩ := hB (β₀ t₁) ht₁U (hreg t₁ ht₁).2.1
      have heq := thm1569_flowLine_eqOn hT hx₀ (isOpen_Ioo.inter hJ'o)
        (fun σ hσ => k2 hσ.1) (k3.mono inter_subset_left) (hfl₀.mono inter_subset_right)
        isPreconnected_uIcc (subset_inter huB ((uIcc_subset_uIcc ht₁ ht₂).trans hJ'))
        left_mem_uIcc k1
      change Ψ (G y) t₂ = β₀ t₂
      rw [hGy]
      exact heq right_mem_uIcc
    · intro y' hy'
      obtain ⟨l, h, β, hsub, hneg, hβs, hβfl, hβt⟩ := hW y' hy'.1
      obtain ⟨k1, k2, k3⟩ := hB (G y') hy'.2 (hGt y' hy'.1)
      set B := Ioo (t₁ - ε) (t₁ + ε) with hBdef
      have ht₁J : t₁ ∈ Ioo l h := hsub right_mem_uIcc
      have hEq : EqOn β (Ψ (G y')) (Ioo l h ∩ B) := by
        have hc : IsPreconnected (Ioo l h ∩ B) := by
          rw [hBdef, Ioo_inter_Ioo]; exact isPreconnected_Ioo
        exact thm1569_flowLine_eqOn hT hx₀ (isOpen_Ioo.inter isOpen_Ioo)
          (fun σ hσ => hneg hσ.1) (hβfl.mono inter_subset_left) (k3.mono inter_subset_right)
          hc subset_rfl (σ₀ := t₁) ⟨ht₁J, by constructor <;> linarith⟩ (hβt.trans k1.symm)
      have hun : Ioo l h ∪ B = Ioo (min l (t₁ - ε)) (max h (t₁ + ε)) :=
        Ioo_union_Ioo' (by linarith [ht₁J.2]) (by linarith [ht₁J.1])
      let γ : ℝ → R.flow.SpaceTime := fun σ => if σ ∈ B then Ψ (G y') σ else β σ
      have hγJ : ∀ σ ∈ Ioo l h, γ σ = β σ := fun σ hσ => by
        by_cases hσB : σ ∈ B
        · simp only [γ, hσB, ↓reduceIte]; exact (hEq ⟨hσ, hσB⟩).symm
        · simp only [γ, hσB, ↓reduceIte]
      refine ⟨min l (t₁ - ε), max h (t₁ + ε), γ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hun]
        exact uIcc_subset_uIcc_union_uIcc.trans (union_subset_union hsub huB)
      · rw [← hun]; exact union_subset hneg k2
      · rw [hγJ s (hsub left_mem_uIcc)]; exact hβs
      · rw [← hun]
        intro σ hσ
        by_cases hσB : σ ∈ B
        · refine thm1569IsFlowLine_congr (k3.mono (singleton_subset_iff.2 hσB))
            (fun σ' hσ' => ?_) σ rfl
          rw [mem_singleton_iff] at hσ'
          subst hσ'
          filter_upwards [isOpen_Ioo.mem_nhds hσB] with τ hτ
          simp only [γ, hBdef, hτ, ↓reduceIte]
        · have hσJ : σ ∈ Ioo l h := hσ.resolve_right hσB
          refine thm1569IsFlowLine_congr (hβfl.mono (singleton_subset_iff.2 hσJ))
            (fun σ' hσ' => ?_) σ rfl
          rw [mem_singleton_iff] at hσ'
          subst hσ'
          filter_upwards [isOpen_Ioo.mem_nhds hσJ] with τ hτ using hγJ τ hτ
      · change γ t₂ = Ψ (G y') t₂
        simp only [γ, ht₂B, ↓reduceIte]
  -- connectedness of `[s, s']`
  have hall : P s' := by
    refine isPreconnected_uIcc.induction₂' (fun a b => P a → P b) ?_
      (fun _ _ _ _ _ _ h1 h2 hp => h2 (h1 hp)) left_mem_uIcc right_mem_uIcc hbase
    intro t ht
    obtain ⟨δ, hδ, hst⟩ := hstep t ht
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with t' ht' hb
    have hb' : |t' - t| < δ := by rw [Metric.mem_ball, Real.dist_eq] at hb; exact hb
    have h0 : |t - t| < δ := by rw [sub_self, abs_zero]; exact hδ
    exact ⟨hst t ht t' ht' h0 hb', hst t' ht' t ht hb' h0⟩
  obtain ⟨N, hN, _, _, _, hW⟩ := hall
  filter_upwards [hN] with y' hy'
  obtain ⟨l, h, β, hsub, hneg, hβs, hβfl, -⟩ := hW y' hy'
  exact ⟨Ioo l h, β, isOpen_Ioo, hsub, hneg, hβs, hβfl⟩

end Flow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`Thm1569SurvivorsOpenStatement` (Theorem 15.69, openness of survivors), proved.** The
pair's times are `(-∞, 0]` (`hZ.2.1`) and its regular charts are compatible (`thm1560_compat`),
so `thm1569_isOpen_survivors` applies. -/
theorem thm1569SurvivorsOpen {n Δ : ℕ} :
    Thm1569SurvivorsOpenStatement.{u} E n Δ := by
  intro _ _ _ _ _ _ Y Z _ φ R C hZ _ x₀ hx₀ W _ _ _ _ s s' hs _ _
  exact thm1569_isOpen_survivors hZ.2.1 hx₀ (thm1560_compat hZ) hs

end RicciFlow.Bamler.Structure
