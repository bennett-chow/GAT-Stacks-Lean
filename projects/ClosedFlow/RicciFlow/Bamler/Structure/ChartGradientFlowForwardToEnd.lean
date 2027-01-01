/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569NoEarlyDeathFlowLineProof
import RicciFlow.Bamler.Structure.ChartGradientFlowLengthBoundProof
import RicciFlow.Bamler.Structure.ChartGradientFlowProof
import RicciFlow.Bamler.Structure.Thm1569NoEarlyDeathScalingProof
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! # (nB-ode): forward chart gradient flow up to the open end of the chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, the ODE step of the
paragraph "Next, suppose that `Δ ≥ 3`" (l.5722–5725). Generic: no Bamler data enters.

`ChartGradientFlowForwardToEndStatement` (`Thm1569NoEarlyDeathFlowLineProof.lean`) is proved
here as `chartGradientFlowForwardToEnd_of_children` over:

* (ode-conf) `ForwardSpeedConfinementStatement`, PROVED (`forwardSpeedConfinement`): a curve
  with continuous velocity from `p` whose `h`-speed is `≤ V` while it is in `B_h(p, ρ)` stays in
  that ball up to time `τ` when `V (τ - σ) < ρ` (strict, no loss of the factor `2` of the backward
  `RiemannianSpeedConfinementStatement`). First exit: the first time outside the open ball is the
  infimum of a closed set; up to it the length bound `curveEDistLeSpeed` gives
  `d(p, γ m) ≤ V (m - σ) < ρ`.
* (ode-chain) `TimeDepForwardToEndStatement`, OPEN (generic ODE): a time-dependent field that is
  `C¹` on `(a, b) × M`, `a < σ < b`, with every forward solution through `(σ, p)` confined to a
  compact `K` on `[σ, τ')`, has a solution through `(σ, p)` on `(σ - ε, b)`, up to the OPEN end.

The glue: `X s = -∇_{g_s} F(s, ·)` is `C¹` on `(σ - ε₀, σ + T) × M` (`negGradient_contMDiffAt`
at `σ + T'`, `T' < T`), `K = closure B_{g_σ}(p, ρ)`, and (ode-conf) on `[σ, s]`, `s < σ + T`, gives
the confinement (since `V (s - σ) < V T < ρ`) and the ball clause of the conclusion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (ode-conf): strict forward speed confinement in a Riemannian ball** (generic). Let
`γ` be differentiable on `[σ, τ]` with velocity `X u (γ u)` continuous in the tangent bundle,
`γ σ = p`, and `|γ'(u)|_h ≤ V` whenever `γ u ∈ B_h(p, ρ)`. If `0 ≤ V` and `V (τ - σ) < ρ`, then
`γ τ ∈ B_h(p, ρ)`.

*Why true.* The ball is open (`continuous_riemannianEDist`). If `γ` leaves it on `[σ, τ]`, the
first exit time `m` is the infimum of the closed set `[σ, τ] ∩ γ⁻¹(Bᶜ)`, so `m ∈` that set and
`γ v ∈ B` for `v ∈ [σ, m)`; the length bound on `[σ, m]` gives `d(p, γ m) ≤ V (m - σ) < ρ`. -/
def ForwardSpeedConfinementStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (h : SmoothRiemannianMetric (𝓡 d) M)
    (X : ℝ → (x : M) → TangentSpace (𝓡 d) x) (p : M) (ρ V σ τ : ℝ), 0 ≤ V → σ ≤ τ →
    V * (τ - σ) < ρ → ∀ γ : ℝ → M, γ σ = p →
    ContinuousOn (fun u => (⟨γ u, X u (γ u)⟩ : TangentBundle (𝓡 d) M)) (Icc σ τ) →
    (∀ u ∈ Icc σ τ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u)))) →
    (∀ u ∈ Icc σ τ, γ u ∈ riemannianBallOf h p ρ →
      h.inner (γ u) (X u (γ u)) (X u (γ u)) ≤ V ^ 2) →
    γ τ ∈ riemannianBallOf h p ρ

/-- **Child (ode-chain): forward continuation to an open end under confinement** (generic
time-dependent ODE on a Hausdorff manifold). Let `(s, x) ↦ X s x` be `C¹` near every point of
`(a, b) × M`, `a < σ < b`, `K` compact with `p ∈ K`, and suppose every solution of `γ' = X s (γ)`
through `(σ, p)` on `(σ - ε, τ')`, `σ < τ' ≤ b`, stays in `K` on `[σ, τ')`. Then a solution through
`(σ, p)` exists on `(σ - ε, b)` for some `ε > 0`.

*Why true.* For `b' ∈ (σ, b)`, `timeDepUniformLocalFlow_of_nhds timeDepLocalFlowNhds` on
`[σ, b'] × K` (inside `(a, b) × M`) gives a uniform existence time `r(b') > 0`. Gluing local
solutions at junctions in `[σ, b']` (forward twin of `timeDepBackwardChain`, with
`hasMFDerivAt_glue_at_junction`; confinement keeps each junction point in `K`) gives a solution
`γ_{b'}` on `(σ - ε_{b'}, b')`. Solutions through `(σ, p)` agree on common intervals (uniqueness
for a `C¹` field: the connectedness argument of `timeDependent_integralCurve_eqOn`, run with the
local `isMIntegralCurveAt_eventuallyEq_of_contMDiffAt` on the slab), so
`β s := γ_{(s + b)/2} s` (and `γ_{b₀} s` for `s < b₀`) is one solution on `(σ - ε_{b₀}, b)`.
Uniqueness-free alternative: build the `γ_{b'}` by recursion, each extending the previous one past
its last junction. Est. 150–220 lines. -/
def TimeDepForwardToEndStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (X : ℝ → (x : M) → TangentSpace (𝓡 d) x)
    (a σ b : ℝ), a < σ → σ < b →
    (∀ s ∈ Ioo a b, ∀ x : M, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 1
      (fun z : ℝ × M => (⟨z.2, X z.1 z.2⟩ : TangentBundle (𝓡 d) M)) (s, x)) →
    ∀ (p : M) (K : Set M), IsCompact K → p ∈ K →
    (∀ τ' ∈ Ioc σ b, ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ → M, γ σ = p →
      (∀ s ∈ Ioo (σ - ε) τ', HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s)))) → ∀ s ∈ Ico σ τ', γ s ∈ K) →
    ∃ ε > 0, ∃ γ : ℝ → M, γ σ = p ∧ ∀ s ∈ Ioo (σ - ε) b, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s)))

/-- **(ode-conf) proved**: first exit from the open ball, over the length bound
`curveEDistLeSpeed`. -/
theorem forwardSpeedConfinement : ForwardSpeedConfinementStatement.{u} := by
  intro d M _ _ _ _ h X p ρ V σ τ hV hστ hVρ γ hγσ hcont hder hspeed
  have hρ : 0 < ρ := lt_of_le_of_lt (mul_nonneg hV (by linarith)) hVρ
  have hopen : IsOpen (riemannianBallOf h p ρ) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist h p)
      continuous_const
  have hγc : ContinuousOn γ (Icc σ τ) := fun u hu =>
    (hder u hu).continuousAt.continuousWithinAt
  have hbd : ∀ u ∈ Icc σ τ, (∀ v ∈ Ico σ u, γ v ∈ riemannianBallOf h p ρ) →
      γ u ∈ riemannianBallOf h p ρ := by
    intro u hu hin
    have hA := curveEDistLeSpeed d M h X γ σ u V hu.1 hV
      (hcont.mono (Icc_subset_Icc le_rfl hu.2))
      (fun v hv => hder v ⟨hv.1, hv.2.trans hu.2⟩)
      (fun v hv => hspeed v ⟨hv.1.le, hv.2.le.trans hu.2⟩ (hin v ⟨hv.1.le, hv.2⟩))
    rw [hγσ] at hA
    change riemannianEDistOf h p (γ u) < ENNReal.ofReal ρ
    refine lt_of_le_of_lt hA ((ENNReal.ofReal_lt_ofReal_iff hρ).2 ?_)
    calc V * (u - σ) ≤ V * (τ - σ) := mul_le_mul_of_nonneg_left (by linarith [hu.2]) hV
      _ < ρ := hVρ
  by_contra hout
  set Z : Set ℝ := Icc σ τ ∩ γ ⁻¹' (riemannianBallOf h p ρ)ᶜ with hZ
  have hZc : IsClosed Z := hγc.preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl
  have hZne : Z.Nonempty := ⟨τ, ⟨hστ, le_rfl⟩, hout⟩
  have hZb : BddBelow Z := ⟨σ, fun u hu => hu.1.1⟩
  have hm := hZc.csInf_mem hZne hZb
  refine hm.2 (hbd _ hm.1 fun v hv => ?_)
  by_contra hv'
  have := csInf_le hZb ⟨⟨hv.1, hv.2.le.trans hm.1.2⟩, hv'⟩
  linarith [hv.2]

/-- **(nB-ode) over (ode-chain) and (ode-conf).** -/
theorem chartGradientFlowForwardToEnd_of_children (hA : TimeDepForwardToEndStatement.{u})
    (hB : ForwardSpeedConfinementStatement.{u}) :
    ChartGradientFlowForwardToEndStatement.{u} := by
  intro ρ V T hρ hV hT hVT d M _ _ _ _ g σ ε₀ hε₀ hg F hF p hK hspeed
  have hsm : ∀ s ∈ Ioo (σ - ε₀) (σ + T), ∀ x : M, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d))
      ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 1
      (fun z : ℝ × M => (⟨z.2, -gradientFun (g z.1) (F z.1) z.2⟩ : TangentBundle (𝓡 d) M))
      (s, x) := by
    intro s hs x
    have h1 := le_max_left (T / 2) ((s - σ + T) / 2)
    have h2 := le_max_right (T / 2) ((s - σ + T) / 2)
    have hT' : max (T / 2) ((s - σ + T) / 2) ∈ Ioo (0 : ℝ) T :=
      ⟨by linarith, max_lt (by linarith) (by linarith [hs.2])⟩
    exact negGradient_contMDiffAt (hg _ hT')
      (hF.mono (prod_mono (Ioo_subset_Ioo_right (by linarith [hT'.2])) subset_rfl))
      ⟨hs.1, by linarith [hs.2]⟩ x
  have hpB : p ∈ riemannianBallOf (g σ) p ρ := by
    change riemannianEDistOf (g σ) p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hρ
  have hconf : ∀ γ : ℝ → M, γ σ = p → ∀ s₁ ∈ Ico σ (σ + T),
      (∀ u ∈ Icc σ s₁, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g u) (F u) (γ u)))) →
      γ s₁ ∈ riemannianBallOf (g σ) p ρ := by
    intro γ hγσ s₁ hs₁ hγ
    have hsub : Icc σ s₁ ⊆ Ioo (σ - ε₀) (σ + T) := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2, hs₁.2]⟩
    refine hB d M (g σ) (fun s x => -gradientFun (g s) (F s) x) p ρ V σ s₁ hV.le hs₁.1 ?_ γ
      hγσ ?_ hγ ?_
    · calc V * (s₁ - σ) < V * T := mul_lt_mul_of_pos_left (by linarith [hs₁.2]) hV
        _ < ρ := hVT
    · intro u hu
      exact (ContinuousAt.comp (f := fun v : ℝ => (v, γ v))
        (hsm u (hsub hu) (γ u)).continuousAt
        (continuousAt_id.prodMk (hγ u hu).continuousAt)).continuousWithinAt
    · intro u hu hball
      simp only [map_neg, neg_apply, neg_neg]
      exact hspeed u ⟨hu.1, by linarith [hu.2, hs₁.2]⟩ (γ u) hball
  obtain ⟨ε, hε, β, hβσ, hβ⟩ := hA d M (fun s x => -gradientFun (g s) (F s) x) (σ - ε₀) σ
    (σ + T) (by linarith) (by linarith) hsm p (closure (riemannianBallOf (g σ) p ρ)) hK
    (subset_closure hpB) (fun τ' hτ' ε' _ γ hγσ hγ s hs => subset_closure
      (hconf γ hγσ s ⟨hs.1, by linarith [hs.2, hτ'.2]⟩
        (fun u hu => hγ u ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩)))
  exact ⟨ε, hε, β, hβσ, hβ, fun s hs => hconf β hβσ s hs
    (fun u hu => hβ u ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩)⟩

/-- **(nd-B) over (ode-chain) alone**: (ode-conf), (nB-k), (nB-g) are proved. -/
theorem thm1569NoEarlyDeathFlowLine'_of_forwardToEnd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ : ℕ}
    (hA : TimeDepForwardToEndStatement.{u}) :
    Thm1569NoEarlyDeathFlowLineStatement'.{u} E n Δ :=
  thm1569NoEarlyDeathFlowLine'_of_ode
    (chartGradientFlowForwardToEnd_of_children hA forwardSpeedConfinement)

/-- **(fw-nd) over (ode-chain) alone**: (nd-A) `thm1569NoEarlyDeathDecay` and (nd-C)
`thm1569NoEarlyDeathKernel'` are proved. -/
theorem thm1569SlabRadiusNoEarlyDeath'_of_forwardToEnd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ : ℕ}
    (hA : TimeDepForwardToEndStatement.{u}) :
    Thm1569SlabRadiusNoEarlyDeathStatement'.{u} E n Δ :=
  thm1569SlabRadiusNoEarlyDeath'_of_ode thm1569NoEarlyDeathDecay
    (chartGradientFlowForwardToEnd_of_children hA forwardSpeedConfinement)
    thm1569NoEarlyDeathKernel'

end RicciFlow.Bamler.Structure
