/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OrbifoldChartQuotientDistSplit
import DifferentialGeometry.Topology.Connected.FiniteEDistance

/-! # Child (Q-2b) of (Fo-2): lifting through the orbifold chart, over one named child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.46 (l.1144–1146), chart form
`IsIsolatedOrbifold4`.

`OrbifoldChartLiftStatement` (`OrbifoldChartQuotientDistSplit.lean`, frozen) says: given
openness of `π` at the points `x ≠ 0` near `0`, for `a, b` near `0` some `γ ∈ Γ` has
`d_h(a, γ b) ≤ d(π a, π b)`. It is closed here over one child:

* (L-3) `OrbifoldChartLiftApproxStatement`: for `a, b ≠ 0` near `0` and every `ε > 0` some `γ`
  has `d_h(a, γ b) ≤ d(π a, π b) + ε` (the curve-lifting content; open).

and two proved steps:

* (L-0) `orbifoldChartLiftNonzero_of_approx`: `Γ` is finite, so one `γ` works with `ε = 0`;
* (L-1) `orbifoldChartLift_of_nonzero`: the endpoint case `a = 0` or `b = 0` by continuity of
  `π` on `B(0, r)` and of `d_h` (`continuous_riemannianEDistOf_toReal_euclidean4`), since pairs
  of nonzero points are dense in `ℝ⁴ × ℝ⁴`.

*Model.* `ℝ⁴/Γ`, `h` Euclidean: (L-3) holds with `ε = 0` and `r₃ = r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric DifferentialGeometry
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-! ## Children -/

/-- **Child (L-3): approximate lifting of short curves through the chart, nonzero endpoints.**
For an orbifold chart `(Γ, h, r, π)` at a singular point `p` of an isolated 4-orbifold singular
space, open at the points `x ≠ 0` near `0`, there is `r₃ > 0` such that for nonzero
`a, b ∈ B(0, r₃)` and every `ε > 0` some `γ ∈ Γ` has `d_h(a, γ b) ≤ d(π a, π b) + ε`.
*Why true:* clause 3 (`SingularSpaceStructure.edist_eq`) gives `d|_{ℛ_X} = d_{g_X}`; `π a`,
`π b ≠ p` are regular (isolatedness, fibres are orbits), so there is a curve `c = ι ∘ σ` in
`ℛ_X` from `π a` to `π b` of `g_X`-length `< d(π a, π b) + ε`, with
`d(c(s), c(t)) ≤ L(σ|[s, t])`. It avoids `p`, and stays in `B(π a, 2 d(π a, π b) + ε)`, inside
`π(B(0, r'))` for `r₃` small (openness of `π(B(0, r))`, continuity at `0`). Then:
(L-2) a uniform lifting radius: on the compact annulus `K = {ρ ≤ |x| ≤ r'}` (`ρ` below the
distance of the lifts from `0`, which is positive since `c` is compact and misses `p`) there is
`δ > 0` with `π(B_h(z, δ)) ⊇ B(π z, δ)` and `π` an isometry on `B_h(z, δ)` for `z ∈ K`
(local-isometry clause, openness (Q-2a), Lebesgue number); (L-3') a chain lift: on a partition
`c(tᵢ)` of mesh `< δ` lift step by step from `x₀ = a`, `d_h(xᵢ, xᵢ₊₁) = d(c(tᵢ), c(tᵢ₊₁))`;
`π x_N = π b`, so `x_N = γ b` (fibres are orbits), and
`d_h(a, γ b) ≤ Σ d(c(tᵢ), c(tᵢ₊₁)) ≤ L(σ) < d(π a, π b) + ε`.
*Model:* `ℝ⁴/Γ`: the minimising `γ`, `ε = 0`.
*Size:* 200–320 lines; split first into (L-2) (uniform radius on `K`, 80–120) and (L-3') (chain
lift along a curve in `ℛ_X`, 120–200; J478's `edist_le_of_locally_additive` and J462's
`exists_nhds_lipschitz_partialInverse` may help). -/
def OrbifoldChartLiftApproxStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X),
    IsIsolatedOrbifold4 X (range reg.ι) → ∀ p : X, p ∉ range reg.ι →
    ∀ (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (r : ℝ)
      (π : 𝔼⁴ → X), IsFreeFiniteO4 Γ → IsOrbifoldChart4 p Γ h r π →
      (∃ r₄ : ℝ, 0 < r₄ ∧ ∀ x ∈ ball (0 : 𝔼⁴) r₄, x ≠ 0 → ∀ U ∈ 𝓝 x, π '' U ∈ 𝓝 (π x)) →
      ∃ r₃ : ℝ, 0 < r₃ ∧ ∀ a ∈ ball (0 : 𝔼⁴) r₃, ∀ b ∈ ball (0 : 𝔼⁴) r₃, a ≠ 0 → b ≠ 0 →
        ∀ ε : ℝ, 0 < ε → ∃ γ ∈ Γ, (riemannianEDistOf h a (γ b)).toReal ≤ dist (π a) (π b) + ε

/-- **(L-0) target: exact lifting, nonzero endpoints.** The conclusion of (Q-2b) for `a, b ≠ 0`.
Proved from (L-3) by `orbifoldChartLiftNonzero_of_approx`. -/
def OrbifoldChartLiftNonzeroStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X),
    IsIsolatedOrbifold4 X (range reg.ι) → ∀ p : X, p ∉ range reg.ι →
    ∀ (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (r : ℝ)
      (π : 𝔼⁴ → X), IsFreeFiniteO4 Γ → IsOrbifoldChart4 p Γ h r π →
      (∃ r₄ : ℝ, 0 < r₄ ∧ ∀ x ∈ ball (0 : 𝔼⁴) r₄, x ≠ 0 → ∀ U ∈ 𝓝 x, π '' U ∈ 𝓝 (π x)) →
      ∃ r₃ : ℝ, 0 < r₃ ∧ ∀ a ∈ ball (0 : 𝔼⁴) r₃, ∀ b ∈ ball (0 : 𝔼⁴) r₃, a ≠ 0 → b ≠ 0 →
        ∃ γ ∈ Γ, (riemannianEDistOf h a (γ b)).toReal ≤ dist (π a) (π b)

/-! ## (L-0): finitely many `γ`, so `ε = 0` -/

/-- **(L-0) proved.** If every `γ` had `d_h(a, γ b) > d(π a, π b)`, the finitely many gaps have
a positive minimum, and (L-3) with `ε` below it is contradicted. -/
theorem orbifoldChartLiftNonzero_of_approx (happ : OrbifoldChartLiftApproxStatement) :
    OrbifoldChartLiftNonzeroStatement := by
  intro X _ reg hiso p hp Γ h r π hΓ hch hopen
  obtain ⟨r₃, hr₃, happ⟩ := happ X reg hiso p hp Γ h r π hΓ hch hopen
  have : Finite Γ := hΓ.1
  refine ⟨r₃, hr₃, fun a ha b hb ha0 hb0 => ?_⟩
  by_contra hne
  push Not at hne
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ γ : Γ,
      dist (π a) (π b) + ε < (riemannianEDistOf h a ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) b)).toReal := by
    refine Filter.eventually_all.2 fun γ => ?_
    have ht : Tendsto (fun ε : ℝ => dist (π a) (π b) + ε) (𝓝 0) (𝓝 (dist (π a) (π b))) := by
      simpa using (tendsto_const_nhds (x := dist (π a) (π b))).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact ht.eventually (gt_mem_nhds (hne γ γ.2))
  obtain ⟨ε, hε, hε0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨γ, hγ, hle⟩ := happ a ha b hb ha0 hb0 ε hε0
  exact (hε ⟨γ, hγ⟩).not_ge hle

/-! ## (L-1): the endpoint `0` by continuity -/

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
open Bundle in
/-- The Riemannian distance of a smooth metric on `ℝ⁴` is finite and jointly continuous
(Mathlib's `PseudoEMetricSpace.ofRiemannianMetric` induces the manifold topology). -/
theorem continuous_riemannianEDistOf_toReal_euclidean4 (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) :
    Continuous fun q : 𝔼⁴ × 𝔼⁴ => (riemannianEDistOf h q.1 q.2).toReal := by
  suffices hc : Continuous (fun q : 𝔼⁴ × 𝔼⁴ => riemannianEDistOf h q.1 q.2) ∧
      ∀ x y : 𝔼⁴, riemannianEDistOf h x y ≠ ⊤ by
    exact continuous_iff_continuousAt.2 fun q =>
      ContinuousAt.comp (f := fun q : 𝔼⁴ × 𝔼⁴ => riemannianEDistOf h q.1 q.2)
        (ENNReal.continuousAt_toReal (hc.2 q.1 q.2)) hc.1.continuousAt
  have hpc : PreconnectedSpace 𝔼⁴ := inferInstance
  let : RiemannianBundle (TangentSpace (𝓡 4) : 𝔼⁴ → Type _) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle 𝔼⁴ (TangentSpace (𝓡 4) : 𝔼⁴ → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  let E : PseudoEMetricSpace 𝔼⁴ := PseudoEMetricSpace.ofRiemannianMetric (𝓡 4) 𝔼⁴
  exact ⟨@continuous_edist 𝔼⁴ E,
    fun x y => @DifferentialGeometry.Analysis.edist_ne_top_of_preconnected 𝔼⁴ E hpc x y⟩

/-- **(L-1) proved: (Q-2b) from the nonzero case.** If every `γ` had
`d(π a, π b) < d_h(a, γ b)`, these finitely many strict inequalities persist near `(a, b)`
(continuity of `π` on `B(0, r)` and of `d_h`), and pairs of nonzero points are dense; the
nonzero case at such a pair is contradicted. -/
theorem orbifoldChartLift_of_nonzero (hnz : OrbifoldChartLiftNonzeroStatement) :
    OrbifoldChartLiftStatement := by
  intro X _ reg hiso p hp Γ h r π hΓ hch hopen
  obtain ⟨r₃, hr₃, hlift⟩ := hnz X reg hiso p hp Γ h r π hΓ hch hopen
  have hcont : ContinuousOn π (ball 0 r) := hch.2.2.1
  have : Finite Γ := hΓ.1
  have hD := continuous_riemannianEDistOf_toReal_euclidean4 h
  refine ⟨min r₃ r, lt_min hr₃ hch.1, fun a ha b hb => ?_⟩
  by_contra hne
  push Not at hne
  have hπ : ∀ x ∈ ball (0 : 𝔼⁴) (min r₃ r), ContinuousAt π x := fun x hx =>
    hcont.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (min_le_right _ _) hx))
  have h1 : ∀ᶠ q : 𝔼⁴ × 𝔼⁴ in 𝓝 (a, b), q.1 ∈ ball (0 : 𝔼⁴) (min r₃ r) :=
    continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds ha)
  have h2 : ∀ᶠ q : 𝔼⁴ × 𝔼⁴ in 𝓝 (a, b), q.2 ∈ ball (0 : 𝔼⁴) (min r₃ r) :=
    continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds hb)
  have h3 : ∀ᶠ q : 𝔼⁴ × 𝔼⁴ in 𝓝 (a, b), ∀ γ : Γ,
      dist (π q.1) (π q.2) < (riemannianEDistOf h q.1 ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) q.2)).toReal := by
    refine Filter.eventually_all.2 fun γ => ?_
    have hf : ContinuousAt (fun q : 𝔼⁴ × 𝔼⁴ => dist (π q.1) (π q.2)) (a, b) :=
      ((hπ a ha).comp continuousAt_fst).dist ((hπ b hb).comp continuousAt_snd)
    have hg : ContinuousAt
        (fun q : 𝔼⁴ × 𝔼⁴ => (riemannianEDistOf h q.1 ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴) q.2)).toReal)
        (a, b) :=
      (hD.comp (continuous_fst.prodMk
        ((γ : 𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴).continuous.comp continuous_snd))).continuousAt
    exact hf.eventually_lt hg (hne γ γ.2)
  have hdense : Dense (({0}ᶜ : Set 𝔼⁴) ×ˢ ({0}ᶜ : Set 𝔼⁴)) :=
    (dense_compl_singleton (0 : 𝔼⁴)).prod (dense_compl_singleton (0 : 𝔼⁴))
  obtain ⟨q, ⟨hq1, hq2⟩, hqa, hqb, hq⟩ := hdense.inter_nhds_nonempty (h1.and (h2.and h3))
  obtain ⟨γ, hγ, hle⟩ := hlift q.1 (ball_subset_ball (min_le_left _ _) hqa) q.2
    (ball_subset_ball (min_le_left _ _) hqb) hq1 hq2
  exact (hq ⟨γ, hγ⟩).not_ge hle

/-! ## Glue -/

/-- **(Q-2b) `OrbifoldChartLiftStatement` over (L-3)** `OrbifoldChartLiftApproxStatement`. -/
theorem orbifoldChartLift_of_approx (happ : OrbifoldChartLiftApproxStatement) :
    OrbifoldChartLiftStatement :=
  orbifoldChartLift_of_nonzero (orbifoldChartLiftNonzero_of_approx happ)

end RicciFlow.Bamler.Structure
