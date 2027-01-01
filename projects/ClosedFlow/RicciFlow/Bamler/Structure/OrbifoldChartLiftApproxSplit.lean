/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OrbifoldChartLiftSplit

/-! # Child (L-3) of (Q-2b): approximate lifting through the orbifold chart, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.46 (l.1144–1146), chart form
`IsIsolatedOrbifold4`.

`OrbifoldChartLiftApproxStatement` (`OrbifoldChartLiftSplit.lean`, frozen) says: for nonzero
`a, b ∈ B(0, r₃)` and `ε > 0` some `γ ∈ Γ` has `d_h(a, γ b) ≤ d(π a, π b) + ε`. It is closed
here (`orbifoldChartLiftApprox_of_children`) over two children:

* (L-2) `OrbifoldChartUniformLiftStatement`: a uniform lifting radius `δ` on every annulus
  `{ρ ≤ |z| ≤ r₅}`: points `y` with `d(π z, y) < δ` are `π w` with `d_h(z, w) ≤ d(π z, y)`;
* (L-3') `OrbifoldChartShortChainStatement`: a chain `π a = y₀, …, y_N = π b` of mesh `< δ`
  (any `δ > 0`), total length `≤ d(π a, π b) + ε`, whose points have no lift in `B(0, ρ)`
  (`ρ > 0` chosen before `δ`).

The glue lifts the chain step by step from `a` with (L-2). The lifts stay in the annulus: below
by (L-3'), above since their `d_h`-distance from `0` is `< m`, with `{d_h(0, ·) < m} ⊆ B(0, r₅)`
(`exists_riemannianEDistOf_lt_subset_euclidean4`), once `r₃` and `ε` are small (`ε` large is
trivial with `γ = 1`). The last lift lies over `π b`, so it is `γ b` (fibres are orbits).

*Model.* `ℝ⁴/Γ`, `h` Euclidean: (L-2) with `δ = ρ sin(θ_Γ/2)`-type radius, (L-3') along a
segment pushed off `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric DifferentialGeometry
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-! ## Children -/

/-- **Child (L-2): a uniform lifting radius on annuli.** For an orbifold chart `(Γ, h, r, π)`
at `p`, open at the points `x ≠ 0` near `0`, there is `r₅ > 0` such that for every `ρ > 0` some
`δ > 0` works on the annulus `{ρ ≤ |z| ≤ r₅}`: every `y ∈ X` with `d(π z, y) < δ` is `π w`
for some `w ∈ B(0, r)` with `d_h(z, w) ≤ d(π z, y)`.
*Why true:* take `r₅ < min r r₄`. For `z` in the (compact) annulus, the local-isometry clause
gives `U_z ∋ z`, `U_z ⊆ B(0, r)`, with `d(π b, π c) = d_h(b, c)` on `U_z`, and openness gives
`δ_z > 0` with `B(π z, δ_z) ⊆ π(U_z)`. For `z'` in the open set
`V_z = U_z° ∩ π⁻¹ B(π z, δ_z / 2)` and `d(π z', y) < δ_z / 2`, `y ∈ B(π z, δ_z)`, so `y = π w`
with `w ∈ U_z`, and `d_h(z', w) = d(π z', y)`. Finitely many `V_z` cover the annulus; take
`δ = min δ_z / 2`.
*Model:* `ℝ⁴/Γ`: `δ = ρ · min_{γ ≠ 1} |γ u - u| / 2` over unit `u`, `w` the nearest lift.
*Size:* 60–100 lines (pointwise radius from (Q-2a)-style openness; `IsCompact.elim_finite_subcover`
or a Lebesgue number; J462's `exists_nhds_lipschitz_partialInverse` may give the pointwise step). -/
def OrbifoldChartUniformLiftStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (p : X) (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴))
    (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (r : ℝ) (π : 𝔼⁴ → X), IsOrbifoldChart4 p Γ h r π →
    (∃ r₄ : ℝ, 0 < r₄ ∧ ∀ x ∈ ball (0 : 𝔼⁴) r₄, x ≠ 0 → ∀ U ∈ 𝓝 x, π '' U ∈ 𝓝 (π x)) →
    ∃ r₅ : ℝ, 0 < r₅ ∧ ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧
      ∀ z : 𝔼⁴, ρ ≤ ‖z‖ → ‖z‖ ≤ r₅ → ∀ y : X, dist (π z) y < δ →
        ∃ w ∈ ball (0 : 𝔼⁴) r, π w = y ∧ (riemannianEDistOf h z w).toReal ≤ dist (π z) y

/-- **Child (L-3'): short chains from `π a` to `π b` away from `p`.** For an orbifold chart
`(Γ, h, r, π)` at a singular point `p` of an isolated 4-orbifold singular space there is
`r₃ > 0` such that for nonzero `a, b ∈ B(0, r₃)` and `ε > 0` there is `ρ > 0` such that for
every `δ > 0` some chain `y₀ = π a, …, y_N = π b` has steps `< δ`, total length
`≤ d(π a, π b) + ε`, and no `yᵢ` has a preimage in `B(0, r)` of norm `< ρ`.
*Why true:* for `r₃` small, `π a, π b ∈ B(p, r_p)` (continuity of `π` at `0`) and `≠ p` (fibres
are orbits, `a, b ≠ 0`), so they are regular (isolatedness). Clause 3
(`SingularSpaceStructure.edist_eq`) and `edistOf_iInf` give a `C¹` path `σ` in `ℛ_X` with
`g_X`-length `< d(π a, π b) + ε`; `c = ι ∘ σ` is continuous with
`d(c s, c t) ≤ L(σ|[s, t])`. `c` is compact and misses `p` (`p ∉ ℛ_X`), so
`η = min_t d(c t, p) > 0`; continuity of `π` at `0` gives `ρ` with `d(π x, p) < η` for
`|x| < ρ`. For `δ`, uniform continuity of `c` on `[0, 1]` gives `N`, and `yᵢ = c(i / N)`;
`Σ d(yᵢ, yᵢ₊₁) ≤ Σ L(σ|[tᵢ, tᵢ₊₁]) = L(σ)`.
*Model:* `ℝ⁴/Γ`: `σ` the image of a segment from `a` to the nearest `γ b`, pushed off `0`.
*Size:* 120–180 lines; split first into the generic curve fact (a `C¹` path of length `L` has
`Σ d_g(σ tᵢ, σ tᵢ₊₁) ≤ L`) and the compactness / uniform-continuity glue. -/
def OrbifoldChartShortChainStatement : Prop :=
  ∀ (X : Type) [MetricSpace X] (reg : SingularSpaceData 4 X),
    IsIsolatedOrbifold4 X (range reg.ι) → ∀ p : X, p ∉ range reg.ι →
    ∀ (Γ : Subgroup (𝔼⁴ ≃ₗᵢ[ℝ] 𝔼⁴)) (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴) (r : ℝ)
      (π : 𝔼⁴ → X), IsOrbifoldChart4 p Γ h r π →
      ∃ r₃ : ℝ, 0 < r₃ ∧ ∀ a ∈ ball (0 : 𝔼⁴) r₃, ∀ b ∈ ball (0 : 𝔼⁴) r₃, a ≠ 0 → b ≠ 0 →
        ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ →
          ∃ (N : ℕ) (y : ℕ → X), y 0 = π a ∧ y N = π b ∧
            (∀ i < N, dist (y i) (y (i + 1)) < δ) ∧
            ∑ i ∈ Finset.range N, dist (y i) (y (i + 1)) ≤ dist (π a) (π b) + ε ∧
            ∀ i ≤ N, ∀ x ∈ ball (0 : 𝔼⁴) r, π x = y i → ρ ≤ ‖x‖

/-! ## Riemannian distance of a smooth metric on `ℝ⁴` -/

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
open Bundle in
/-- The Riemannian distance of a smooth metric on `ℝ⁴` is finite. -/
theorem riemannianEDistOf_ne_top_euclidean4 (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴)
    (x y : 𝔼⁴) : riemannianEDistOf h x y ≠ ⊤ := by
  have hpc : PreconnectedSpace 𝔼⁴ := inferInstance
  let : RiemannianBundle (TangentSpace (𝓡 4) : 𝔼⁴ → Type _) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle 𝔼⁴ (TangentSpace (𝓡 4) : 𝔼⁴ → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  let E : PseudoEMetricSpace 𝔼⁴ := PseudoEMetricSpace.ofRiemannianMetric (𝓡 4) 𝔼⁴
  exact @DifferentialGeometry.Analysis.edist_ne_top_of_preconnected 𝔼⁴ E hpc x y

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
open Bundle in
/-- Small `d_h`-balls about `0` lie in any given neighbourhood of `0`. -/
theorem exists_riemannianEDistOf_lt_subset_euclidean4 (h : SmoothRiemannianMetric (𝓡 4) 𝔼⁴)
    {s : Set 𝔼⁴} (hs : s ∈ 𝓝 (0 : 𝔼⁴)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : 𝔼⁴, (riemannianEDistOf h 0 x).toReal < c → x ∈ s := by
  have hfin := riemannianEDistOf_ne_top_euclidean4 h
  let : RiemannianBundle (TangentSpace (𝓡 4) : 𝔼⁴ → Type _) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle 𝔼⁴ (TangentSpace (𝓡 4) : 𝔼⁴ → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  obtain ⟨c, hc, hcs⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 4) hs
  refine ⟨c, hc, fun x hx => hcs ?_⟩
  change riemannianEDistOf h 0 x < (c : ℝ≥0∞)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (hfin 0 x)).2 hx

/-! ## Glue -/

/-- **(L-3) `OrbifoldChartLiftApproxStatement` over (L-2) and (L-3').** Lift the chain of
(L-3') step by step from `a` with the uniform radius of (L-2); the lifts stay in the annulus
(below by (L-3'), above by their `d_h`-distance from `0`), and the last one is `γ b`. -/
theorem orbifoldChartLiftApprox_of_children (hL2 : OrbifoldChartUniformLiftStatement)
    (hL3 : OrbifoldChartShortChainStatement) : OrbifoldChartLiftApproxStatement := by
  intro X _ reg hiso p hp Γ h r π hΓ hch hopen
  obtain ⟨r₅, hr₅, hlift⟩ := hL2 X p Γ h r π hch hopen
  obtain ⟨r₃', hr₃', hchain⟩ := hL3 X reg hiso p hp Γ h r π hch
  obtain ⟨m, hm, hmsub⟩ := exists_riemannianEDistOf_lt_subset_euclidean4 h (ball_mem_nhds 0 hr₅)
  have hfin := riemannianEDistOf_ne_top_euclidean4 h
  have hr : 0 < r := hch.1
  have hπ0 : π 0 = p := hch.2.2.2.2.1
  -- continuity at `0` of `d_h(0, ·)` and of `π`
  have hD0 : ContinuousAt (fun x : 𝔼⁴ => (riemannianEDistOf h 0 x).toReal) 0 :=
    ((continuous_riemannianEDistOf_toReal_euclidean4 h).comp
      (continuous_const.prodMk continuous_id)).continuousAt
  have hπc : ContinuousAt π 0 :=
    hch.2.2.1.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨r₆, hr₆, hD6⟩ := Metric.continuousAt_iff.1 hD0 (m / 6) (by positivity)
  obtain ⟨r₇, hr₇, hπ7⟩ := Metric.continuousAt_iff.1 hπc (m / 6) (by positivity)
  refine ⟨min (min r₃' r) (min r₆ r₇), by positivity, fun a ha b hb ha0 hb0 ε hε => ?_⟩
  simp only [mem_ball, dist_zero_right, lt_min_iff] at ha hb
  have hDa : (riemannianEDistOf h 0 a).toReal < m / 6 := by
    simpa [riemannianEDistOf_self] using hD6 (x := a) (by simpa using ha.2.1)
  have hDb : (riemannianEDistOf h 0 b).toReal < m / 6 := by
    simpa [riemannianEDistOf_self] using hD6 (x := b) (by simpa using hb.2.1)
  have hπa : dist (π a) p < m / 6 := by
    simpa [hπ0] using hπ7 (x := a) (by simpa using ha.2.2)
  have hπb : dist (π b) p < m / 6 := by
    simpa [hπ0] using hπ7 (x := b) (by simpa using hb.2.2)
  have hab : dist (π a) (π b) < m / 3 := by
    have := dist_triangle_right (π a) (π b) p
    linarith
  have har : a ∈ ball (0 : 𝔼⁴) r := by simpa using ha.1.2
  have hbr : b ∈ ball (0 : 𝔼⁴) r := by simpa using hb.1.2
  by_cases hεm : m / 3 ≤ ε
  · -- `ε` large: `γ = 1`
    refine ⟨1, one_mem _, ?_⟩
    have htri := riemannianEDistOf_toReal_triangle h a 0 b (hfin a 0) (hfin 0 b)
    rw [riemannianEDistOf_comm h a 0] at htri
    simp only [LinearIsometryEquiv.coe_one, id_eq]
    linarith [dist_nonneg (x := π a) (y := π b)]
  push Not at hεm
  obtain ⟨ρ, hρ, hch2⟩ := hchain a (by simpa using ha.1.1) b (by simpa using hb.1.1) ha0 hb0 ε hε
  obtain ⟨δ, hδ, hl⟩ := hlift ρ hρ
  obtain ⟨N, y, hy0, hyN, hstep, hsum, hρy⟩ := hch2 δ hδ
  have hS : ∀ n ≤ N, ∑ i ∈ Finset.range n, dist (y i) (y (i + 1)) ≤
      ∑ i ∈ Finset.range N, dist (y i) (y (i + 1)) := fun n hn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ => dist_nonneg
  have key : ∀ n ≤ N, ∃ w ∈ ball (0 : 𝔼⁴) r, π w = y n ∧
      (riemannianEDistOf h a w).toReal ≤ ∑ i ∈ Finset.range n, dist (y i) (y (i + 1)) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨a, har, hy0.symm, by simp [riemannianEDistOf_self]⟩
    | succ n ih =>
      intro hn
      obtain ⟨w, hw, hπw, hdw⟩ := ih (by omega)
      have hρw : ρ ≤ ‖w‖ := hρy n (by omega) w hw hπw
      have hw5 : ‖w‖ < r₅ := by
        have h0w : (riemannianEDistOf h 0 w).toReal < m := by
          have htri := riemannianEDistOf_toReal_triangle h 0 a w (hfin 0 a) (hfin a w)
          have := hS n (by omega)
          linarith
        simpa using hmsub w h0w
      obtain ⟨w', hw', hπw', hd'⟩ :=
        hl w hρw hw5.le (y (n + 1)) (by rw [hπw]; exact hstep n (by omega))
      refine ⟨w', hw', hπw', ?_⟩
      rw [hπw] at hd'
      have htri := riemannianEDistOf_toReal_triangle h a w w' (hfin a w) (hfin w w')
      rw [Finset.sum_range_succ]
      linarith
  obtain ⟨w, hw, hπw, hdw⟩ := key N le_rfl
  rw [hyN] at hπw
  obtain ⟨γ, hγ, rfl⟩ := (hch.2.2.2.2.2.1 b hbr w hw).1 hπw.symm
  exact ⟨γ, hγ, hdw.trans hsum⟩

/-- **(Q-2b) `OrbifoldChartLiftStatement` over (L-2) and (L-3')**, via (L-3) and J489's
`orbifoldChartLift_of_approx`. -/
theorem orbifoldChartLift_of_children (hL2 : OrbifoldChartUniformLiftStatement)
    (hL3 : OrbifoldChartShortChainStatement) : OrbifoldChartLiftStatement :=
  orbifoldChartLift_of_approx (orbifoldChartLiftApprox_of_children hL2 hL3)

end RicciFlow.Bamler.Structure
