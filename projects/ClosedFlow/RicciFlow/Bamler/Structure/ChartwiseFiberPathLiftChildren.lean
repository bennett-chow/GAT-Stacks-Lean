/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberLiftCoreChildren

/-! # The chartwise fiber path lift (child (i) of 7a-4(i) (c-ii)), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7141
(`Lem_conv_P_star`, the lift of a curve of the limit level to the levels of the rows); Bamler II,
arXiv:2008.09298v2, Theorem 9.31. This is the lemma used for 7a-4 (the fiber lift).

`chartwiseFiberPathLift_of_children` proves the frozen `ChartwiseFiberPathLiftStatement`
(`CentredLimitFiberLiftCoreChildren.lean`) over the named child (i-2)
`FiberFlatReachLocalStatement`, which in turn rests on the named child (i-1)
`UniformEuclideanLevelLiftStatement` (`ChartwiseFiberPathLiftLocalProof.lean`).

Route. The conclusion of the frozen statement reads `γ` only at `0` and `1`, so we work with
the relation `FiberFlatReach g F x y` between points of `N`: every sequence `qₙ → x` in the
levels `{Fₙ = 0}` is the start of smooth curves `σₙ` in the levels, inside one compact set,
with one `g`-speed bound on `[0, 1]`, with `σₙ 1 → y`, and constant near `0` and near `1`.

* `FiberFlatReach.trans` (proved here): concatenate `σₙ(2t)` and `τₙ(2t - 1)`, where `τₙ`
  starts at `σₙ 1`; the flatness makes the junction smooth, the speed bound is multiplied by
  `4`, and the compact sets are united.
* (i-2) `FiberFlatReachLocalStatement`: near a submersive point `x` of `{f = 0}`, every
  `y ∈ {f = 0}` satisfies `FiberFlatReach g F x y` and `FiberFlatReach g F y x` (a chart and
  the Euclidean child (i-1)).
* (i-1) `UniformEuclideanLevelLiftStatement`: the uniform lift in one Euclidean ball.
* `IsPreconnected.induction₂'` on `ℝ` for `(s, t) ↦ FiberFlatReach g F (γ s) (γ t)` closes the
  frozen statement.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, an all-`φ`/all-`Δ` hypothesis, or a sibling
statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The relation -/

/-- **Flat lifts from `x` to `y` in the levels of `Fₙ`.** Every sequence `qₙ → x` with eventually
`Fₙ(qₙ) = 0` starts smooth curves `σₙ : ℝ → N` with `σₙ 1 → y` and, eventually: `σₙ(ℝ) ⊆ K`
for one compact `K`, `Fₙ(σₙ t) = 0`, `σₙ 0 = qₙ`, `|σₙ'|²_g ≤ V` on `[0, 1]` for one `V`, and
`σₙ` constant near `0` and near `1`. -/
def FiberFlatReach {d k : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (F : ℕ → Fin k → N → ℝ) (x y : N) : Prop :=
  ∀ q : ℕ → N, Tendsto q atTop (𝓝 x) → (∀ᶠ n in atTop, ∀ a, F n a (q n) = 0) →
    ∃ K : Set N, IsCompact K ∧ ∃ V : ℝ, ∃ σ : ℕ → ℝ → N,
      Tendsto (fun n => σ n 1) atTop (𝓝 y) ∧
      ∀ᶠ n in atTop, ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ (σ n) ∧ (∀ t, σ n t ∈ K) ∧
        (∀ t a, F n a (σ n t) = 0) ∧ σ n 0 = q n ∧
        (∀ t ∈ Icc (0 : ℝ) 1, g.inner (σ n t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (σ n) t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (σ n) t 1) ≤ V) ∧
        σ n =ᶠ[𝓝 0] (fun _ => q n) ∧ σ n =ᶠ[𝓝 1] (fun _ => σ n 1)

/-! ## The children -/

/-- **Child (i-1): the uniform lift in one Euclidean ball** (Bamler III line 7141). Let `O ⊆ ℝᵈ`
be open with `B̄(z₀, r) ⊆ O`, `Gₙ, g : Fin k → ℝᵈ → ℝ` smooth on `O` (eventually in `n` for
`Gₙ`), with `Gₙ → g` in `C¹` on `B̄(z₀, r)`, `g(z₀) = 0` and `Dg(z₀)` onto. Then there are
`ρ > 0` and `Λ` such that for all `y₀, y₁ ∈ B(z₀, ρ)` with `g(y₁) = 0` and all `pₙ → y₀` with
eventually `Gₙ(pₙ) = 0` there are curves `σₙ` with `σₙ 1 → y₁` and, eventually: `σₙ` smooth,
`σₙ(ℝ) ⊆ B̄(z₀, r)`, `Gₙ(σₙ t) = 0`, `σₙ 0 = pₙ`, `|σₙ'| ≤ Λ` on `[0, 1]`, and `σₙ` constant
near `0` and near `1`.

*Why true (route).* Let `A = Dg(z₀)`, `B` a right inverse of `A`
(`ContinuousLinearMap.exists_rightInverse_of_surjective`), `P = 1 - BA`, and
`Hₙ(z) = B Gₙ(z) + P z`, so `DHₙ - 1 = B (DGₙ - A)`. By `C¹` convergence and continuity of `Dg`
there is `ε ≤ r` with `‖DHₙ - 1‖ ≤ 1/2` on `B(z₀, ε)` for large `n`; by the mean value theorem
`Hₙ` approximates the identity there (`ApproximatesLinearOn`), so it is injective, `2`-anti-
Lipschitz, and onto `B̄(Hₙ z₀, ε/4)` (`ApproximatesLinearOn.closedBall_subset_target`), with a
smooth inverse (`OpenPartialHomeomorph.contDiffAt_symm`, `DHₙ` invertible by
`LinearEquiv.ofInjectiveEndo`). With `s(t) = smoothTransition(3t - 1)`, put
`σₙ(t) = Hₙ⁻¹(P(y₀ + s(t)(y₁ - y₀)) + P(pₙ - y₀))`: since `AP = 0` and `AB = 1`,
`Hₙ(z) ∈ range P` forces `Gₙ(z) = 0`; `Hₙ(pₙ) = P pₙ` gives `σₙ 0 = pₙ`; the anti-Lipschitz
bound and `Hₙ(y₁) → P y₁` give `σₙ 1 → y₁`; `|σₙ'| ≤ 2‖P‖ sup|s'| ‖y₁ - y₀‖`; choose
`ρ ≤ ε / (8(‖P‖ + 1))` so that the argument stays in `B̄(Hₙ z₀, ε/4)`. Size: 300–380.

*Refute verdict.* Not vacuous: `Gₙ = g` linear onto, `σₙ` the straight lift. The bound `Λ` and
`ρ` precede the curves and the start sequence, as needed by (i-2). Without `g(z₀) = 0` the ball
`B(z₀, ρ)` might miss the level; without surjectivity, `Gₙ = g + 1/n`, `g = |x|²` refutes. -/
def UniformEuclideanLevelLiftStatement : Prop :=
  ∀ (d k : ℕ) (O : Set (EuclideanSpace ℝ (Fin d))) (z₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ),
    IsOpen O → 0 < r → closedBall z₀ r ⊆ O →
    ∀ G : ℕ → Fin k → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ᶠ n in atTop, ∀ a, ContDiffOn ℝ ∞ (G n a) O) →
    ∀ g : Fin k → EuclideanSpace ℝ (Fin d) → ℝ, (∀ a, ContDiffOn ℝ ∞ (g a) O) →
    (∀ a, MapCPConvergenceOn (closedBall z₀ r) 1 (fun n => G n a) (g a)) →
    (∀ a, g a z₀ = 0) → (∀ v : Fin k → ℝ, ∃ w, ∀ a, fderiv ℝ (g a) z₀ w = v a) →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ Λ : ℝ, ∀ y₀ ∈ ball z₀ ρ, ∀ y₁ ∈ ball z₀ ρ, (∀ a, g a y₁ = 0) →
      ∀ p : ℕ → EuclideanSpace ℝ (Fin d), Tendsto p atTop (𝓝 y₀) →
      (∀ᶠ n in atTop, ∀ a, G n a (p n) = 0) →
      ∃ σ : ℕ → ℝ → EuclideanSpace ℝ (Fin d), Tendsto (fun n => σ n 1) atTop (𝓝 y₁) ∧
        ∀ᶠ n in atTop, ContDiff ℝ ∞ (σ n) ∧ (∀ t, σ n t ∈ closedBall z₀ r) ∧
          (∀ t a, G n a (σ n t) = 0) ∧ σ n 0 = p n ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (σ n) t‖ ≤ Λ) ∧
          σ n =ᶠ[𝓝 0] (fun _ => p n) ∧ σ n =ᶠ[𝓝 1] (fun _ => σ n 1)

/-- **Child (i-2): flat lifts near a submersive point** (Bamler III line 7141). Under the
hypotheses of `ChartwiseFiberPathLiftStatement`, if `f(x) = 0` and `f` is submersive at `x`,
then every `y` near `x` with `f(y) = 0` satisfies `FiberFlatReach g F x y` and
`FiberFlatReach g F y x`.

*Why true (route).* In the chart `e = chartAt x`, apply (i-1) to `Gₙ = Fₙ ∘ e.symm`,
`g = f ∘ e.symm` on `O = e.target`, `z₀ = e x`, with `B̄(z₀, r) ⊆ e.target` (eventually
`e.symm(B̄(z₀, 2r)) ⊆ Uₙ`, so `Gₙ` is smooth on `B(z₀, 2r)`; the `C¹` convergence is the chart
hypothesis with `p = 1`; `Dg(z₀)` is onto by the chain rule through `e`). For `y` with
`e y ∈ B(z₀, ρ)`, lift `pₙ = e(qₙ)` and push back by `e.symm`; `K = e.symm(B̄(z₀, r))`; the
speed is bounded by `Λ²` times a bound of the pulled-back metric coefficients on `B̄(z₀, r)`.
Size: 200–280 (`ChartwiseFiberPathLiftLocalProof.lean`).

*Refute verdict.* Not vacuous (flat `ℝ⁴`, two coordinates). The two directions use the same
chart; only endpoints in `{f = 0}` are required. -/
def FiberFlatReachLocalStatement : Prop :=
  ∀ (d k : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] (g : SmoothRiemannianMetric (𝓡 d) N)
    (U : ℕ → Set N), (∀ n, IsOpen (U n)) →
    (∀ K : Set N, IsCompact K → ∀ᶠ n in atTop, K ⊆ U n) →
    ∀ F : ℕ → Fin k → N → ℝ, (∀ n a, ContMDiffOn (𝓡 d) 𝓘(ℝ, ℝ) ∞ (F n a) (U n)) →
    ∀ f : Fin k → N → ℝ, (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) →
    (∀ a, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, MapCInfConvergenceOnCompacts c.target
      (fun n z => F n a (c.symm z)) (fun z => f a (c.symm z))) →
    ∀ x : N, (∀ a, f a x = 0) → ScalarFamilySubmersiveAt (𝓡 d) f x →
      ∀ᶠ y in 𝓝 x, (∀ a, f a y = 0) → FiberFlatReach g F x y ∧ FiberFlatReach g F y x

/-! ## Transitivity: concatenation of flat lifts -/

section Reach

variable {d k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N] {g : SmoothRiemannianMetric (𝓡 d) N} {F : ℕ → Fin k → N → ℝ}

omit [IsManifold (𝓡 d) ∞ N] in
/-- The velocity of `s ↦ σ(2s - b)` is twice the velocity of `σ`. -/
theorem flr_mfderiv_affine (σ : ℝ → N) {b t : ℝ}
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun s => σ (2 * s - b)) t 1 =
      (2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b) 1 := by
  have hA : HasDerivAt (fun s : ℝ => 2 * s - b) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const b
  have hAm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * s - b) t :=
    hA.differentiableAt.mdifferentiableAt
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * s - b) t 1 = (2 : ℝ) := by
    rw [mfderiv_eq_fderiv, hA.hasFDerivAt.fderiv]
    change 1 * (2 : ℝ) = 2
    exact one_mul 2
  have h2 : (fun s => σ (2 * s - b)) = σ ∘ (fun s : ℝ => 2 * s - b) := rfl
  rw [h2, mfderiv_comp_apply t hσ hAm, h1]
  set L := mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b) with hL
  calc L (2 : ℝ) = L ((2 : ℝ) • (1 : ℝ)) := congrArg L (mul_one (2 : ℝ)).symm
    _ = (2 : ℝ) • L 1 := L.map_smul 2 1

/-- **Speed of an affine reparametrisation.** If `ρ = σ(2 · - b)` near `t`, then the `g`-speed
of `ρ` at `t` is `4` times that of `σ` at `2t - b`. -/
theorem flr_speed_affine {σ ρ : ℝ → N} (hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ σ) {b t : ℝ}
    (h : ρ =ᶠ[𝓝 t] fun s => σ (2 * s - b)) :
    g.inner (ρ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) ρ t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) ρ t 1) =
      4 * g.inner (σ (2 * t - b)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b) 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b) 1) := by
  have h1 : ρ t = σ (2 * t - b) := h.eq_of_nhds
  have hσm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b) :=
    hσ.contMDiffAt.mdifferentiableAt (by simp)
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 d) ρ t 1 = (2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b) 1 := by
    rw [h.mfderiv_eq]
    exact flr_mfderiv_affine σ hσm
  rw [h2]
  have key : ∀ y : N, y = σ (2 * t - b) →
      g.inner y ((2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b) 1)
        ((2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b) 1) =
      4 * g.inner (σ (2 * t - b)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b) 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) σ (2 * t - b) 1) := by
    rintro _ rfl
    rw [map_smul, ContinuousLinearMap.map_smul₂, smul_eq_mul, smul_eq_mul]
    ring
  exact key _ h1

/-- **Transitivity of flat lifts** (concatenation). -/
theorem FiberFlatReach.trans {x y z : N} (hxy : FiberFlatReach g F x y)
    (hyz : FiberFlatReach g F y z) : FiberFlatReach g F x z := by
  intro q hq hq0
  obtain ⟨K₁, hK₁, V₁, σ, hσ1, hσev⟩ := hxy q hq hq0
  have hF1 : ∀ᶠ n in atTop, ∀ a, F n a (σ n 1) = 0 := by
    filter_upwards [hσev] with n hn a
    exact hn.2.2.1 1 a
  obtain ⟨K₂, hK₂, V₂, τ, hτ1, hτev⟩ := hyz (fun n => σ n 1) hσ1 hF1
  set ρ : ℕ → ℝ → N := fun n t => if t ≤ 1 / 2 then σ n (2 * t - 0) else τ n (2 * t - 1)
    with hρ
  have hρ1 : ∀ n, ρ n 1 = τ n 1 := fun n => by
    simp only [hρ]
    rw [ite_eq_right (show ¬((1 : ℝ) ≤ 1 / 2) by norm_num)]
    norm_num
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, 4 * max (max V₁ V₂) 0, ρ, (tendsto_congr hρ1).2 hτ1, ?_⟩
  filter_upwards [hσev, hτev] with n hσn hτn
  obtain ⟨hs, hsK, hsF, hs0, hsV, hsf0, hsf1⟩ := hσn
  obtain ⟨ht, htK, htF, -, htV, htf0, htf1⟩ := hτn
  have cA : Continuous (fun t : ℝ => 2 * t - 0) := by fun_prop
  have cB : Continuous (fun t : ℝ => 2 * t - 1) := by fun_prop
  have hA : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * t - 0) := by
    apply ContDiff.contMDiff; fun_prop
  have hB : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * t - 1) := by
    apply ContDiff.contMDiff; fun_prop
  have tA : Tendsto (fun t : ℝ => 2 * t - 0) (𝓝 (1 / 2)) (𝓝 1) := cA.tendsto' _ _ (by norm_num)
  have tB : Tendsto (fun t : ℝ => 2 * t - 1) (𝓝 (1 / 2)) (𝓝 0) := cB.tendsto' _ _ (by norm_num)
  have hmid : ∀ᶠ s in 𝓝 (1 / 2 : ℝ), σ n (2 * s - 0) = τ n (2 * s - 1) := by
    filter_upwards [tA.eventually hsf1, tB.eventually htf0] with s h1 h2
    exact h1.trans h2.symm
  have hL : ∀ t ≤ (1 / 2 : ℝ), ρ n =ᶠ[𝓝 t] fun s => σ n (2 * s - 0) := by
    intro t ht'
    rcases ht'.lt_or_eq with ht' | rfl
    · filter_upwards [eventually_lt_nhds ht'] with s hs'
      simp only [hρ, ite_eq_left hs'.le]
    · filter_upwards [hmid] with s hs'
      by_cases hs2 : s ≤ 1 / 2
      · simp only [hρ, ite_eq_left hs2]
      · simp only [hρ, ite_eq_right hs2]
        exact hs'.symm
  have hR : ∀ t, (1 / 2 : ℝ) ≤ t → ρ n =ᶠ[𝓝 t] fun s => τ n (2 * s - 1) := by
    intro t ht'
    rcases ht'.lt_or_eq with ht' | rfl
    · filter_upwards [eventually_gt_nhds ht'] with s hs'
      simp only [hρ, ite_eq_right (not_le.mpr hs')]
    · filter_upwards [hmid] with s hs'
      by_cases hs2 : s ≤ 1 / 2
      · simp only [hρ, ite_eq_left hs2]
        exact hs'
      · simp only [hρ, ite_eq_right hs2]
  have hV0 : 0 ≤ max (max V₁ V₂) 0 := le_max_right _ _
  refine ⟨fun t => ?_, fun t => ?_, fun t a => ?_, ?_, fun t htI => ?_, ?_, ?_⟩
  · rcases le_total t (1 / 2) with h | h
    · exact ((hs.comp hA) t).congr_of_eventuallyEq (hL t h)
    · exact ((ht.comp hB) t).congr_of_eventuallyEq (hR t h)
  · by_cases h : t ≤ 1 / 2
    · simp only [hρ, ite_eq_left h]
      exact Or.inl (hsK _)
    · simp only [hρ, ite_eq_right h]
      exact Or.inr (htK _)
  · by_cases h : t ≤ 1 / 2
    · simp only [hρ, ite_eq_left h]
      exact hsF _ a
    · simp only [hρ, ite_eq_right h]
      exact htF _ a
  · simp only [hρ]
    rw [ite_eq_left (show (0 : ℝ) ≤ 1 / 2 by norm_num), show (2 : ℝ) * 0 - 0 = 0 by norm_num]
    exact hs0
  · rcases le_total t (1 / 2) with h | h
    · rw [flr_speed_affine hs (hL t h)]
      have hI : 2 * t - 0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [htI.1], by linarith⟩
      have := hsV _ hI
      have h1 : V₁ ≤ max (max V₁ V₂) 0 := (le_max_left _ _).trans (le_max_left _ _)
      linarith
    · rw [flr_speed_affine ht (hR t h)]
      have hI : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [htI.2]⟩
      have := htV _ hI
      have h1 : V₂ ≤ max (max V₁ V₂) 0 := (le_max_right _ _).trans (le_max_left _ _)
      linarith
  · have t0 : Tendsto (fun t : ℝ => 2 * t - 0) (𝓝 0) (𝓝 0) := cA.tendsto' _ _ (by norm_num)
    filter_upwards [hL 0 (by norm_num), t0.eventually hsf0] with s h1 h2
    exact h1.trans h2
  · have t1 : Tendsto (fun t : ℝ => 2 * t - 1) (𝓝 1) (𝓝 1) := cB.tendsto' _ _ (by norm_num)
    filter_upwards [hR 1 (by norm_num), t1.eventually htf1] with s h1 h2
    exact h1.trans (h2.trans (hρ1 n).symm)

end Reach

/-! ## The assembly -/

/-- **`ChartwiseFiberPathLiftStatement` over child (i-2).** `IsPreconnected.induction₂'` on `ℝ`
for `(s, t) ↦ FiberFlatReach g F (γ s) (γ t)`, which is transitive (`FiberFlatReach.trans`) and
locally true in both directions (child (i-2) at `γ s`, pulled back along the continuous `γ`). -/
theorem chartwiseFiberPathLift_of_children (hloc : FiberFlatReachLocalStatement.{u}) :
    ChartwiseFiberPathLiftStatement.{u} := by
  intro d k N _ _ _ _ g U hU hexh F hF f hf hconv γ hγ hγz hγs q hq hq0
  have hγc : Continuous γ := hγ.continuous
  have hP : ∀ s t : ℝ, FiberFlatReach g F (γ s) (γ t) := by
    intro s t
    refine isPreconnected_univ.induction₂' (fun s t => FiberFlatReach g F (γ s) (γ t)) ?_ ?_
      (mem_univ s) (mem_univ t)
    · intro s _
      have hl := hloc d k N g U hU hexh F hF f hf hconv (γ s) (hγz s) (hγs s)
      rw [nhdsWithin_univ]
      filter_upwards [(hγc.tendsto s).eventually hl] with t ht
      exact ht (hγz t)
    · intro a b c _ _ _ h1 h2
      exact h1.trans h2
  obtain ⟨K, hK, V, σ, h1, hev⟩ := hP 0 1 q hq hq0
  exact ⟨K, hK, V, σ, h1, hev.mono fun n hn =>
    ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1⟩⟩

end RicciFlow.Bamler.Structure
