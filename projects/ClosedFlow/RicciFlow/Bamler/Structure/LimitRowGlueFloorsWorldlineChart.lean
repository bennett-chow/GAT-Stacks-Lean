/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.ODE.ExistUnique
import RicciFlow.Bamler.Structure.ConeLimitConeFlowTranslation
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsWorldline

/-! # The chart worldline child over the chart field child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455; journal Theorem 9.21(a)), for the maps `ψ_k = G.map k` of a gluing core.

`limitRowGlueFloorsWorldlineChart_of_field` proves `LimitRowGlueFloorsWorldlineChartStatement E`
(`LimitRowGlueFloorsWorldline.lean`) over one child,

* `LimitRowGlueWorldlineChartFieldStatement E` (**the chart field**): for every `δ > 0` and
  large `k` there is a vector field `X_k` on `B̄(w, ε)`, Lipschitz, with `|X_k| ≤ δ`, along
  which the space-time read `Ψ_k = lrstRead ψ_k p_k c c'` is differentiable with
  `dΨ_k(1, X_k) = 0`.

*Proof over the child.* Take `δ = 1 / 2` and `η = ε / 4`. For `q ∈ B(w, ε / 2)`,
Picard–Lindelöf (`IsPicardLindelof`) on `[-ε / 3, ε / 3]` for `ż = X_k(q.1 + t, z)` from
`q.2` gives a curve `α` staying in `B̄(q.2, ε / 4)`, so `γ(t) = (q.1 + t, α t)` stays in
`B̄(w, ε)`. Then `(Ψ_k ∘ γ)' = dΨ_k(1, X_k) = 0` on `(-ε / 3, ε / 3)`, so `Ψ_k ∘ γ` is constant
there (`curve_eq_of_mfderiv_eq_zero`), and `z' = α σ` works for `|σ| ≤ ε / 4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The chart field child -/

variable (E) in
/-- **Child (the chart field).** In the situation of `LimitRowGlueFloorsWorldlineChartStatement`,
for every `δ > 0` and all large `k` there are a vector field `X : ℝ × ℝ^{c.dim} → ℝ^{c.dim}`
and `K ≥ 0` with `X` `K`-Lipschitz on `B̄(w, ε)` and, at every `q ∈ B̄(w, ε)`, `|X q| ≤ δ`, the
read `Ψ_k = lrstRead ψ_k p_k c c'` differentiable at `q` and `dΨ_k(q)(1, X q) = 0`.

*Why true.* `B̄(w, ε)` is a compact subset of the open chart region of `ℛ*`, so its chart image
is a compact subset of `ℛ*`, inside `U_k` for large `k` (`exhausts`); there `Ψ_k` is smooth
(`joint_smooth`). By `limitRowStarDim`, `c.dim = dim E`. By `joint_metric` (order `0`) the
pulled back metrics `G_k(σ, z)(v, v) = |d_zΨ_k v|²` converge uniformly on
`B̄(w, ε) × B̄(0, 1)²` to the chart metrics, which are uniformly positive there, so
`G_k(v, v) ≥ λ |v|²` for large `k`; hence `d_zΨ_k` is injective, so bijective onto
`T M_k` (equal dimensions), and `X_k = -(d_zΨ_k)^{-1} ∂_σΨ_k` gives `dΨ_k(1, X_k) = 0`.
Then `λ |X_k|² ≤ G_k(X_k, X_k) = -b_k(X_k) ≤ sup|b_k| |X_k|`, `b_k = lrstTimeCoord …`, and
`sup |b_k| → 0` on `B̄(w, ε) × B̄(0, 1)` by `time_vector` (order `0`), so `|X_k| ≤ δ` for large
`k`. In a chart of `M_k`, `X_k = -(D_zΨ̃_k)^{-1} ∂_σΨ̃_k` is smooth near `B̄(w, ε)`, so it is
Lipschitz on that compact convex set. Size: about 500–800 lines. -/
def LimitRowGlueWorldlineChartFieldStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      ∀ hZ : IsLimitRowSlabLimit Z φ R C, ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ κ : ℕ → ℕ, StrictMono κ →
      ∀ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 κ,
      ∀ c : R.flow.RegularChart, ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
        Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
          ∃ X : ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim), ∃ K : ℝ≥0,
            LipschitzOnWith K X (Metric.closedBall w ε) ∧ ∀ q ∈ Metric.closedBall w ε,
              ‖X q‖ ≤ δ ∧
              MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E)
                (lrstRead (G.map k) (Z (φ (κ k))).p c c') q ∧
              mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E)
                (lrstRead (G.map k) (Z (φ (κ k))).p c c') q (1, X q) = 0

/-! ## Worldlines of a small field -/

section Worldline
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {N : Type*} [TopologicalSpace N] [ChartedSpace HM N]
  [IsManifold I 1 N]

/-- Picard–Lindelöf, keeping the solution in the ball. -/
private theorem exists_picard_stay_ball {f : ℝ → F → F} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
    {x₀ x : F} {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ Metric.closedBall x₀ r) :
    ∃ α : ℝ → F, α t₀ = x ∧
      (∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t) ∧
      ∀ t, α t ∈ Metric.closedBall x₀ a := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀],
    fun t ht => ?_, fun t => α.compProj_mem_closedBall hf.mul_max_le⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- **Worldlines of a small field.** If `X` is Lipschitz with `|X| ≤ 1 / 2` on `B̄(w, ε)` and
`Ψ` is differentiable there with `dΨ(1, X) = 0`, then for `q ∈ B(w, ε / 2)` and `|σ| ≤ ε / 4`
some `z'` has `(q.1 + σ, z') ∈ B̄(w, ε)` and `Ψ(q.1 + σ, z') = Ψ q`. -/
private theorem exists_worldline_of_field {Ψ : ℝ × F → N} {X : ℝ × F → F} {K : ℝ≥0}
    {w : ℝ × F} {ε : ℝ} (hε : 0 < ε) (hXL : LipschitzOnWith K X (Metric.closedBall w ε))
    (hX : ∀ p ∈ Metric.closedBall w ε, ‖X p‖ ≤ 1 / 2 ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × F) I Ψ p ∧ mfderiv 𝓘(ℝ, ℝ × F) I Ψ p (1, X p) = 0)
    {q : ℝ × F} (hq : q ∈ Metric.ball w (ε / 2)) {σ : ℝ} (hσ : |σ| ≤ ε / 4) :
    ∃ z' : F, (q.1 + σ, z') ∈ Metric.closedBall w ε ∧ Ψ (q.1 + σ, z') = Ψ q := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hq
  obtain ⟨hq1, hq2⟩ := hq
  have hq1' := abs_lt.1 hq1
  have hmem : ∀ t ∈ Icc (-(ε / 3)) (ε / 3), ∀ x ∈ Metric.closedBall q.2 (ε / 4),
      ((q.1 + t, x) : ℝ × F) ∈ Metric.closedBall w ε := by
    intro t ht x hx
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
    rw [Metric.mem_closedBall] at hx
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    linarith [dist_triangle x q.2 w.2]
  let f : ℝ → F → F := fun t x => X (q.1 + t, x)
  have hpl : IsPicardLindelof f (tmin := -(ε / 3)) (tmax := ε / 3)
      ⟨0, by constructor <;> linarith⟩ q.2 ⟨ε / 4, by positivity⟩ 0 ⟨1 / 2, by norm_num⟩ K :=
    { lipschitzOnWith := fun t ht x hx y hy => by
        calc edist (f t x) (f t y) = edist (X (q.1 + t, x)) (X (q.1 + t, y)) := rfl
          _ ≤ K * edist ((q.1 + t, x) : ℝ × F) (q.1 + t, y) :=
            hXL (hmem t ht x hx) (hmem t ht y hy)
          _ = K * edist x y := by
            rw [Prod.edist_eq, edist_self, max_eq_right zero_le]
      continuousOn := fun x hx => by
        refine hXL.continuousOn.comp (by fun_prop) fun t ht => hmem t ht x hx
      norm_le := fun t ht x hx => (hX _ (hmem t ht x hx)).1
      mul_max_le := by
        change (1 / 2 : ℝ) * max (ε / 3 - 0) (0 - -(ε / 3)) ≤ ε / 4 - 0
        rw [sub_zero, zero_sub, neg_neg, max_self, sub_zero]
        linarith }
  obtain ⟨α, hα0, hαd, hαs⟩ :=
    exists_picard_stay_ball hpl (x := q.2) (Metric.mem_closedBall_self le_rfl)
  have hα0' : α 0 = q.2 := hα0
  have hαs' : ∀ t, α t ∈ Metric.closedBall q.2 (ε / 4) := hαs
  let γ : ℝ → ℝ × F := fun t => (q.1 + t, α t)
  have hγmem : ∀ t ∈ Ioo (-(ε / 3)) (ε / 3), γ t ∈ Metric.closedBall w ε :=
    fun t ht => hmem t (Ioo_subset_Icc_self ht) _ (hαs' t)
  have hγd : ∀ t ∈ Ioo (-(ε / 3)) (ε / 3), HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × F) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), X (γ t))) := by
    intro t ht
    have h1 : HasDerivAt α (X (γ t)) t :=
      (hαd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h2 : HasDerivAt γ ((1 : ℝ), X (γ t)) t :=
      ((hasDerivAt_id t).const_add q.1).prodMk h1
    exact hasMFDerivAt_iff_hasFDerivAt.2 h2.hasFDerivAt
  have hcomp : ∀ t ∈ Ioo (-(ε / 3)) (ε / 3), HasMFDerivAt 𝓘(ℝ, ℝ) I (Ψ ∘ γ) t
      ((mfderiv 𝓘(ℝ, ℝ × F) I Ψ (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), X (γ t)))) :=
    fun t ht => (hX _ (hγmem t ht)).2.1.hasMFDerivAt.comp t (hγd t ht)
  have hzero : ∀ t ∈ Ioo (-(ε / 3)) (ε / 3), mfderiv 𝓘(ℝ, ℝ) I (Ψ ∘ γ) t = 0 := by
    intro t ht
    rw [(hcomp t ht).mfderiv]
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv 𝓘(ℝ, ℝ × F) I Ψ (γ t) ((1 : ℝ) • ((1 : ℝ), X (γ t))) = 0
    rw [one_smul]
    exact (hX _ (hγmem t ht)).2.2
  have hσ' := abs_le.1 hσ
  have hσU : σ ∈ Ioo (-(ε / 3)) (ε / 3) := ⟨by linarith, by linarith⟩
  have h0U : (0 : ℝ) ∈ Ioo (-(ε / 3)) (ε / 3) := ⟨by linarith, by linarith⟩
  have heq := curve_eq_of_mfderiv_eq_zero (I := I) (f := Ψ ∘ γ) isOpen_Ioo isPreconnected_Ioo
    (fun t ht => (hcomp t ht).mdifferentiableAt) hzero hσU h0U
  refine ⟨α σ, hmem σ ⟨by linarith, by linarith⟩ _ (hαs' σ), ?_⟩
  simpa only [Function.comp_apply, γ, add_zero, hα0', Prod.mk.eta] using heq

end Worldline

/-! ## The chart worldline child over the chart field child -/

/-- **The chart worldline child over the chart field child** (see the module docstring). -/
theorem limitRowGlueFloorsWorldlineChart_of_field
    (hF : LimitRowGlueWorldlineChartFieldStatement.{u} E) :
    LimitRowGlueFloorsWorldlineChartStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G c c' hc' w ε hε hball
  refine ⟨ε / 4, by positivity, ?_⟩
  filter_upwards [hF Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ G c c' hc' w ε hε hball
    (1 / 2) (by norm_num)] with k hk
  obtain ⟨X, K, hXL, hX⟩ := hk
  intro q hq σ hσ
  exact exists_worldline_of_field hε hXL hX hq hσ

end RicciFlow.Bamler.Structure
