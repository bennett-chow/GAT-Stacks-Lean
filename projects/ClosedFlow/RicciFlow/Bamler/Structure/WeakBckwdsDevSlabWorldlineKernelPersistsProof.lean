/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitWorldlineSurvivalProof
import RicciFlow.Bamler.Structure.LimitRowLaplacianJetMetricProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPoleGradEnergyAgeProof

/-! # (F-2) the pole kernel persists along a regular worldline (J596)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone` with
`k = n - 2` (lines 5742–5760) and the end of its proof (lines 5826–5832).

**Truth check (`ℛ` level).** On `ℛ` of the slab limit, `K(x∞; ·) = (4πτ)^{-n/2} e^{-f∞}` and
`f∞ = W∞ + (q∞ + |y∞|²)/(4τ)` (`eq_qi_def`, line 5748, `i = ∞`); `∂_𝔱 q∞ = 0`
(`eq_q_infty_idenitities`, line 5753) and `∂_𝔱 y∞_j = 0` (line 5830). Along a worldline on
`[𝔱(x), T)`, `T < 0`, the numerator `q∞ + |y∞|²` is constant and `τ ∈ (|T|, |𝔱(x)|]`, so
`K(x∞; x(s)) ≥ (4π|𝔱(x)|)^{-n/2} e^{-W∞ - |q∞(x) + |y∞(x)|²|/(4|T|)} > 0`. Only `Δ`-free
results and the `Δ = 2` case `k = n - 2` are used. In the model `ℝⁿ × ℝ₋` this is the Gaussian
lower bound. Verdict: (F-2) is TRUE.

**Split.**
* **(F2-a)** `WeakBckwdsDevSlabPoleKernelGaussianStatement` (open): the potential formula on
  `ℛ_{<0}` with the identities `∂_𝔱 q∞ = 0`, `∂_𝔱 y∞_j = 0` along worldlines, for one choice
  of `(W∞, q∞, y∞)` (one existential, so the formula and the identities speak of the same data).
  The time-derivative half is the same input as (B)'s `(B-3)` (J594, cited by name only).
* **(F2-b)** constancy of `q∞`, `y∞` along the worldline over the window: proved here
  (`weakBckwdsDev_const_of_hasDerivAt_zero`, mean value theorem).
* **(F2-c)** the lower bound of `K(x∞; ·)` from the formula: proved here, inside
  `weakBckwdsDevSlabWorldlineKernelPersists_of_gaussian`.

**Assembly.** `weakBckwdsFlatDevelopmentWA_of_regularBall'''` is J586's nine-binder closer with
hFCQ discharged by J558's `weakBckwdsDevStaticConeFarPoleSecondMoment`.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (FX) or `CurvBall` is used; no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`,
`Lem_tdrrm` (g) constant, `thm1560NoEarlyDeath_of_singularSliceNull` or structure theory at
`Δ ≥ 3` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The child (F2-a) -/

variable (E) in
/-- **(F2-a) The Gaussian form of the pole kernel on `ℛ`** (Bamler III,
`Thm_limit_from_almost_cone`, `k = n - 2`, lines 5742–5760: `eq_qi_def` at `i = ∞`,
`∂_𝔱 q∞ = 0` from `eq_q_infty_idenitities`, and `∂_𝔱 y∞_j = 0`, line 5830; Bamler II
Theorem 9.31 for `fᵢ → f∞`, `yᵢ → y∞` on `ℛ`). In the setting of
`WeakBckwdsDevSlabLimitWorldlineSurvivalStatement`, for the point `o` of the slice at time `0`
there are `W∞ ∈ ℝ` and functions `q∞`, `y∞_1, …, y∞_{n-2}` on `ℛ` with

* `K(o; z) = (4πτ)^{-n/2} exp(-(W∞ + (q∞(z) + Σⱼ y∞_j(z)²)/(4τ)))`, `τ = -𝔱(z)`, at every
  `z ∈ ℛ` with `𝔱(z) < 0`;
* `q∞` and every `y∞_j` have time derivative `0` along every worldline at every negative time.

*Why true.* `K(x∞; ·) = (4πτ)^{-n/2} e^{-f∞}` on `ℛ` with `f∞ = lim fᵢ` (Bamler II Theorem 9.31;
the slice at `0` is `{x∞}`), and `q∞ := 4τ(f∞ - W∞) - Σ y∞_j²` is the `i = ∞` case of `eq_qi_def`.
The identities are `eq_q_infty_idenitities` (`∂_𝔱 q∞ = 0`) and `∂_𝔱 y∞_j = Δ y∞_j = 0`
(`∇² y∞_j = 0`). All of this is `ℛ`-level and `Δ`-free; it does not use the splitting of `ℛ`
into a product (which is what (a-2-ii) feeds). The time-derivative half is the input `(B-3)` of
(B) (J594). In the model `ℝⁿ × ℝ₋`: `W∞ = 0`, `q∞ = |x'|²` on the `ℝ²` factor, `y∞` the
remaining coordinates. Size: 250–400, over the proved `limitRowSmoothConvergenceAlong'` (split
the formula and the two identities). -/
def WeakBckwdsDevSlabPoleKernelGaussianStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (o : Rl.flow.SpaceTime), (o.time : ℝ) = 0 →
  ∃ (W : ℝ) (q : Rl.flow.regularPart → ℝ) (yv : Fin (n - 2) → Rl.flow.regularPart → ℝ),
    (∀ z : Rl.flow.regularPart, ((z : Rl.flow.SpaceTime).time : ℝ) < 0 →
      Rl.flow.regularPartHeatKernel o z =
        (4 * Real.pi * -((z : Rl.flow.SpaceTime).time : ℝ)) ^ (-(n : ℝ) / 2) *
          Real.exp (-(W + (q z + ∑ j, yv j z ^ 2) /
            (4 * -((z : Rl.flow.SpaceTime).time : ℝ))))) ∧
    ∀ z : Rl.flow.regularPart,
      ∀ s ∈ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes z, s < 0 →
        HasDerivAt (fun σ => q ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint z σ))
          0 s ∧
        ∀ j, HasDerivAt
          (fun σ => yv j ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint z σ)) 0 s

/-! ## (F2-b): constancy along the worldline -/

/-- **(F2-b), calculus.** A real function with derivative `0` at every point of `[a, b]` takes
the same value at `b` as at `a`. -/
theorem weakBckwdsDev_const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ σ ∈ Icc a b, HasDerivAt f 0 σ) : f b = f a :=
  constant_of_has_deriv_right_zero
    (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
    (fun σ hσ => (hd σ (Ico_subset_Icc_self hσ)).hasDerivWithinAt) b ⟨hab, le_rfl⟩

/-! ## The glue: (F2-b) and (F2-c) -/

/-- **(F-2) over (F2-a).** Take `x'' = o`, the point at time `0`. Along `[𝔱(x), T)` the
numerator `q∞ + |y∞|²` is constant (F2-b) and `τ ∈ (|T|, |𝔱(x)|]`, so the Gaussian form gives
`K(o; x(s)) ≥ (4π|𝔱(x)|)^{-n/2} e^{-W∞ - |Q|/(4|T|)} > 0` (F2-c). -/
theorem weakBckwdsDevSlabWorldlineKernelPersists_of_gaussian
    (hG : WeakBckwdsDevSlabPoleKernelGaussianStatement.{u} E) :
    WeakBckwdsDevSlabWorldlineKernelPersistsStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx T hxT hT0
    hIco
  set 𝓢 := Rl.flow.regularPartSpacetime hI hIn hcompat with h𝓢
  obtain ⟨h0, -⟩ := hlim.2.2.2.2.1
  have hne : Nonempty (Rl.flow.Slice ⟨0, h0⟩) :=
    nonempty_of_isProbabilityMeasure (Rl.conjugate.probability ⟨0, h0⟩ : Measure _)
  let o : Rl.flow.SpaceTime := ⟨⟨0, h0⟩, Classical.choice hne⟩
  have ho : (o.time : ℝ) = 0 := rfl
  obtain ⟨W, q, yv, hform, hderiv⟩ :=
    hG n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat o ho
  set a : ℝ := ((x : Rl.flow.SpaceTime).time : ℝ) with ha
  set Q : ℝ := q x + ∑ j, yv j x ^ 2 with hQ
  -- (F2-b): the numerator is constant on `[a, s]` for `s ∈ [a, T)`.
  have hconst : ∀ s ∈ Ico a T,
      q (𝓢.survivalPoint x s) + ∑ j, yv j (𝓢.survivalPoint x s) ^ 2 = Q := by
    intro s hs
    have hd : ∀ σ ∈ Icc a s, σ ∈ 𝓢.survivalTimes x ∧ σ < 0 := fun σ hσ =>
      ⟨hIco ⟨hσ.1, lt_of_le_of_lt hσ.2 hs.2⟩, by linarith [hσ.2, hs.2]⟩
    have hx0 : 𝓢.survivalPoint x a = x := 𝓢.survivalPoint_time x
    have hq : q (𝓢.survivalPoint x s) = q x := by
      have := weakBckwdsDev_const_of_hasDerivAt_zero (f := fun σ => q (𝓢.survivalPoint x σ))
        hs.1 fun σ hσ => (hderiv x σ (hd σ hσ).1 (hd σ hσ).2).1
      simpa [hx0] using this
    have hy : ∀ j, yv j (𝓢.survivalPoint x s) = yv j x := by
      intro j
      have := weakBckwdsDev_const_of_hasDerivAt_zero
        (f := fun σ => yv j (𝓢.survivalPoint x σ))
        hs.1 fun σ hσ => (hderiv x σ (hd σ hσ).1 (hd σ hσ).2).2 j
      simpa [hx0] using this
    simp only [hq, hy, hQ]
  -- (F2-c): the lower bound.
  have ha0 : 0 < -a := by linarith
  have hT : 0 < -T := by linarith
  set c : ℝ := (4 * Real.pi * -a) ^ (-(n : ℝ) / 2) * Real.exp (-(W + |Q| / (4 * -T)))
    with hc
  have hcpos : 0 < c := by positivity
  have hlow : ∀ s ∈ Ico a T, c ≤ Rl.flow.regularPartHeatKernel o (𝓢.survivalPoint x s) := by
    intro s hs
    have hsx : s ∈ 𝓢.survivalTimes x := hIco hs
    have htime : (((𝓢.survivalPoint x s : Rl.flow.regularPart) : Rl.flow.SpaceTime).time : ℝ)
        = s := 𝓢.time_survivalPoint hsx
    have hs0 : s < 0 := by linarith [hs.2]
    rw [hform _ (by rw [htime]; exact hs0), htime, hconst s hs]
    have hτ : 0 < -s := by linarith
    have hτT : -T < -s := by linarith [hs.2]
    have hτa : -s ≤ -a := by linarith [hs.1]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · apply Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · apply Real.exp_le_exp.2
      have h1 : Q / (4 * -s) ≤ |Q| / (4 * -T) := by
        calc Q / (4 * -s) ≤ |Q| / (4 * -s) :=
              div_le_div_of_nonneg_right (le_abs_self Q) (by positivity)
          _ ≤ |Q| / (4 * -T) :=
              div_le_div_of_nonneg_left (abs_nonneg Q) (by positivity) (by linarith)
      linarith
  refine ⟨o, by rw [ho]; exact hT0, ?_⟩
  intro hsup
  obtain ⟨δ, hδ, hball⟩ := hsup c hcpos
  set s : ℝ := max (T - δ / 2) ((a + T) / 2) with hsdef
  have hsT : s < T := max_lt (by linarith) (by linarith)
  have hsa : a ≤ s := le_trans (by linarith) (le_max_right _ _)
  have hsδ : T - δ < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsx : s ∈ 𝓢.survivalTimes x := hIco ⟨hsa, hsT⟩
  have hlt := hball s ⟨hsδ, hsT⟩ x rfl (𝓢.survivalPoint x s) (𝓢.survivesTo_survivalPoint hsx)
  linarith [hlow s ⟨hsa, hsT⟩]

/-- **(a-2-ii) over (B), (F-1) and (F2-a).** -/
theorem weakBckwdsDevSlabLimitWorldlineSurvival_of_gaussian
    (hB : WeakBckwdsDevSlabWorldlineBackwardStatement.{u} E)
    (hF1 : WeakBckwdsDevSlabWorldlineDeathKernelStatement.{u} E)
    (hG : WeakBckwdsDevSlabPoleKernelGaussianStatement.{u} E) :
    WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E :=
  weakBckwdsDevSlabLimitWorldlineSurvival_of_children hB hF1
    (weakBckwdsDevSlabWorldlineKernelPersists_of_gaussian hG)

/-! ## Assembly: hDevWA with hFCQ discharged -/

/-- **hDevWA over eight open binders**: J586's `weakBckwdsFlatDevelopmentWA_of_regularBall''`
with hFCQ discharged by J558's `weakBckwdsDevStaticConeFarPoleSecondMoment`. -/
theorem weakBckwdsFlatDevelopmentWA_of_regularBall'''
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo' : WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_regularBall'' hB2 hsv hFS hB3c hKPlo' hKPup
    weakBckwdsDevStaticConeFarPoleSecondMoment hSC hFarCoord

end RicciFlow.Bamler.Structure
