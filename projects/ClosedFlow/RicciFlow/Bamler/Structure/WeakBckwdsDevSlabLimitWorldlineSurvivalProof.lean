/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineChartProof

/-! # (a-2-ii) worldline survival in the slab limit: the split (J582)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`, obtained from `Thm_limit_from_almost_cone`), and the
proof of `Thm_limit_from_almost_cone` in the case `k = n - Δ`, lines 5826–5832.

**Which route is non-circular.** At this point of the paper only `Δ = 1, 2` are verified
(line 7150). `Thm_limit_from_static` gives `ℛ = M∞ × (-T∞, 0)` only for `Δ ≥ 3` (line 5463) and
the time-shift invariance `𝒳_{<0} = X∞ × (-T∞, 0)` of the whole `𝔽`-limit only for `Δ ≥ 4`
(lines 5466–5467); so the "time-shift invariance of the `𝔽`-limit" route is not available here.
The source's splitting (line 7187) is the case `k = n - Δ = n - 2` of `Thm_limit_from_almost_cone`,
whose worldline completeness is proved at the level of `ℛ` (lines 5826–5829): "by `Lem_tdrrm`
every trajectory `γ` of `∂_𝔱` is defined on `(-∞, t*)` with `f∞ → ∞` as `t ↗ t*` if `t* < 0`;
this contradicts `∂_𝔱 q∞ = 0`, `∂_𝔱 y∞ = 0`". That is the route followed here.

The frozen `WeakBckwdsDevSlabLimitWorldlineSurvivalStatement` (J253) is closed
(`weakBckwdsDevSlabLimitWorldlineSurvival_of_children`) over three children:

* **(B) backward**: `WeakBckwdsDevSlabWorldlineBackwardStatement`, "defined on `(-∞, t*)`".
* **(F-1) an early death makes the kernels vanish**:
  `WeakBckwdsDevSlabWorldlineDeathKernelStatement`, "`f∞ → ∞` as `t ↗ t*` if `t* < 0`", with an
  arbitrary later base point (`Lem_tdrrm` (g), lines 4752–4760, at points of the worldline,
  whose radius is bounded below by the Claim `eq_tdrrm_q_bound`, line 5804).
* **(F-2) the kernel from the pole persists**: `WeakBckwdsDevSlabWorldlineKernelPersistsStatement`,
  the contradiction: `K(x∞; γ(t)) = (4π|t|)^{-n/2} e^{-f∞(γ(t))}` with
  `f∞ = W∞ + (q∞ + |y∞|²) / (4|t|)`, and `q∞`, `y∞` constant along `γ`.

Glue (proved): backward times come from (B); forward times by the first-exit argument (copied
from the proved `mem_of_no_first_exit` / `survivalTimes_mem_nhds_of_mem` of
`CodimTwoRegularWorldlineCompleteProof.lean`), a first exit time `T < 0` being excluded by
(F-1) + (F-2).

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (FX) or `CurvBall` is used; no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`,
`Lem_tdrrm` (g) constant, `Thm1560SingularSliceNullStatement` (a `Δ = 4` input) or structure
theory at `Δ ≥ 3` is used.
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

/-! ## The children -/

variable (E) in
/-- **(B) Backward survival** (Bamler III, proof of `Thm_limit_from_almost_cone`, case
`k = n - Δ`, lines 5826–5828, "defined on an interval of the form `(-∞, t*)`"). In the setting
of `WeakBckwdsDevSlabLimitWorldlineSurvivalStatement`, every regular point at a time
`s₀ ∈ [-131, -1]` survives until every time of `(-132, s₀]`.

*Why true.* `Lem_tdrrm` (g) (lines 4752–4757): every `x' ∈ ℛ*` survives backward on
`(𝔱(x') - r̃²(x'), 𝔱(x')]`, and `ℛ = ℛ*` (CSR(n,1)). Along a backward worldline `r̃` stays bounded
below: `r̃ ≥ c(Y) √q∞` (Claim `eq_tdrrm_q_bound`, line 5804, from `Prop_eps_reg_codim_2`, i.e.
`Δ = 2`), with `∂_𝔱 q∞ = 0` (`eq_q_infty_idenitities`); points with `q∞ = 0` are limits of points
with `q∞ > 0`. Only `Δ = 2` and `Δ`-free results are used. Size: 250–400 (split first). -/
def WeakBckwdsDevSlabWorldlineBackwardStatement : Prop :=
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
    (x : Rl.flow.regularPart), ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
    Ioc (-132 : ℝ) ((x : Rl.flow.SpaceTime).time : ℝ) ⊆
      (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x

variable (E) in
/-- **(F-1) An early death makes every later kernel vanish along the worldline** (Bamler III,
lines 5828–5829, "`lim_{t ↗ t*} f∞ = ∞` if `t* < 0`", from `Lem_tdrrm` (g), lines 4752–4760).
In the setting of `WeakBckwdsDevSlabLimitWorldlineSurvivalStatement`, if a regular point `x` at a
time in `[-131, -1]` survives on `[𝔱(x), T)`, `𝔱(x) < T < 0`, but not until `T`, then
`K(x''; x(s)) → 0` as `s ↗ T` for every `x''` later than `T`.

*Why true.* At `x(s)` close to `T`, `Lem_tdrrm` (g) gives `T* ≤ r̃²(x(s))` such that `x(s)`
survives on `(s - r̃², s + T*)`; `r̃` is bounded below along the worldline (`r̃ ≥ c √q∞`,
line 5804, `∂_𝔱 q∞ = 0`), so `T* < r̃²` and `s + T* = T` for `s` close to `T`, and the death
clause of (g) gives `sup K(x''; ·) → 0` along the ball, hence along the worldline. This is the
slab-row counterpart of `CodimTwoWorldlineForwardDeathStatementGen`. In the model `ℝⁿ × ℝ₋` the
hypotheses are never met. Size: 250–400. -/
def WeakBckwdsDevSlabWorldlineDeathKernelStatement : Prop :=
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
    (x : Rl.flow.regularPart), ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
    ∀ T : ℝ, ((x : Rl.flow.SpaceTime).time : ℝ) < T → T < 0 →
      Ico ((x : Rl.flow.SpaceTime).time : ℝ) T ⊆
        (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      T ∉ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      ∀ x'' : Rl.flow.SpaceTime, T < (x''.time : ℝ) →
        (Rl.flow.regularPartSpacetime hI hIn hcompat).SupTendstoZero {x} T
          (fun z => Rl.flow.regularPartHeatKernel x'' z)

variable (E) in
/-- **(F-2) The kernel of a later point stays bounded below along a worldline** (Bamler III,
line 5829, "this, however, would contradict the identities (`eq_q_infty_idenitities`) and
`∂_𝔱 y∞_j = 0`"; `Thm_limit_from_almost_cone` with `k = n - 2`, lines 5742–5760; Bamler II
Theorem 9.31 for `fᵢ → f∞`, `yᵢ → y∞` on `ℛ`). In the setting of
`WeakBckwdsDevSlabLimitWorldlineSurvivalStatement`, if a regular point `x` at a time in
`[-131, -1]` survives on `[𝔱(x), T)`, `𝔱(x) < T < 0`, then some `x''` later than `T` has
`K(x''; x(s)) ↛ 0` as `s ↗ T`.

*Why true.* Take `x'' = x∞`, the point of `𝒳₀`. On `ℛ`, `K(x∞; ·) = (4πτ)^{-n/2} e^{-f∞}` and
`f∞ = W∞ + (q∞ + |y∞|²)/(4τ)` (`eq_qi_def`); `∂_𝔱 q∞ = 0` (`eq_q_infty_idenitities`) and
`∂_𝔱 y∞ = Δ y∞ = 0` (`∇² y∞ = 0`), so along the worldline `f∞ ≤ C` on `[𝔱(x), T)` (`τ ≥ |T| > 0`)
and `K(x∞; x(s)) ≥ (4π · 132)^{-n/2} e^{-C} > 0`. Only `Δ`-free results are used. In the model
`ℝⁿ × ℝ₋` it is the Gaussian bound. Size: 200–350, over a named Bamler II Thm 9.31 input. -/
def WeakBckwdsDevSlabWorldlineKernelPersistsStatement : Prop :=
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
    (x : Rl.flow.regularPart), ((x : Rl.flow.SpaceTime).time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
    ∀ T : ℝ, ((x : Rl.flow.SpaceTime).time : ℝ) < T → T < 0 →
      Ico ((x : Rl.flow.SpaceTime).time : ℝ) T ⊆
        (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x →
      ∃ x'' : Rl.flow.SpaceTime, T < (x''.time : ℝ) ∧
        ¬ (Rl.flow.regularPartSpacetime hI hIn hcompat).SupTendstoZero {x} T
          (fun z => Rl.flow.regularPartHeatKernel x'' z)

/-! ## Elementary lemmas (copied from `CodimTwoRegularWorldlineCompleteProof.lean`) -/

/-- **Survival times are a neighbourhood of each interior survival time** (a copy of
`survivalTimes_mem_nhds_of_mem`): the chart through `x(σ)` has relatively open times. -/
theorem weakBckwdsDev_survivalTimes_mem_nhds {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜} {x : 𝓜} {σ : ℝ}
    (hσ : σ ∈ 𝓢.survivalTimes x) (hI : I ∈ 𝓝 σ) : 𝓢.survivalTimes x ∈ 𝓝 σ := by
  obtain ⟨φ, hφ, ⟨b, ⟨s', hs'⟩⟩, hb⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint x σ)
  obtain rfl : s' = σ := (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.time_survivalPoint hσ)
  have hsub := RicciFlow.Geometry.RicciFlowSpacetime.times_subset_survivalTimes hφ hs' hb.symm
  have hn : φ.times ∈ 𝓝[I] s' := φ.times_mem_nhdsWithin s' hs'
  rw [nhdsWithin_eq_nhds.2 hI] at hn
  exact mem_of_superset hn hsub

/-- **The first exit time** (a copy of `mem_of_no_first_exit`). If `S ∋ t` is a neighbourhood of
each of its negative points, and no `T ∈ (t, 0)` is a first exit time, then `S ⊇ [t, 0)`. -/
theorem weakBckwdsDev_mem_of_no_first_exit {S : Set ℝ} {t s : ℝ} (ht : t ∈ S)
    (hopen : ∀ σ ∈ S, σ < 0 → S ∈ 𝓝 σ) (hts : t ≤ s) (hs0 : s < 0)
    (hexit : ∀ T, t < T → T < 0 → Ico t T ⊆ S → T ∉ S → False) : s ∈ S := by
  by_contra hsS
  set A : Set ℝ := {σ | σ ∈ Icc t s ∧ σ ∉ S}
  have hsA : s ∈ A := ⟨⟨hts, le_rfl⟩, hsS⟩
  have hne : A.Nonempty := ⟨s, hsA⟩
  have hbdd : BddBelow A := ⟨t, fun σ h => h.1.1⟩
  set T : ℝ := sInf A
  have hTs : T ≤ s := csInf_le hbdd hsA
  have htT : t ≤ T := le_csInf hne fun σ h => h.1.1
  have hIco : Ico t T ⊆ S := by
    intro σ hσ
    by_contra hσS
    have : T ≤ σ := csInf_le hbdd ⟨⟨hσ.1, by linarith [hσ.2]⟩, hσS⟩
    linarith [hσ.2]
  have hTS : T ∉ S := by
    intro hTS
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hopen T hTS (by linarith))
    obtain ⟨a, haA, haT⟩ := exists_lt_of_csInf_lt hne (show T < T + ε by linarith)
    have hTa : T ≤ a := csInf_le hbdd haA
    apply haA.2
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, haT⟩
  have htT' : t < T := lt_of_le_of_ne htT fun h => hTS (h ▸ ht)
  exact hexit T htT' (by linarith) hIco hTS

/-! ## The glue -/

/-- **(a-2-ii) over (B), (F-1) and (F-2).** Backward times from (B); forward times by the
first-exit argument, a first exit `T < 0` being excluded by (F-1) and (F-2). -/
theorem weakBckwdsDevSlabLimitWorldlineSurvival_of_children
    (hB : WeakBckwdsDevSlabWorldlineBackwardStatement.{u} E)
    (hF1 : WeakBckwdsDevSlabWorldlineDeathKernelStatement.{u} E)
    (hF2 : WeakBckwdsDevSlabWorldlineKernelPersistsStatement.{u} E) :
    WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx s hs
  rcases le_total s ((x : Rl.flow.SpaceTime).time : ℝ) with hle | hle
  · exact hB n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx
      ⟨hs.1, hle⟩
  · have hts : ((x : Rl.flow.SpaceTime).time : ℝ) ∈
        (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes x := by
      have h0 := (Rl.flow.regularPartSpacetime hI hIn hcompat).time_mem_survivalTimes x
      rwa [regularPartSpacetime_time] at h0
    refine weakBckwdsDev_mem_of_no_first_exit hts
      (fun σ hσ hσ0 => weakBckwdsDev_survivalTimes_mem_nhds hσ
        (by rw [hlim.2.1]; exact Iic_mem_nhds hσ0)) hle (by linarith [hs.2]) ?_
    intro T hxT hT0 hIco hTS
    obtain ⟨x'', hx'', hnot⟩ :=
      hF2 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx T hxT
        hT0 hIco
    exact hnot (hF1 n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat x hx
      T hxT hT0 hIco hTS x'' hx'')

end RicciFlow.Bamler.Structure
