/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmQBoundLocal

/-! # The Claim `eq_tdrrm_q_bound` on `ℛ_{-a}` from a local curvature floor, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(lines 5803–5836), `k = n - 1`, `Δ = 1`.

`CodimTwoTdrrmRowSplitSmallStatementGen` is proved here by the small-scale branch of
`codimTwoTdrrmRowSplit_of_children` (`Prop_extending_splitting_maps_almost_radial` at the pole
scale `r = 1`, `CodimTwoBadRowGen.isStronglySplit_of_almostRadial`), fed by the proved
`codimTwoTdrrmRowTransport_ofRatio` and `codimTwoTdrrmRowRadialMass_ofRatio`. With it,
`CodimTwoTdrrmQBoundStatementGen E n` is proved with no hypotheses
(`codimTwoTdrrmQBound_of_local`), and its conclusion follows from `workingAssumptionOne`
(`codimTwoTdrrmQBoundConclusion_of_local`).

**Deviation from the source** (recorded in `CodimTwoTdrrmQBoundLocal.lean`): the local floor
`r_Rm ≥ c₀ · min(1, √q∞)` replaces the paper's uniform `r̃ ≥ c(Y) √q∞`
(lines 5803–5834), and the uniform clause is not recovered. The Claim's conclusion
(relative compactness of the balls `B(z, √q∞(z)/2)`, uniform `c = 1/2`) is unchanged. See
the project notes
`the project notes`, §1. The open child
`CodimTwoTdrrmRowSplitLargeStatementGen` is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Splitting at the chart points at bounded scales, proved** (the small-scale branch of
`codimTwoTdrrmRowSplit_of_children`, with `β = β₀ / 2`). -/
theorem codimTwoTdrrmRowSplitSmall {n : ℕ} :
    CodimTwoTdrrmRowSplitSmallStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    ε hε
  set nE := Module.finrank ℝ E with hnE
  set η := splittingExtensionWeakTolerance ε with hη
  have hηspec := splittingExtensionWeakTolerance_spec hε.1
  set β₀ := splittingExtensionScaleFactor nE η with hβ₀
  have hβ0 : 0 < β₀ := (splittingExtensionScaleFactor_spec nE
    (show η ∈ Ioc (0 : ℝ) 1 from ⟨hηspec.1.1, hηspec.1.2.trans (by norm_num)⟩)).1.1
  refine ⟨β₀ / 2, half_pos hβ0, fun z hz ρ hρ => ?_⟩
  have hsq : 0 ≤ Real.sqrt (q z) := Real.sqrt_nonneg _
  have hρ0 : 0 < ρ := hρ.1
  have hρsmall : ρ ≤ β₀ / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_left 1 (Real.sqrt (q z))) (half_pos hβ0).le
    rw [mul_one] at this
    exact hρ.2.trans this
  obtain ⟨A₀, hA₀⟩ := codimTwoTdrrmRowTransport_ofRatio hdim Y X htol φ R C hRC a ha σ hσ L hpt z
  set A : ℝ := max (A₀ + 1) 2 with hAdef
  have hA2 : 2 ≤ A := le_max_right _ _
  obtain ⟨τ₀, hτ₀, hM⟩ := codimTwoTdrrmRowRadialMass_ofRatio hdim Y X y δ htol hδ hsplitY hst
    hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq z hz
  set ℓ := ρ / β₀ with hℓ
  have hℓ0 : 0 < ℓ := div_pos hρ0 hβ0
  set τ := min τ₀ (ℓ ^ 2 / (8 * (nE : ℝ))) with hτ
  have hnpos : 0 < nE := Nat.pos_of_ne_zero (NeZero.ne _)
  have hτ0 : 0 < τ := lt_min hτ₀ (by positivity)
  set ζ := τ / ℓ ^ 2 with hζ
  have hζ0 : 0 < ζ := div_pos hτ0 (by positivity)
  have hθ := (splittingExtensionThreshold_spec nE Y A hε.1 hℓ0 hβ0 hζ0).2.2.2.1
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hmax : Tendsto (fun i => max (X i).tolerance (δ i)) atTop (𝓝 0) := by
    have h := htol.max hδ
    rwa [max_self] at h
  have hℓq : ℓ ^ 2 ≤ q z / 2 := by
    have h1 : ρ ≤ β₀ / 2 * Real.sqrt (q z) :=
      hρ.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (half_pos hβ0).le)
    have h2 : ℓ ≤ Real.sqrt (q z) / 2 := by
      rw [hℓ, div_le_iff₀ hβ0]
      linarith
    have h3 : ℓ ^ 2 ≤ (Real.sqrt (q z) / 2) ^ 2 := pow_le_pow_left₀ hℓ0.le h2 2
    have h4 : (Real.sqrt (q z) / 2) ^ 2 = q z / 4 := by
      rw [div_pow, Real.sq_sqrt hz.le]
      norm_num
    rw [h4] at h3
    linarith
  filter_upwards [hψ.eventually hst, hψ.eventually hss,
    (hmax.comp hψ).eventually (ge_mem_nhds hθ),
    CodimTwoBadRowGen.eventually_splittingStart_le htol hψ (A ^ 2) 1 1,
    CodimTwoBadRowGen.eventually_splittingStart_le htol hψ a 1 1,
    hχ.tendsto_atTop.eventually hA₀, hM τ ⟨hτ0, min_le_left _ _⟩]
    with i hsti hssi hθi hks h1 hWi hMi
  set Z := X (φ (σ (χ i))) with hZ
  have htolpos : 0 < Z.tolerance := Z.tolerance_mem.1
  have hδ'1 : max Z.tolerance (δ (φ (σ (χ i)))) < 1 :=
    max_lt Z.tolerance_mem.2 hssi.epsilon_lt_one
  simp only [splittingStart, one_pow, mul_one, inv_one] at hks h1
  have hks' : splittingStart Z.T Z.tolerance 1 ≤ Z.T - A ^ 2 := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have h₁ : splittingStart Z.T Z.tolerance 1 ≤ Z.T + -a := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have h₂ : Z.T + -a ≤ Z.T := by linarith [ha.1]
  have hW := hWi h₁ h₂
  obtain ⟨v, hv⟩ := Z.isStronglySplit_of_almostRadial (y (φ (σ (χ i)))) (L.chart (χ i) z)
    ((hsplitY (φ (σ (χ i)))).mono htolpos (le_max_left _ _))
    (hssi.mono (le_max_right _ _) hδ'1) (hsti.mono (le_max_right _ _) hδ'1)
    (le_max_left _ _) hε ha hρ0 (by linarith) hA2 hτ₀ hθi hks' h₁ h₂
    (by linarith [le_max_left (A₀ + 1) 2]) (hℓq.trans hMi)
  have hdimk : ((n : ℤ)).toNat = codimTwoSplitDim n + 1 := by
    have : 1 ≤ n := by omega
    simp only [codimTwoSplitDim]
    omega
  exact ⟨fun j => v (finCongr hdimk j), hv.reindex (finCongr hdimk).toEmbedding⟩

/-- **The Claim `eq_tdrrm_q_bound` on `ℛ_{-a}`, proved with no hypotheses**, through the local
curvature floor `c₀ · min(1, √q∞)` (a deviation from the source's uniform `r̃ ≥ c(Y) √q∞`,
lines 5803–5834, which is not recovered; the conclusion with uniform `c = 1/2` is unchanged;
`the project notes`, §1). -/
theorem codimTwoTdrrmQBound_of_local {n : ℕ} : CodimTwoTdrrmQBoundStatementGen.{u} E n :=
  codimTwoTdrrmQBound_of_rowRadiusLocal
    (codimTwoTdrrmRowRadiusLocal_of_splitSmall codimTwoTdrrmRowSplitSmall)

/-- **The conclusion of the Claim `eq_tdrrm_q_bound` on `ℛ_{-a}`**, from
`codimTwoTdrrmQBound_of_local` and the proved working assumption at `Δ = 1`. -/
theorem codimTwoTdrrmQBoundConclusion_of_local {n : ℕ} :
    CodimTwoTdrrmQBoundConclusionGen.{u} E n :=
  codimTwoTdrrmQBound_of_workingAssumption codimTwoTdrrmQBound_of_local workingAssumptionOne

end RicciFlow.Bamler.Structure
