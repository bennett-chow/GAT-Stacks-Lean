/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioTransport
import RicciFlow.Bamler.Structure.OriginalTransportEntropy

/-! # The entropy floor child of RowRadiusRatio′, at the slice time `-s`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(lines 5810–5812).

`codimTwoTdrrmRatioEntropyFloor` proves `CodimTwoTdrrmRatioEntropyFloorStatementGen E n`
(`CodimTwoTdrrmRowRadiusRatio.lean`) with the uniform budget
`Y' = waitingTransportNashBudget n (Y + 1) 1 2`. This ports the route of
`codimTwoTdrrmRowEntropyFloor_of_transport` (`CodimTwoTdrrmRowEntropyFloorProof.lean`, not
imported), with `-a` replaced by `-s` and the large scale `D = max 1 (max q∞(z) (max A² s))`:
the pole entropy `𝒩_{xᵢ,Tᵢ}(D) ≥ -(Y + 1)` (`eventually_pole_entropy_ge_pos`), the transport
bound `A` (`codimTwoTdrrmRatioTransport`), and Bamler I, Corollary 5.11 with Proposition 5.2
(`pointedNashEntropy_ge_of_transport_and_waiting_time_on_interval`, transport constant
`A / √D ≤ 1`, waiting ratio `s / D ≤ 2`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The entropy floor child of RowRadiusRatio′, proved.** -/
theorem codimTwoTdrrmRatioEntropyFloor {n : ℕ} :
    CodimTwoTdrrmRatioEntropyFloorStatementGen.{u} E n := by
  intro _ hdim Y
  have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨waitingTransportNashBudget (Module.finrank ℝ E) (Y + 1) 1 2, ?_⟩
  intro X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq z hz
  obtain ⟨A, hA⟩ := codimTwoTdrrmRatioTransport hdim Y X htol φ R C hRC s hs σ hσ L hpt z
  set D : ℝ := max 1 (max (q z) (max (A ^ 2) s)) with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := by linarith
  have hqD : q z ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hAD : A ^ 2 ≤ D :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hsD : s ≤ D :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  filter_upwards [hχ.tendsto_atTop.eventually hA,
    CodimTwoBadRowGen.eventually_pole_entropy_ge_pos hδ hss hψ hD0,
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (s + 2 * D),
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ D] with i hAi hNi hw1 hw2
    ρ hρ
  set Z := X (φ (σ (χ i))) with hZ
  have hslab : Icc (splittingStart Z.T Z.tolerance 1) Z.T ⊆ Z.D.carrier := Z.window
  have hwait : splittingStart Z.T Z.tolerance 1 ≤ (Z.T + -s) - 2 * D := by linarith
  have hrT : Z.T + -s ≤ Z.T := by linarith
  have hL : Z.T - (Z.T + -s) ≤ ((2 : ℝ≥0) : ℝ) * D := by
    push_cast
    linarith
  have hρ2 : ρ ^ 2 ≤ D := by
    have h1 : ρ ^ 2 ≤ Real.sqrt (q z) ^ 2 := pow_le_pow_left₀ hρ.1.le hρ.2 2
    rw [Real.sq_sqrt hz.le] at h1
    exact h1.trans hqD
  have h₁ : splittingStart Z.T Z.tolerance 1 ≤ Z.T + -s := by linarith
  have hWD : (riemannianWassersteinOne (Z.S.base.metric (Z.T + -s))
      (conjugateKernelProbability Z.S.base.metric Z.K Z.toLimitRow.heatKernel h₁ hrT le_rfl Z.p)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.toLimitRow.heatKernel h₁ le_rfl hrT
        (L.chart (χ i) z))).toReal ≤ ((1 : ℝ≥0) : ℝ) * Real.sqrt D := by
    have hA' : A ≤ Real.sqrt D := by
      calc A ≤ |A| := le_abs_self A
        _ ≤ Real.sqrt D := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hAD
    push_cast
    linarith [hAi h₁ hrT]
  exact pointedNashEntropy_ge_of_transport_and_waiting_time_on_interval 1 2 Z.S Z.interval
    Z.regular Z.flow Z.kernel hslab hD0 hwait hrT le_rfl hw2 ⟨le_rfl, hrT⟩ hL hρ.1 hρ2 hpos
    Z.p (L.chart (χ i) z) hWD hNi

end RicciFlow.Bamler.Structure
