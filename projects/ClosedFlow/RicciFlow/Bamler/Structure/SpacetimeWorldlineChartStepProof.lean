/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeWorldlineChartDistortionSplit
import RicciFlow.Bamler.Structure.ConvergenceChartSliceExitSplit
import RicciFlow.Bamler.Structure.RegularStarBoxSliceStepRebaseProof

/-! # (Hi-2a-1a) the one-chart step of the worldline distortion

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804
("bounded distortion of distances"). The open child (Hi-2a-1a)
`SpacetimeWorldlineChartStepStatement` (`SpacetimeWorldlineChartDistortionSplit.lean`) is proved:
from the representation `(V, ψ_a, θ_a)` at time `a`, the atlas compatibility of `ψ_a` and `ψ` at
`(θ_a c₀, a)` gives a map `χ` on an open `U ∋ θ_a c₀` that is an isometry of `g'_{ψ_a,a}` and
`g'_{ψ,a}`; on `V' = V ∩ θ_a⁻¹(U)` the map `θ' = χ ∘ θ_a` represents the worldlines in `ψ`, and the
proved Grönwall bound `IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le` in `ψ` from `a` to `b`
multiplies the factor at `a` by `exp(2 n K |b - a|)`.

Main results:
* `spacetimeWorldlineChartStep` : (Hi-2a-1a), hypothesis-free;
* `regularParabolicBallSliceDepth_of_chartStepProof` : (ii-b), hypothesis-free;
* `nashRowLimitCurvatureRadiusFloor'_of_room_exitLink` : B1-iii ⇐ (R-a) + (X-2L).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff

universe u uE

namespace RicciFlow.Bamler.Structure

/-- If `a` lies between `t` and `b`, then `|b - t| = |b - a| + |a - t|`. -/
theorem abs_sub_eq_add_of_mem_uIcc {t a b : ℝ} (hab : a ∈ uIcc t b) :
    |b - t| = |b - a| + |a - t| := by
  rcases mem_uIcc.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ b - t), abs_of_nonneg (by linarith : 0 ≤ b - a),
      abs_of_nonneg (by linarith : 0 ≤ a - t)]
    ring
  · rw [abs_of_nonpos (by linarith : b - t ≤ 0), abs_of_nonpos (by linarith : b - a ≤ 0),
      abs_of_nonpos (by linarith : a - t ≤ 0)]
    ring

/-- **(Hi-2a-1a) One chart step of the worldline distortion bound** (PROVED).

*Proof.* Let `(V, ψ_a, θ_a)` represent the bound at `a`. The point `φ(c₀, t)(a) = ψ_a(θ_a c₀, a)`
equals `ψ(b₀, a)`; the compatibility of `ψ_a` and `ψ` at these chart points gives `χ` on an open
`U ∋ θ_a c₀`, a local diffeomorphism with `χ^* g'_{ψ,a} = g'_{ψ_a,a}` and
`ψ_a(y, a) = ψ(χ y, a)` on `U`. On the open `V' = V ∩ θ_a⁻¹(U)` put `θ' = χ ∘ θ_a`: a local
diffeomorphism, with `φ(c, t)(a) = ψ(θ' c, a)`, hence `φ(c, t)(r) = ψ(θ' c, r)` on `ψ.times`
(`survivalPoint_eq_chart_of_mem_times`). For `r` between `a` and `b`, `ψ(θ' c, r) ∈ P`, so
`|Rm_{g'_{ψ,r}}|(θ' c) ≤ K` and Grönwall gives `g'_{ψ,b} ≤ exp(2 n K |b - a|) g'_{ψ,a}` at
`θ' c`. With the chain rule, the isometry and the bound at `a`, the factors multiply to
`exp(2 n K |b - t|)` since `|b - t| = |b - a| + |a - t|`; `n = dim ψ = dim φ`. -/
theorem spacetimeWorldlineChartStep : SpacetimeWorldlineChartStepStatement.{u} := by
  intro I 𝓜 _ 𝓢 P K hRm φ hφ t ht c₀ W a b hwl hab ψ hψ habψ hmem hRa
  obtain ⟨V, hc₀V, hVW, ψa, hψa, haψa, θa, hθa, hrepa, hbda⟩ := hRa
  have haψ : a ∈ ψ.times := habψ left_mem_uIcc
  have hbψ : b ∈ ψ.times := habψ right_mem_uIcc
  obtain ⟨⟨b₀, ⟨a', ha'⟩⟩, hb₀⟩ := hmem
  have hpa := hrepa c₀ hc₀V a haψa
  have hq : ψ (b₀, ⟨a, haψ⟩) = 𝓢.survivalPoint (φ (c₀, ⟨t, ht⟩)) a := by
    have h1 := 𝓢.time_chart_apply ψ (b₀, ⟨a', ha'⟩)
    rw [hb₀, hpa, RicciFlowSpacetime.time_chart_apply] at h1
    have h2 : (⟨a', ha'⟩ : ψ.times) = ⟨a, haψ⟩ := Subtype.ext h1.symm
    rw [← h2]
    exact hb₀
  obtain ⟨χ, U, J', hU, hθU, -, hJ', -, -, hχ, hisom, hcomm⟩ :=
    𝓢.compatible ψa hψa ψ hψ (θa c₀, ⟨a, haψa⟩) (b₀, ⟨a, haψ⟩) (hpa.symm.trans hq.symm)
  have haJ' : a ∈ J' := mem_of_mem_nhdsWithin (ψa.times_subset haψa) hJ'
  have hθcont : ContinuousOn θa V := hθa.contMDiffOn.continuousOn
  let V' : TopologicalSpace.Opens φ.Carrier :=
    ⟨(V : Set φ.Carrier) ∩ θa ⁻¹' U, hθcont.isOpen_inter_preimage V.isOpen hU⟩
  have hloc : ∀ c ∈ (V' : Set φ.Carrier),
      IsLocalDiffeomorphAt (𝓡 φ.dim) (𝓡 ψ.dim) ∞ (χ ∘ θa) c := fun c hc =>
    IsLocalDiffeomorphAt.comp (K := 𝓡 ψ.dim) (P := ψ.Carrier) (hθa ⟨c, hc.1⟩)
      (hχ ⟨θa c, hc.2⟩)
  have hrep : ∀ c ∈ (V' : Set φ.Carrier), ∀ r (hr : r ∈ ψ.times),
      𝓢.survivalPoint (φ (c, ⟨t, ht⟩)) r = ψ ((χ ∘ θa) c, ⟨r, hr⟩) := fun c hc r hr =>
    RicciFlowSpacetime.survivalPoint_eq_chart_of_mem_times hψ haψ
      ((hrepa c hc.1 a haψa).trans (hcomm (θa c) hc.2 a haψa haψ haJ')) hr
  refine ⟨V', ⟨hc₀V, hθU⟩, fun c hc => hVW hc.1, ψ, hψ, hbψ, χ ∘ θa,
    fun c => hloc c c.2, hrep, ?_⟩
  intro c hc v
  have hcW : c ∈ W := hVW hc.1
  have hdθ : MDifferentiableAt (𝓡 φ.dim) (𝓡 ψa.dim) θa c :=
    (hθa ⟨c, hc.1⟩).mdifferentiableAt (by simp)
  have hdχ : MDifferentiableAt (𝓡 ψa.dim) (𝓡 ψ.dim) χ (θa c) :=
    (hχ ⟨θa c, hc.2⟩).mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply (x := c) hdχ hdθ v]
  set w := mfderiv (𝓡 φ.dim) (𝓡 ψa.dim) θa c v with hw
  have hRmψ : ∀ r ∈ uIcc a b, curvDerivNorm 0 (ψ.metric r) (χ (θa c)) ≤ K := fun r hr =>
    hRm ψ hψ (χ (θa c), ⟨r, habψ hr⟩) (by
      have h := hrep c hc r (habψ hr)
      rw [Function.comp_apply] at h
      rw [← h]
      exact (hwl c hcW r hr).2)
  have hG := ψ.isRicciFlowOn.inner_le_exp_of_curvDerivNorm_le habψ hRmψ
    (mfderiv (𝓡 ψa.dim) (𝓡 ψ.dim) χ (θa c) w)
  rw [hisom a haJ' (θa c) hc.2 w w, finrank_euclideanSpace_fin] at hG
  have hA := hbda c hc.1 v
  have hdim : (ψ.dim : ℝ) = φ.dim := by
    exact_mod_cast (dim_eq_of_isLocalDiffeomorphAt (hloc c hc)).symm
  calc _ ≤ Real.exp (2 * (ψ.dim : ℝ) * K * |b - a|) * (ψa.metric a).inner (θa c) w w := hG
    _ ≤ Real.exp (2 * (ψ.dim : ℝ) * K * |b - a|) *
          (Real.exp (2 * (φ.dim : ℝ) * K * |a - t|) * (φ.metric t).inner c v v) :=
        mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
    _ = Real.exp (2 * (φ.dim : ℝ) * K * |b - t|) * (φ.metric t).inner c v v := by
        rw [← mul_assoc, ← Real.exp_add, abs_sub_eq_add_of_mem_uIcc hab, hdim]
        congr 2
        ring

/-- **(ii-b) `RegularParabolicBallSliceDepthStatement`**, hypothesis-free: J454's
`regularParabolicBallSliceDepth_of_chartStep` with (Hi-2a-1a) proved. -/
theorem regularParabolicBallSliceDepth_of_chartStepProof :
    RegularParabolicBallSliceDepthStatement.{u} :=
  regularParabolicBallSliceDepth_of_chartStep spacetimeWorldlineChartStep

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (R-a) and (X-2L)**: J451's `nashRowLimitCurvatureRadiusFloor'_of_rebase_exitLink`
with (S-1) ⇐ (R-a) (`regularStarBoxSliceStepRebase_of_room`, J440) and (ii-b) proved. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_room_exitLink
    (hroom : RegularStarBoxRebaseRoomStatement.{u})
    (hL : ConvergenceChartSliceExitLinkStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_rebase_exitLink (regularStarBoxSliceStepRebase_of_room hroom)
    hL regularParabolicBallSliceDepth_of_chartStepProof

end RicciFlow.Bamler.Structure
