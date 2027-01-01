/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelLimitConvergenceGenProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftForward
import RicciFlow.Bamler.Structure.CentredBaseKernelChartLocalCaptureProof

/-! # (β-i-b-Gen) The time shift along the worldlines, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`: (b)
`ψ_k^* ∂_t → ∂_t`, (c) convergence within `C` of regular points).

`centredBaseKernelChartTimeShiftGen` proves `CentredBaseKernelChartTimeShiftStatementGen E n`
(`CentredBaseKernelLimitConvergenceGenProof.lean`), with no open child. It is the port of the
proved `n = 4` tree

* `centredBaseKernelChartTimeShift_of_children`
  (`CentredBaseKernelChartTimeShiftChildren.lean:188`),
* `centredBaseKernelChartLocalCapture` (`CentredBaseKernelChartLocalCaptureProof.lean:53`),
* `limitRowWorldlineForwardTransport` (`CentredBaseKernelChartTimeShiftForward.lean:328`).

Every sub-lemma of that tree is already stated over bare `LimitRow` sequences and is reused
unchanged: forward transport `limitRowWorldlineForwardTransport`, backward transport
`limitRowWorldlineTransport_of_children limitRowImageWorldlineClose`, chart times as a
neighbourhood `limitRowChartTimesNhd`, chart capture `centredLimitPointsConverge_chart_capture`
and slice-chart equicontinuity `SliceConvergence.exists_open_edist_chart_lt`. Only the
`CentredPastRows`-level glue is ported: `h.limitRow ↦ h.pastLimitRow`, the tolerance limit
`h.pastLimitRow_tolerance_tendsto`, and `shiftStart → -∞` from
`h.pastLimitRow_shiftStart = -(1/2 + δᵢ⁻¹)`.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ`, all-`Δ` or
`ℛ = ℛ*` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(β-i-b-Gen), proved.** Port of `centredBaseKernelChartTimeShift_of_children` with the
local capture child (`centredBaseKernelChartLocalCapture`) inlined and the forward transport
`limitRowWorldlineForwardTransport`; the chart time is `t`, the shifted time `t + σ`. -/
theorem centredBaseKernelChartTimeShiftGen {n : ℕ} :
    CentredBaseKernelChartTimeShiftStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim κ hκ c t ht ht' Lc K hK κ₁ hκ₁ hid
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hbwd : LimitRowWorldlineTransportStatement.{u} E :=
    limitRowWorldlineTransport_of_children limitRowImageWorldlineClose
  have hfwd : LimitRowWorldlineForwardTransportStatement.{u} E :=
    limitRowWorldlineForwardTransport
  -- the translated slab starts tend to `-∞`
  have hss0 : Tendsto (fun i => (h.pastLimitRow Y hent i).shiftStart) atTop atBot := by
    have hpos : Tendsto δ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h.tol_tendsto, Eventually.of_forall h.tol_pos⟩
    have h2 : Tendsto (fun i => 1 / 2 + (δ i)⁻¹) atTop atTop :=
      tendsto_atTop_add_const_left _ _ hpos.inv_tendsto_nhdsGT_zero
    exact (tendsto_neg_atTop_atBot.comp h2).congr fun i =>
      (h.pastLimitRow_shiftStart Y hent i).symm
  -- local capture (port of `centredBaseKernelChartLocalCapture`)
  have hcap : ∀ x ∈ K, ∀ (c₁ : R.flow.RegularChart) (ht₁ : t ∈ c₁.times) (y₁ : c₁.Carrier),
      (∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ j, xs j ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => t)
            (fun j => Lc.chart (κ (κ₁ (ψ j))) (xs j)) (c₁.toSpaceTime (y₁, ⟨t, ht₁⟩))) →
      ∀ᶠ x' in 𝓝 x, x' ∈ K → ∃ y' : c₁.Carrier,
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ j, xs j ∈ K) →
          Tendsto xs atTop (𝓝 x') →
          CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => t)
            (fun j => Lc.chart (κ (κ₁ (ψ j))) (xs j)) (c₁.toSpaceTime (y', ⟨t, ht₁⟩)) := by
    intro x hx c₁ ht₁ y₁ hcv
    obtain ⟨r, hr, hcap⟩ := centredLimitPointsConverge_chart_capture hlim c₁ y₁ ht₁
    obtain ⟨U, hUo, hxU, hev⟩ := Lc.exists_open_edist_chart_lt x hr
    filter_upwards [hUo.mem_nhds hxU] with x' hx'U hx'K
    obtain ⟨c', ht'', y'', hcv'⟩ := hid x' hx'K
    have h₀ := hcv id strictMono_id (fun _ => x) (fun _ => hx) tendsto_const_nhds
    have h₀' := hcv' id strictMono_id (fun _ => x') (fun _ => hx'K) tendsto_const_nhds
    have hj : Tendsto (fun j => κ (κ₁ (id j))) atTop atTop :=
      (hκ.comp (hκ₁.comp strictMono_id)).tendsto_atTop
    obtain ⟨y', hy'⟩ := hcap _ _ _ _ h₀ h₀' ((hj.eventually hev).mono fun j hj =>
      (riemannianEDistOf_comm _ _ _).le.trans (hj x' hx'U).le)
    refine ⟨y', fun ψ hψ xs hxsK hxs => ?_⟩
    rw [← hy']
    exact hcv' ψ hψ xs hxsK hxs
  -- the good property of a point: a chart with a two-sided window of half-width `η` at `t`
  let Good : ℝ → c.Carrier → Prop := fun η x =>
    ∃ (c' : R.flow.RegularChart) (ht'' : t ∈ c'.times) (y' : c'.Carrier),
      Icc (t - η) (t + η) ⊆ interior c'.times ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ j, xs j ∈ K) →
        Tendsto xs atTop (𝓝 x) →
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => t)
          (fun j => Lc.chart (κ (κ₁ (ψ j))) (xs j)) (c'.toSpaceTime (y', ⟨t, ht''⟩))
  have hmono : ∀ η η' x, η' ≤ η → Good η x → Good η' x := by
    rintro η η' x hle ⟨c', ht'', y', hwin, hcv⟩
    exact ⟨c', ht'', y', (Icc_subset_Icc (by linarith) (by linarith)).trans hwin, hcv⟩
  -- Step 1: local windows
  have hloc : ∀ x ∈ K, ∃ η : ℝ, 0 < η ∧ ∀ᶠ x' in 𝓝 x, x' ∈ K → Good η x' := by
    intro x hx
    obtain ⟨c₁, ht₁, y₁, hcv⟩ := hid x hx
    have hnhd := limitRowChartTimesNhd (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim c₁ t
      ht₁ (by linarith) ⟨y₁⟩
    have hRn : R.times ∈ 𝓝 t := by
      rw [hlim.2.1]
      exact Iic_mem_nhds (by linarith)
    rw [nhdsWithin_eq_nhds.2 hRn] at hnhd
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hnhd))
    refine ⟨ε / 2, half_pos hε, ?_⟩
    filter_upwards [hcap x hx c₁ ht₁ y₁ hcv] with x' hx' hx'K
    obtain ⟨y', hy'⟩ := hx' hx'K
    refine ⟨c₁, ht₁, y', ?_, hy'⟩
    intro τ hτ
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- Step 2: a uniform window by compactness
  choose ηf hηf hU using hloc
  obtain ⟨F, hF⟩ := hK.elim_nhds_subcover' (fun x hx => {x' | x' ∈ K → Good (ηf x hx) x'})
    (fun x hx => hU x hx)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ x ∈ F, ε ≤ ηf x.1 x.2) ∧ ε < -(t + 1 / 2) ∧ ε ∈ Ioi 0 := by
    refine ((Filter.eventually_all_finset F).2 fun x _ => ?_).and
      ((?_ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < -(t + 1 / 2)).and self_mem_nhdsWithin)
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hηf x.1 x.2))
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))
  obtain ⟨η, hηt, hηs, hη⟩ := hev.exists
  have hη0 : 0 < η := hη
  have hgood : ∀ x ∈ K, Good η x := by
    intro x hx
    obtain ⟨x₀, hx₀, hxU⟩ := mem_iUnion₂.1 (hF hx)
    exact hmono _ _ x (hηt x₀ hx₀) (hxU hx)
  -- Step 3: drop the rows whose slab does not contain `t - η`
  have hss := hss0.comp ((hlim.1.comp (hκ.comp hκ₁)).tendsto_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hss.eventually (eventually_le_atBot (t - η)))
  let κ₂ : ℕ → ℕ := fun j => j + N
  have hκ₂ : StrictMono κ₂ := fun _ _ hab => Nat.add_lt_add_right hab N
  refine ⟨κ₂, hκ₂, η, hη0, hηs, ?_⟩
  -- Step 4: transport along the chart worldline in both directions
  intro x hx σ hσ
  obtain ⟨c', ht'c, y', hwin, hcv⟩ := hgood x hx
  have htσ : t + σ ∈ c'.times :=
    interior_subset (hwin ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  refine ⟨c', t + σ, htσ, y', rfl, ?_⟩
  intro ψ hψ xs hxsK hxs
  have h0 := hcv (κ₂ ∘ ψ) (hκ₂.comp hψ) xs hxsK hxs
  have hstart : ∀ j, (h.pastLimitRow Y hent (φ ((κ ∘ ((κ₁ ∘ κ₂) ∘ ψ)) j))).shiftStart ≤ t - η :=
    fun j => hN (ψ j + N) (Nat.le_add_left N (ψ j))
  have hmono' : StrictMono (κ ∘ ((κ₁ ∘ κ₂) ∘ ψ)) := hκ.comp ((hκ₁.comp hκ₂).comp hψ)
  rcases le_total σ 0 with hσ0 | hσ0
  · exact hbwd Y (h.pastLimitRow Y hent) htol φ R C hlim _ hmono' _ c' y' t (t + σ) ht'c htσ
      (by linarith) ((Icc_subset_Icc (by linarith [hσ.1]) (by linarith)).trans hwin)
      (fun j => (hstart j).trans (by linarith [hσ.1])) h0
  · exact hfwd Y (h.pastLimitRow Y hent) htol φ R C hlim _ hmono' _ c' y' t (t + σ) ht'c htσ
      (by linarith) ((Icc_subset_Icc (by linarith) (by linarith [hσ.2])).trans hwin)
      (fun j => (hstart j).trans (by linarith)) h0

/-- **(β-Gen) over the slice identification child alone**, the time shift being proved. -/
theorem centredBaseKernelLimitConvergenceGen_of_sliceIdentification {n : ℕ}
    (ha : CentredBaseKernelChartSliceIdentificationStatementGen.{u} E n) :
    CentredBaseKernelLimitConvergenceStatementGen.{u} E n :=
  centredBaseKernelLimitConvergenceGen_of_open ha centredBaseKernelChartTimeShiftGen

/-- **(α1′-Gen) over (α-Gen) and the slice identification child of (β-Gen).** -/
theorem centredLimitWindowCoordinateGen'_of_sliceIdentification {n : ℕ}
    (hα : CentredPoleChartSubconvergeStatementGen.{u} E n)
    (ha : CentredBaseKernelChartSliceIdentificationStatementGen.{u} E n) :
    CentredLimitWindowCoordinateStatementGen'.{u} E n :=
  centredLimitWindowCoordinateGen'_of_identification hα ha centredBaseKernelChartTimeShiftGen

end RicciFlow.Bamler.Structure
