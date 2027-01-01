/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreForwardSurvivalChildren
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftForward
import RicciFlow.Bamler.MetricFlow.RegularSpacetimeTimeRestriction

/-! # The survivor transport, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21: (b) `ψ_k^* ∂_t → ∂_t`, (c) convergence within `C` of regular points).

`limitRowSurvivorTransport` proves `LimitRowSurvivorTransportStatement`
(`CentredLimitCentreForwardSurvivalChildren.lean`). The survival worldline in the regular part
of `R|J` is a worldline `Γ` of the regular part of `R` (`survivesTo_restrictRegularPart_iff`).
Every `Γ(s)`, `s ∈ [t₀, t₁]`, has `s < 0` (`J ⊆ Iic 0`), so it is regular with a chart `c`
whose times are a neighbourhood of `s`; by uniqueness of worldlines (`IsWorldlineOn.eqOn`) `Γ`
follows `c` near `s`, and there the proved forward and backward transports
(`limitRowWorldlineForwardTransport`, `limitRowWorldlineTransport_of_children`) make the
convergence of the row points at times `τ` locally constant in `τ`. The interval `[t₀, t₁]` is
connected (`isPreconnected_prop_of_locally_iff`).

`centredLimitCentreForwardSurvival_of_deathDensity` closes the frozen
`CentredLimitCentreForwardSurvivalStatement` over the single open binder
`CentredLimitForwardDeathDensityStatement` (P1's child (ii), another worker's node).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The survivor transport** (see the module docstring). -/
theorem limitRowSurvivorTransport : LimitRowSurvivorTransportStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ κ hκ x a b t₀ t₁ hab hJ hcompat x' zz hshift ht01 hconv hsurv
  classical
  have hR : R.times = Iic 0 := hZ.2.1
  have hconc := (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
  have hcR : ∀ c d : R.flow.RegularChart, c.toRegularPartChart.Compatible d.toRegularPartChart :=
    MetricFlow.RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (MetricFlow.transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity hconc)
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIn : R.times.Nontrivial := by
    rw [hR]
    exact ⟨-1, show (-1 : ℝ) ≤ 0 by norm_num, 0, show (0 : ℝ) ≤ 0 from le_rfl, by norm_num⟩
  have hopen : IsOpen (Subtype.val ⁻¹' Ioo a b : Set R.times) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hleft : ∀ t : Ioo a b, MetricFlow.IsLeftAccumulationTime (Ioo a b) t := by
    intro t
    have h1 : a < t := t.2.1
    have h2 : (t : ℝ) < b := t.2.2
    refine MetricFlow.isLeftAccumulationTime_of_ordConnected ordConnected_Ioo t
      ⟨⟨(a + t) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
    exact show (a + t) / 2 < (t : ℝ) by linarith
  set e := MetricFlow.restrictRegularPartHomeomorph hJ ordConnected_Ioo hopen hleft with he
  have hS := (MetricFlow.survivesTo_restrictRegularPart_iff hJ ordConnected_Ioo hopen hleft hI
    hIn (Ioo_nontrivial_of_lt hab) hcR hcompat x' zz t₁).mp hsurv
  set S := R.flow.regularPartSpacetime hI hIn hcR with hSdef
  obtain ⟨Γ, hΓ, hΓ0, hΓ1⟩ := hS
  have htx : S.time (e x').val = t₀ := centredLimitPointsConverge_time hconv
  rw [htx, uIcc_of_le ht01] at hΓ
  rw [htx] at hΓ0
  have ht1 : t₁ < 0 := by
    have h2 : S.time (Γ t₁) = t₁ := hΓ.time_eq ⟨ht01, le_rfl⟩
    rw [hΓ1] at h2
    have h3 := (e zz).2
    change (((e zz).1.1.time : ℝ)) ∈ Ioo a b at h3
    change (((e zz).1.1.time : ℝ)) = t₁ at h2
    rw [h2] at h3
    linarith [h3.2, le_zero_of_Ioo_subset_Iic hab (hR ▸ hJ)]
  let P : ℝ → Prop := fun τ =>
    CentredLimitPointsConverge C κ (fun _ => τ) x ((Γ τ : R.flow.regularPart) : R.flow.SpaceTime)
  have hP0 : P t₀ := by
    change CentredLimitPointsConverge C κ (fun _ => t₀) x
      ((Γ t₀ : R.flow.regularPart) : R.flow.SpaceTime)
    rw [hΓ0]
    exact hconv
  have hbwd : LimitRowWorldlineTransportStatement.{u} E :=
    limitRowWorldlineTransport_of_children limitRowImageWorldlineClose
  have hloc : ∀ s ∈ Icc t₀ t₁, ∃ U ∈ 𝓝 s, ∀ τ ∈ U ∩ Icc t₀ t₁, (P s ↔ P τ) := by
    intro s hs
    have hs0 : s < 0 := lt_of_le_of_lt hs.2 ht1
    have hts : (((Γ s : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = s := hΓ.time_eq hs
    obtain ⟨c, hcn, ⟨⟨y, s'⟩, hys⟩⟩ := (Γ s).2
    have hs' : (s' : ℝ) = s := by
      have h := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hys
      simp only [RegularChart.toSpaceTime_time] at h
      exact h.trans hts
    have hnw : 𝓝[R.times] s = 𝓝 s :=
      nhdsWithin_eq_nhds.2 (by rw [hR]; exact Iic_mem_nhds hs0)
    rw [hts, hnw] at hcn
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hcn
    rw [Real.ball_eq_Ioo] at hball
    set V := Ioo (s - ε) (s + ε) with hVdef
    have hVint : V ⊆ interior c.times := interior_maximal hball isOpen_Ioo
    have hVo : ∀ r ∈ V, r ∈ c.openTimes := fun r hr =>
      ⟨hball hr, mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hr) hball)⟩
    set T' := Icc t₀ t₁ ∩ Icc (s - ε / 2) (s + ε / 2) with hT'
    have hT'V : T' ⊆ V := fun r hr => ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩
    let G : ℝ → R.flow.regularPart := fun r =>
      if hr : r ∈ c.openTimes then c.toRegularPartChart (y, ⟨r, hr⟩) else Γ s
    have hG : S.IsWorldlineOn G T' := by
      intro r _
      refine ⟨c.toRegularPartChart, ⟨c, rfl⟩, y, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r' hr'
      have h1 : r' ∈ c.openTimes := hVo r' (hT'V hr')
      exact ⟨h1, by simp only [G, dite_eq_left h1]⟩
    have hsT : s ∈ T' := ⟨hs, by linarith, by linarith⟩
    have hsV : s ∈ c.openTimes := hVo s (hT'V hsT)
    have hGs : Γ s = G s := by
      apply Subtype.ext
      simp only [G, dite_eq_left hsV]
      rw [← hys]
      change c.toSpaceTime (y, s') = c.toSpaceTime (y, inclusion c.openTimes_subset ⟨s, hsV⟩)
      congr 2
      exact Subtype.ext hs'
    have hEq := (hΓ.mono inter_subset_left).eqOn
      ((ordConnected_Icc.inter ordConnected_Icc).isPreconnected) hG hsT hGs
    have hval : ∀ τ (hτ : τ ∈ T'), ((Γ τ : R.flow.regularPart) : R.flow.SpaceTime) =
        c.toSpaceTime (y, ⟨τ, hball (hT'V hτ)⟩) := by
      intro τ hτ
      rw [hEq hτ]
      simp only [G, dite_eq_left (hVo τ (hT'V hτ))]
      rfl
    have hpair : ∀ τ₁ (h₁ : τ₁ ∈ T') τ₂ (h₂ : τ₂ ∈ T'), τ₁ ≤ τ₂ → (P τ₁ ↔ P τ₂) := by
      intro τ₁ h₁ τ₂ h₂ hle
      have hint : Icc τ₁ τ₂ ⊆ interior c.times := fun r hr =>
        hVint ⟨by linarith [(hT'V h₁).1, hr.1], by linarith [(hT'V h₂).2, hr.2]⟩
      have hst : ∀ n, (Z (φ (κ n))).shiftStart ≤ τ₁ := fun n => (hshift n).trans h₁.1.1
      change CentredLimitPointsConverge C κ (fun _ => τ₁) x
          ((Γ τ₁ : R.flow.regularPart) : R.flow.SpaceTime) ↔
        CentredLimitPointsConverge C κ (fun _ => τ₂) x
          ((Γ τ₂ : R.flow.regularPart) : R.flow.SpaceTime)
      rw [hval τ₁ h₁, hval τ₂ h₂]
      exact ⟨limitRowWorldlineForwardTransport Y Z hlim φ R C hZ κ hκ x c y τ₁ τ₂ _ _ hle hint
        hst, hbwd Y Z hlim φ R C hZ κ hκ x c y τ₂ τ₁ _ _ hle hint hst⟩
    refine ⟨Ioo (s - ε / 2) (s + ε / 2), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    rintro τ ⟨hτU, hτ⟩
    have hτT : τ ∈ T' := ⟨hτ, hτU.1.le, hτU.2.le⟩
    rcases le_total s τ with hle | hle
    · exact hpair s hsT τ hτT hle
    · exact (hpair τ hτT s hsT hle).symm
  have hP1 : P t₁ := isPreconnected_prop_of_locally_iff isPreconnected_Icc P hloc
    (left_mem_Icc.2 ht01) (right_mem_Icc.2 ht01) hP0
  change CentredLimitPointsConverge C κ (fun _ => t₁) x
    ((Γ t₁ : R.flow.regularPart) : R.flow.SpaceTime) at hP1
  rw [hΓ1] at hP1
  exact hP1

/-- **The frozen centre forward survival over P1's death child alone**: the survivor transport
is `limitRowSurvivorTransport`. -/
theorem centredLimitCentreForwardSurvival_of_deathDensity
    (hdd : CentredLimitForwardDeathDensityStatement.{u} E) :
    CentredLimitCentreForwardSurvivalStatement.{u} E :=
  centredLimitCentreForwardSurvival_of_children hdd limitRowSurvivorTransport

end RicciFlow.Bamler.Structure
