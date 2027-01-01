/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSubseqBandFloor

/-! # 3b′-S′ over the selection inside the band sequence, b1″ and b2″

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Lem_tdrrm` (a), (g) (l.4741–4760), the
Claim `eq_tdrrm_q_bound` (l.5802–5829) and l.5831–5834. Source note:
the project notes
`the project notes`, items 2a and 4.

`weakBckwdsDevCaptureStaticPersistence'_of_subseq` proves the frozen, unchanged 3b′-S′
(`WeakBckwdsDevCaptureStaticPersistenceStatement'`, `WeakBckwdsDevSurvivalFloorExitPosQ.lean`)
over the kernel identity, b1″ and b2″. It is the proof of
`weakBckwdsDevCaptureStaticPersistence'_of_children` with one change in the floor along the
worldline: `r̃` is selected inside the tail `m ↦ κ (m + M)` of the index sequence of the band
family of `y₀` (`thm1560_exists_slabWindowRadius_subseq`), the band family is restricted to the
selection sequence `ψ`, b2″ carries it along `ψ` to every `x(σ)`, and b1″ reads `r̃` along `ψ`.
No family transfer between unrelated subsequences (b1-ii) is needed.

`weakBckwdsDevCaptureStaticPersistence'_of_rowFloor'_drift'` is the same over the kernel
identity, b1-i′, Along and Drift′.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, `SurvivalFloorExit*`, `CodimTwoWorldlineEndpointRadiusFloor*`, the
static-limit times clause, the all-band-point b1-i, b1-ii nor `Thm1560SlabRadiusCompareAway*`
is a binder here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **3b′-S′ over the kernel identity, b1″ and b2″.** As
`weakBckwdsDevCaptureStaticPersistence'_of_children`; the floor along the worldline of `y₀` comes
from `r̃` selected inside the band sequence of `y₀`, b2″ along that sequence and b1″. -/
theorem weakBckwdsDevCaptureStaticPersistence'_of_subseq
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hb1 : WeakBckwdsDevSliceRadiusFloorPosQStatement''.{u} E)
    (hb2 : WeakBckwdsDevRadialBandInvariantStatement''.{u} E) :
    WeakBckwdsDevCaptureStaticPersistenceStatement'.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat y₀ hy₀
    hy₀t q₀ G hq₀ hband t₂ ht₂
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows h L hξ hD i).tolerance) atTop (𝓝 0) :=
    (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hreg : y₀ ∈ R.flow.regularPart :=
    limitRowStar_subset_regularPart hlim.2.1 hS hI hIn hcompat hy₀
  have hRt : R.times = Iic 0 := hlim.2.1
  have hI' : R.times.OrdConnected := by
    rw [hRt]
    exact ordConnected_Iic
  have hIn' : R.times.Nontrivial := by
    rw [hRt]
    exact ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num⟩
  have hcompat' : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart :=
    RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
      (transitionsTimeIndependent_of_isHConcentrated
        RicciFlow.Analysis.Heat.localInitialRegularity
        (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated)
  set 𝓢 := R.flow.regularPartSpacetime hI' hIn' hcompat'
  set x : R.flow.regularPart := ⟨y₀, hreg⟩
  have hxt : ((x : R.flow.SpaceTime).time : ℝ) ∈ Icc (-2 : ℝ) (-1) := hy₀t
  -- the floor along the worldline, from (i), b1″ and b2″
  have hfl : ∀ t₃ : ℝ, t₃ ∈ Ioo (-1 : ℝ) 0 → ∃ (κ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞),
      Thm1560IsSlabWindowRadius (weakBckwdsDevSlabRows h L hξ hD) φ R C κ Rad ∧
      ∃ r : ℝ, 0 < r ∧ ∀ σ ∈ Icc ((x : R.flow.SpaceTime).time : ℝ) t₃,
        σ ∈ 𝓢.survivalTimes x → ENNReal.ofReal r ≤ Rad (𝓢.survivalPoint x σ).val := by
    intro t₃ ht₃
    obtain ⟨κ, s, p, hκ, hconv, hbev⟩ := hband
    have hadd : StrictMono (fun m : ℕ => m + M) := fun a b hab => Nat.add_lt_add_right hab M
    obtain ⟨ρ, hρ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius_subseq htol hlim (hκ.comp hadd)
    have hρM : StrictMono (fun m => ρ m + M) := hadd.comp hρ
    have hconvψ : LimitRowPointsConvergeWithin C ((fun m => κ (m + M)) ∘ ρ)
        (fun m => s (ρ m + M)) (fun m => p (ρ m + M)) x.val := hconv.comp hρM
    have hbandψ : LimitRowBandAlong (weakBckwdsDevSlabRows h L hξ hD) φ
        ((fun m => κ (m + M)) ∘ ρ) (fun j => y (L.subsequence (ξ j))) (fun m => s (ρ m + M))
        (fun m => p (ρ m + M)) q₀ G := hρM.tendsto_atTop.eventually hbev
    have hψM : ∀ m, M ≤ ((fun m => κ (m + M)) ∘ ρ) m := fun m =>
      le_trans (Nat.le_add_left M (ρ m)) (hκ.id_le _)
    obtain ⟨G', hG'⟩ := hb2 n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI'
      hIn' hcompat' x hxt _ hRad.1 hψM _ _ hconvψ q₀ G hq₀ hbandψ t₃ ht₃.2
    obtain ⟨ρ₀, hρ₀, hρfl⟩ := hb1 n hdim h2n Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS _
      Rad hRad (q₀ / 2) G' t₃ (half_pos hq₀) ht₃.2
    refine ⟨_, Rad, hRad, ρ₀, hρ₀, fun σ hσ hσS => ?_⟩
    have htime : (((𝓢.survivalPoint x σ).val.time : ℝ)) = σ := by
      have h1 := 𝓢.time_survivalPoint hσS
      rwa [regularPartSpacetime_time] at h1
    refine hρfl _ (𝓢.survivalPoint x σ).2 ?_ _ _ (hG' σ hσ hσS).1 (hG' σ hσ hσS).2
    rw [htime]
    exact ⟨by linarith [hσ.1, hxt.1], hσ.2⟩
  -- forward survival of `x`
  have hsurv : ∀ t₃ : ℝ, t₃ ∈ Ioo (-1 : ℝ) 0 → t₃ ∈ 𝓢.survivalTimes x := by
    intro t₃ ht₃
    have hB := weakBckwdsDevSurvival_ricciEnergyVanishes h L hξ hD
    have ht : ((x : R.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes x := by
      have h0 := 𝓢.time_mem_survivalTimes x
      rwa [regularPartSpacetime_time] at h0
    refine mem_of_no_first_exit ht
      (fun σ hσ hσ0 => survivalTimes_mem_nhds_of_mem hσ
        (by rw [hlim.2.1]; exact Iic_mem_nhds hσ0)) (by linarith [hxt.2, ht₃.1]) ht₃.2 ?_
    intro T hxT hT0 hIco hTS
    obtain ⟨κ, Rad, hRad, r, hr, hfloor⟩ :=
      hfl (max t₃ T) ⟨lt_max_of_lt_left ht₃.1, max_lt ht₃.2 hT0⟩
    set η : ℝ := min (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ)) / 2 with hηdef
    have hη0 : 0 < η := by
      have : 0 < min (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ)) :=
        lt_min (by positivity) (by linarith)
      positivity
    have hη2 : η < r ^ 2 := by
      have := min_le_left (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ))
      have : 0 < r ^ 2 := by positivity
      linarith
    have hη3 : η < T - ((x : R.flow.SpaceTime).time : ℝ) := by
      have := min_le_right (r ^ 2) (T - ((x : R.flow.SpaceTime).time : ℝ))
      linarith
    have hσI : T - η ∈ Ico ((x : R.flow.SpaceTime).time : ℝ) T := ⟨by linarith, by linarith⟩
    have hσS : T - η ∈ 𝓢.survivalTimes x := hIco hσI
    have hσR : ENNReal.ofReal r ≤ Rad (𝓢.survivalPoint x (T - η)).val :=
      hfloor (T - η) ⟨hσI.1, le_max_of_le_right hσI.2.le⟩ hσS
    set w := 𝓢.survivalPoint x (T - η)
    have hwt : ((w : R.flow.SpaceTime).time : ℝ) = T - η := by
      have h1 := 𝓢.time_survivalPoint hσS
      rwa [regularPartSpacetime_time] at h1
    have hIcow : Ico ((w : R.flow.SpaceTime).time : ℝ) T ⊆ 𝓢.survivalTimes w := by
      intro s hs
      obtain ⟨v, hv⟩ := hIco ⟨by linarith [hs.1, hσI.1], hs.2⟩
      exact (survivesTo_survivalPoint_of_survivesTo hσS hv).mem_survivalTimes
    have hTSw : T ∉ 𝓢.survivalTimes w := fun h1 => hTS (thm1560_survivalTimes_subset hσS h1)
    have hvan : ∀ x'' : R.flow.SpaceTime, T < (x''.time : ℝ) → (x''.time : ℝ) < 0 →
        (thm1560Spacetime R.flow hI' hIn' hcompat').SupTendstoZero {x} T
          (fun v => R.flow.regularPartHeatKernel x'' v) := by
      intro x'' hx''1 hx''2
      have hDth := thm1560SlabRadiusDeath Y (weakBckwdsDevSlabRows h L hξ hD) htol φ R C hlim
        hI' hIn' hcompat' κ Rad hRad w r T hr hσR (by rw [hwt]; exact hσI.2) hT0
        (by rw [hwt]; linarith) hIcow hTSw x'' hx''1 hx''2
      intro ε' hε'
      obtain ⟨δ', hδ', hh⟩ := hDth ε' hε'
      refine ⟨δ', hδ', fun s hsT v hv u hu => ?_⟩
      rw [mem_singleton_iff] at hv
      subst hv
      exact hh s hsT w (mem_singleton w) u (survivesTo_survivalPoint_of_survivesTo hσS hu)
    exact thm1560NoEarlyDeath_of_translation thm1560KernelTranslation
      (thm1560RicciFlat_of_glueCore limitRowGlueMapsCoreTendsto') hK Y
      (weakBckwdsDevSlabRows h L hξ hD) htol hB φ R C hlim hI' hIn' hcompat' x T hxT hT0 hIco
      hvan
  -- the forward chart
  have hchart : ∃ (c : R.flow.RegularChart) (q : c.Carrier) (t₁ : ℝ)
      (hy : (y₀.time : ℝ) ∈ c.times),
      t₁ < y₀.time ∧ Icc t₁ t₂ ⊆ interior c.times ∧ y₀ = c.toSpaceTime (q, ⟨y₀.time, hy⟩) := by
    set t₂' : ℝ := t₂ / 2 with ht₂'
    have ht₂'m : t₂' ∈ Ioo (-1 : ℝ) 0 :=
      ⟨by linarith [ht₂.1, ht₂'], by linarith [ht₂.2, ht₂']⟩
    have hsv : t₂' ∈ 𝓢.survivalTimes x := hsurv t₂' ht₂'m
    obtain ⟨c, hcn, hyr⟩ := id hreg
    obtain ⟨⟨q, s₀⟩, hp⟩ : ∃ p : c.Carrier × c.openTimes, c.toRegularPartChart p = x :=
      c.mem_range_toRegularPartChart (x := x) hcn hyr
    have hpt : (s₀ : ℝ) = (y₀.time : ℝ) :=
      congrArg (fun z : R.flow.regularPart => ((z : R.flow.SpaceTime).time : ℝ)) hp
    have ht0 : (y₀.time : ℝ) < 0 := by linarith [hy₀t.2]
    have hon : c.openTimes ∈ 𝓝 (s₀ : ℝ) := by
      have h0 := c.openTimes_mem_nhdsWithin _ s₀.2
      have hRn : R.times ∈ 𝓝 (s₀ : ℝ) :=
        mem_of_superset (Iic_mem_nhds (by rw [hpt]; exact ht0)) fun r hr => by
          rw [hRt]
          exact hr
      rwa [nhdsWithin_eq_nhds.2 hRn] at h0
    obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.1 hon
    have hwin : Ioo ((s₀ : ℝ) - ε₀) ((s₀ : ℝ) + ε₀) ⊆ c.openTimes := by
      rw [← Real.ball_eq_Ioo]
      exact hball₀
    let g : c.Carrier → 𝓢.slice (s₀ : ℝ) := fun w =>
      ⟨c.toRegularPartChart (w, s₀), rfl⟩
    have hg : Continuous g :=
      (c.toRegularPartChart.continuous.comp (Continuous.prodMk_left s₀)).subtype_mk _
    have hO := RicciFlowSpacetime.isOpen_setOf_mem_survivalTimes (𝓢 := 𝓢) (s₀ : ℝ) t₂'
    have hgq : g q ∈ {w : 𝓢.slice (s₀ : ℝ) | t₂' ∈ 𝓢.survivalTimes w} := by
      exact (congrArg (fun z : R.flow.regularPart => t₂' ∈ 𝓢.survivalTimes z) hp).mpr hsv
    have hpre : g ⁻¹' {w : 𝓢.slice (s₀ : ℝ) | t₂' ∈ 𝓢.survivalTimes w} ∈ 𝓝 q :=
      (hO.preimage hg).mem_nhds hgq
    have : LocallyCompactSpace c.Carrier :=
      ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
    obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds q
    obtain ⟨ρ, hρ, hballρ⟩ :=
      exists_riemannianBallOf_subset_of_mem_nhds (c.metric (s₀ : ℝ)) q (inter_mem hpre hKn)
    have hcK : IsCompact (closure (riemannianBallOf (c.metric (s₀ : ℝ)) q ρ)) :=
      hKc.of_isClosed_subset isClosed_closure
        (closure_minimal (hballρ.trans inter_subset_right) hKc.isClosed)
    have hx' : c.toRegularPartChart (q, ⟨(s₀ : ℝ), s₀.2⟩) = x := hp
    have hOU := RegularChart.isOpenUnscathed_toRegularPartChart hI' hIn' hcompat' c q s₀.2
      (half_pos hρ) hε₀ hε₀ (by rwa [show 2 * (ρ / 2) = ρ by ring]) hwin
    have hcap := RegularChart.sliceBall_subset_image_riemannianBallOf hI' hIn' hcompat' c q
      s₀.2 hρ hcK
    rw [hx'] at hOU hcap
    have htx : 𝓢.time x = (s₀ : ℝ) := hpt.symm
    have hU : 𝓢.IsUnscathed x (ρ / 4) (ε₀ / 2) (t₂' - 𝓢.time x) := by
      refine ⟨hOU.1 (ρ / 4) (by linarith), fun z hz s hs => ?_⟩
      have hz2 : z ∈ 𝓢.sliceBall x (ρ / 2) :=
        RicciFlowSpacetime.sliceBall_mono (𝓢 := 𝓢) x (by linarith) hz
      have hnear := hOU.2 z hz2
      obtain ⟨w, hw, hwz⟩ := hcap hz2
      have hfar : t₂' ∈ 𝓢.survivalTimes z := by
        have h1 := (hballρ hw).1
        change t₂' ∈ 𝓢.survivalTimes (c.toRegularPartChart (w, s₀)) at h1
        rw [← hwz]
        exact h1
      have hzt : 𝓢.time z = 𝓢.time x := hz.1
      have hself : 𝓢.time z ∈ 𝓢.survivalTimes z := 𝓢.time_mem_survivalTimes z
      obtain ⟨⟨hs1, hs2⟩, hsI⟩ := hs
      rcases le_or_gt s (𝓢.time x) with hsx | hsx
      · refine hnear ⟨⟨?_, ?_⟩, hsI⟩
        · change 𝓢.time x - ε₀ < s
          linarith
        · change s < 𝓢.time x + ε₀
          linarith
      · exact (RicciFlowSpacetime.ordConnected_survivalTimes (𝓢 := 𝓢) z).out hself hfar
          ⟨by rw [hzt]; exact hsx.le, by linarith⟩
    obtain ⟨c₂, w₂, hc₂⟩ := RegularChart.exists_isChartOver_of_isUnscathed hI' hIn' hcompat' x
      (by linarith : (0 : ℝ) < ρ / 4) (by linarith : (0 : ℝ) ≤ ε₀ / 2)
      (by rw [htx, hpt]; linarith [ht₂.1, hy₀t.2, ht₂'] : (0 : ℝ) ≤ t₂' - 𝓢.time x) hU
    have hsub : Ioo ((y₀.time : ℝ) - ε₀ / 2) t₂' ⊆ c₂.times := by
      intro s hs
      refine hc₂.window ⟨⟨hs.1, ?_⟩, ?_⟩
      · change s < 𝓢.time x + (t₂' - 𝓢.time x)
        linarith [hs.2]
      · rw [hRt]
        exact mem_Iic.2 (by linarith [hs.2, ht₂'m.2])
    refine ⟨c₂, w₂, (y₀.time : ℝ) - ε₀ / 4, hc₂.time_mem, by linarith, ?_, hc₂.apply_eq.symm⟩
    intro s hs
    exact (isOpen_Ioo.subset_interior_iff.2 hsub)
      ⟨by linarith [hs.1], by linarith [hs.2, ht₂.2, ht₂']⟩
  -- the chart points in `ℛ*`
  obtain ⟨c, q, t₁, hy, ht₁, hint, hyeq⟩ := hchart
  have hint' : Icc (max t₁ (-5 / 2)) t₂ ⊆ interior c.times :=
    (Icc_subset_Icc (le_max_left _ _) le_rfl).trans hint
  refine ⟨c, q, max t₁ (-5 / 2), hy, max_lt ht₁ (by linarith [hy₀t.1]), hint', hyeq,
    fun q' s hs hsI => ?_⟩
  exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
    (c.isRegularPoint (q', ⟨s, hs⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (hint' hsI))))
    (show s ∈ Ioo (-3 : ℝ) 0 from
      ⟨by linarith [hsI.1, le_max_right t₁ (-5 / 2 : ℝ)], by linarith [hsI.2, ht₂.2]⟩)

/-- **3b′-S′ over the kernel identity, b1-i′, Along and Drift′.** b1″ is
`weakBckwdsDevSliceRadiusFloorPosQ''_of_children`; b2″ is
`weakBckwdsDevRadialBandInvariant''_of_children` over b2-i′ (from the proved continuity and
Drift′) and the family survivor (from the proved time normalization). -/
theorem weakBckwdsDevCaptureStaticPersistence'_of_rowFloor'_drift'
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hrow : WeakBckwdsDevRowRadialRadiusFloorStatement'.{u} E)
    (halong : Thm1560SlabRadiusAlongSelectionStatement.{u} E)
    (hdrift : WeakBckwdsDevRowRadialDriftStatement'.{u} E) :
    WeakBckwdsDevCaptureStaticPersistenceStatement'.{u} E :=
  weakBckwdsDevCaptureStaticPersistence'_of_subseq hK
    (weakBckwdsDevSliceRadiusFloorPosQ''_of_children hrow halong)
    (weakBckwdsDevRadialBandInvariant''_of_children
      (weakBckwdsDevRowRadialTransport'_of_children weakBckwdsDevRowRadialContinuity hdrift)
      (limitRowBandFamilySurvivor_of_timeNormalize limitRowFamilyTimeNormalize))

end RicciFlow.Bamler.Structure
