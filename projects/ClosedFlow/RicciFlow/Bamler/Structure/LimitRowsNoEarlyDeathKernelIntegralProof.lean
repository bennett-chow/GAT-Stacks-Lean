/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowsNoEarlyDeathDensityProof

/-! # Child (b) of `L3-W-V`: `K`-form no early death for kernel integrals

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5515–5519 (death exclusion in the proof of
`Thm_limit_from_static`).

`limitRowsNoEarlyDeathKernelIntegral` proves `LimitRowsNoEarlyDeathKernelIntegralStatement`.
Pick `b > 0` with `τ - b ∈ c.openTimes`, `τ - b > T` and `T - 3b/2 > t(y)`. For `p` in the chart
carrier the worldline of `c(p, τ - b)` is the chart line `c(p, ·)`
(`survivesTo_chart_of_mem_times`), so the proved translation identity
(`thm1560KernelTranslation`, with `Ric = 0`, the kernel identity and the almost-static Ricci
energy, as in `limitRowsAlmostStaticSelfsimilar_noEarlyDeath`) gives
`K(c(p, τ); y(σ)) = K(c(p, τ - b); y(σ - b))`. The function
`(p, s) ↦ K(c(p, τ - b); y(s))` is jointly continuous at `(p₀, T - b)` (joint continuity of the
kernel, `continuousAt_regularPartHeatKernel`, and continuity of worldlines) with positive value
`κ` there (`regularPartHeatKernel_pos`), so it exceeds `κ/2` on `U × (T - b - η, T - b + η)` for an
open `U ∋ p₀`; the integral over `B ⊇ U ∩ B` is then at least `(κ/2) dg_τ(U ∩ B) > 0`
(`riemannianVolumeMeasure_isOpenPosMeasure`). No Fatou argument is needed.

Circularity guard: no use of `K′`, `L3-W`, `L34-W`, `PW-P(′)`, `LR-P′` or their closers.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (b) of `L3-W-V`: `K`-form no early death for kernel integrals** (Bamler III
l.5515–5519). See the module docstring. -/
theorem limitRowsNoEarlyDeathKernelIntegral :
    LimitRowsNoEarlyDeathKernelIntegralStatement.{u} E := by
  intro _ Y Z hlim hA φ R C hZ hI hIn hcompat y T hyT hT0 hsurv c τ hτ hTτ hτ0 B hBo hBne
  set S := thm1560Spacetime R.flow hI hIn hcompat with hSdef
  set ty : ℝ := ((y : R.flow.SpaceTime).time : ℝ) with hty
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hR]; exact h
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hR] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  -- the step `b`
  have hO : c.openTimes ∈ 𝓝 τ := by
    have h := c.openTimes_mem_nhdsWithin τ hτ
    have hIn' : R.times ∈ 𝓝 τ := by rw [hR]; exact Iic_mem_nhds hτ0
    rwa [nhdsWithin_eq_nhds.2 hIn'] at h
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hO
  set b : ℝ := min (ε₀ / 2) (min ((τ - T) / 2) ((T - ty) / 2)) with hbdef
  have hb0 : 0 < b := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hb1 : b ≤ ε₀ / 2 := min_le_left _ _
  have hb2 : b ≤ (τ - T) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hb3 : b ≤ (T - ty) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hτb : τ - b ∈ c.openTimes := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show τ - b - τ = -b by ring, abs_neg, abs_of_pos hb0]
    linarith)
  -- the chart points `c(p, τ - b)` survive along their chart lines
  let xp : c.Carrier → R.flow.regularPart := fun p => c.toRegularPartChart (p, ⟨τ - b, hτb⟩)
  have hxpS : ∀ p, ∀ s (hs : s ∈ c.openTimes),
      S.SurvivesTo (xp p) s (c.toRegularPartChart (p, ⟨s, hs⟩)) := fun p s hs =>
    RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_chart_of_mem_times (𝓢 := S) ⟨c, rfl⟩ p
      hτb hs
  have hxsurv : ∀ p, Icc (((xp p : R.flow.SpaceTime).time : ℝ))
      (((xp p : R.flow.SpaceTime).time : ℝ) + b) ⊆ S.survivalTimes (xp p) := by
    intro p s hs
    have h1 : τ - b ≤ s := hs.1
    have h2 : s ≤ τ - b + b := hs.2
    exact (hxpS p s (c.ordConnected_openTimes.out hτb hτ ⟨h1, by linarith⟩)).mem_survivalTimes
  have hxpτ : ∀ p, (S.survivalPoint (xp p) (((xp p : R.flow.SpaceTime).time : ℝ) + b) :
      R.flow.SpaceTime) = c.toSpaceTime (p, ⟨τ, hτ.1⟩) := by
    intro p
    have he : ((xp p : R.flow.SpaceTime).time : ℝ) + b = τ := by
      change τ - b + b = τ
      ring
    rw [he, (hxpS p τ hτ).survivalPoint_eq]
    rfl
  -- the translation identity along the chart lines
  have hRic := thm1560RicciFlat_of_glue_star (limitRowSpacetimeGlueAlong (E := E))
    (limitRowRegularStar E)
  have hB := thm1560RicciEnergyVanishes_of_almostStaticSelfsimilar hA
  have hysurv : ∀ s, ty ≤ s → s < T → s ∈ S.survivalTimes y := fun s h1 h2 => hsurv ⟨h1, h2⟩
  have htr : ∀ p, ∀ σ, T - b / 2 ≤ σ → σ < T →
      R.flow.regularPartHeatKernel (c.toSpaceTime (p, ⟨τ, hτ.1⟩))
          (S.survivalPoint y σ : R.flow.SpaceTime) =
        R.flow.regularPartHeatKernel (c.toSpaceTime (p, ⟨τ - b, hτb.1⟩))
          (S.survivalPoint y (σ - b) : R.flow.SpaceTime) := by
    intro p σ h1 h2
    have h := thm1560KernelTranslation hRic thm1560KernelIdentity Y Z hlim hB φ R C hZ hI hIn
      hcompat (xp p) y b σ hb0.le (show τ - b + b < 0 by linarith) (hxsurv p)
      (fun s hs => hysurv s (by linarith [hs.1]) (by linarith [hs.2]))
      (show σ < τ - b by linarith)
    rw [hxpτ p] at h
    exact h
  -- joint continuity and positivity of `(p, s) ↦ K(c(p, τ - b); y(s))` at `(p₀, T - b)`
  obtain ⟨p₀, hp₀⟩ := hBne
  have hTbS : T - b ∈ S.survivalTimes y := hysurv _ (by linarith) (by linarith)
  have hw₀t : (((S.survivalPoint y (T - b) : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) =
      T - b := S.time_survivalPoint hTbS
  have hlt₀ : (((S.survivalPoint y (T - b) : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) <
      (c.toSpaceTime (p₀, ⟨τ - b, hτb.1⟩)).time := by
    rw [hw₀t, RegularChart.toSpaceTime_time]
    change T - b < τ - b
    linarith
  have hK : ContinuousAt
      (fun z : R.flow.SpaceTime × R.flow.SpaceTime => R.flow.regularPartHeatKernel z.1 z.2)
      (c.toSpaceTime (p₀, ⟨τ - b, hτb.1⟩),
        ((S.survivalPoint y (T - b) : R.flow.regularPart) : R.flow.SpaceTime)) := by
    obtain ⟨ψ, hψt, hψr⟩ := (S.survivalPoint y (T - b)).2
    rcases Nat.eq_zero_or_pos ψ.dim with h0 | hpos
    · exact continuousAt_regularPartHeatKernel_of_dim_eq_zero hI hIl ⟨ψ, h0, hψt, hψr⟩ hlt₀
    · exact continuousAt_regularPartHeatKernel hI hIl hpos ⟨ψ, rfl, hψt, hψr⟩ hlt₀
  have hw : S.IsWorldlineOn (S.survivalPoint y) (Icc ty (T - b / 2)) :=
    RicciFlow.Geometry.RicciFlowSpacetime.isWorldlineOn_survivalPoint
      (fun s hs => hysurv s hs.1 (by linarith [hs.2]))
  have hyc : ContinuousAt (fun s => ((S.survivalPoint y s : R.flow.regularPart) :
      R.flow.SpaceTime)) (T - b) :=
    continuous_subtype_val.continuousAt.comp
      (hw.continuousOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))
  have hxc : Continuous fun p : c.Carrier => c.toSpaceTime (p, ⟨τ - b, hτb.1⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hFc : ContinuousAt (fun q : c.Carrier × ℝ => R.flow.regularPartHeatKernel
      (c.toSpaceTime (q.1, ⟨τ - b, hτb.1⟩))
      ((S.survivalPoint y q.2 : R.flow.regularPart) : R.flow.SpaceTime)) (p₀, T - b) := by
    have hpair : ContinuousAt (fun q : c.Carrier × ℝ => (c.toSpaceTime (q.1, ⟨τ - b, hτb.1⟩),
        ((S.survivalPoint y q.2 : R.flow.regularPart) : R.flow.SpaceTime))) (p₀, T - b) :=
      (hxc.comp continuous_fst).continuousAt.prodMk
        (ContinuousAt.comp (x := (p₀, T - b)) (f := Prod.snd)
          (g := fun s => ((S.survivalPoint y s : R.flow.regularPart) : R.flow.SpaceTime))
          hyc continuous_snd.continuousAt)
    have hcomp := ContinuousAt.comp (x := (p₀, T - b))
      (g := fun z : R.flow.SpaceTime × R.flow.SpaceTime => R.flow.regularPartHeatKernel z.1 z.2)
      (f := fun q : c.Carrier × ℝ => (c.toSpaceTime (q.1, ⟨τ - b, hτb.1⟩),
        ((S.survivalPoint y q.2 : R.flow.regularPart) : R.flow.SpaceTime))) hK hpair
    exact hcomp
  have hκ : 0 < R.flow.regularPartHeatKernel (c.toSpaceTime (p₀, ⟨τ - b, hτb.1⟩))
      ((S.survivalPoint y (T - b) : R.flow.regularPart) : R.flow.SpaceTime) :=
    R.regularPartHeatKernel_pos hI hIl (S.survivalPoint y (T - b)).2 hlt₀
  set κ := R.flow.regularPartHeatKernel (c.toSpaceTime (p₀, ⟨τ - b, hτb.1⟩))
      ((S.survivalPoint y (T - b) : R.flow.regularPart) : R.flow.SpaceTime) with hκdef
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    mem_nhds_prod_iff.1 (hFc.eventually (lt_mem_nhds (half_lt_self hκ)))
  obtain ⟨η, hη, hηV⟩ := Metric.mem_nhds_iff.1 hV
  -- the open set `U' = int U ∩ B ∋ p₀` has positive volume
  set U' : Set c.Carrier := interior U ∩ B with hU'def
  have hU'o : IsOpen U' := isOpen_interior.inter hBo
  have hp₀U' : p₀ ∈ U' := ⟨mem_interior_iff_mem_nhds.2 hU, hp₀⟩
  have := borelSpace_borelOf c.Carrier
  have hU'm : MeasurableSet U' := hU'o.measurableSet
  set vol := riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric τ) with hvol
  have hv0 : vol U' ≠ 0 :=
    (riemannianVolumeMeasure_isOpenPosMeasure (c.metric τ)).open_pos U' hU'o ⟨p₀, hp₀U'⟩
  set m₁ : ℝ≥0∞ := min 1 (vol U') with hm₁
  have hm₁0 : m₁ ≠ 0 := (lt_min zero_lt_one (pos_iff_ne_zero.2 hv0)).ne'
  have hm₁t : m₁ ≠ ⊤ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  refine ⟨κ / 2 * m₁.toReal, mul_pos (half_pos hκ) (ENNReal.toReal_pos hm₁0 hm₁t), ?_⟩
  intro δ hδ
  set m : ℝ := min δ (min η b) with hmdef
  have hm0 : 0 < m := lt_min hδ (lt_min hη hb0)
  have hm1 : m ≤ δ := min_le_left _ _
  have hm2 : m ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  set σ : ℝ := T - m / 2 with hσ
  have hσS : σ ∈ S.survivalTimes y := hysurv σ (by linarith) (by linarith)
  refine ⟨σ, ⟨by linarith, by linarith⟩, S.survivalPoint y σ, S.survivesTo_survivalPoint hσS, ?_⟩
  -- the pointwise lower bound on `U'`
  have hpt : ∀ p ∈ U', ENNReal.ofReal (κ / 2) ≤ ENNReal.ofReal
      (R.flow.regularPartHeatKernel (c.toSpaceTime (p, ⟨τ, hτ.1⟩))
        ((S.survivalPoint y σ : R.flow.regularPart) : R.flow.SpaceTime)) := by
    intro p hp
    refine ENNReal.ofReal_le_ofReal (le_of_lt ?_)
    rw [htr p σ (by linarith) (by linarith)]
    have hσV : σ - b ∈ V := hηV (by
      rw [Metric.mem_ball, Real.dist_eq, show σ - b - (T - b) = -(m / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith)
    have h := hUV (Set.mk_mem_prod (interior_subset hp.1) hσV)
    exact h
  calc ENNReal.ofReal (κ / 2 * m₁.toReal)
      = ENNReal.ofReal (κ / 2) * m₁ := by
        rw [ENNReal.ofReal_mul (half_pos hκ).le, ENNReal.ofReal_toReal hm₁t]
    _ ≤ ENNReal.ofReal (κ / 2) * vol U' := by gcongr; exact min_le_right _ _
    _ = ∫⁻ _ in U', ENNReal.ofReal (κ / 2) ∂vol := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ p in U', ENNReal.ofReal
          (R.flow.regularPartHeatKernel (c.toSpaceTime (p, ⟨τ, hτ.1⟩))
            ((S.survivalPoint y σ : R.flow.regularPart) : R.flow.SpaceTime)) ∂vol :=
        setLIntegral_mono' hU'm hpt
    _ ≤ _ := lintegral_mono_set inter_subset_right

/-- **`L3-W-V` over child (a) alone** (child (b) proved above). -/
theorem limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity_of_reproductionLower
    (ha : LimitRowStarDensityReproductionLowerStatement.{u}) :
    LimitRowsAlmostStaticSelfsimilarNoEarlyDeathDensityStatement.{u} E :=
  limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity_of_children ha
    limitRowsNoEarlyDeathKernelIntegral

end RicciFlow.Bamler.Structure
