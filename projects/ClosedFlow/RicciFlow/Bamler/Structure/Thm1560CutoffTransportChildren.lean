/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560CutoffTransportMovingProof
import RicciFlow.Bamler.Structure.PStarSliceVolumeCompactPacking
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Children of the moving worldline/Fubini step of Claim 15.65

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, l.5520–5566). This file proves children of
`thm1560CutoffTransportMoving` (`Thm1560CutoffTransportMovingProof.lean`).

* `thm1560WorldlineCutoffFTC`: `Thm1560WorldlineCutoffFTCStatement` (l.5559–5560, the time
  derivative bound `|∂_𝔱 η_r| ≤ C₀ r⁻²` integrated along a worldline on which `η_r` rises
  from `0` to `1`).
* `thm1560CutoffSupportMovingOpen`: `Thm1560CutoffSupportMovingOpenStatement` (l.5525–5528).
* `thm1560CutoffGraphMeasurable`: `Thm1560CutoffGraphMeasurableStatement`.
* `thm1560SurvivalSliceVolume`: `Thm1560SurvivalSliceVolumeStatement` (l.5530–5541 and
  l.5559–5566: `ν = K dg` on static flow boxes, Bamler II, Theorem 9.12(f)).
* `thm1560CutoffTransportMoving_closed`: `Thm1560CutoffTransportMovingStatement`
  (l.5559–5566) with all four children discharged.

## The FTC along a worldline

`h(t) = f(y(t))` agrees near each survival time `s`, within the survival interval `W`, with the
smooth chart function `w(y', ·)` of `IsSmoothWithGradientTimeBounds`, so `h` is continuous on
`W` and differentiable at interior points with `|h'| ≤ Ct`. Choose `u ∈ W` with `u < inf W + δ`
(so `h(u) = 0`) strictly inside `W`; on `[u, 𝔱(y)]` the FTC gives
`1 = ∫ h' = ∫_{0 < h < 1} h' ≤ Ct |{0 < h < 1}|`, since `h' = 0` at interior extrema of
`h ∈ [0, 1]` (`one_le_mul_measureReal_of_deriv_bound`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure riemannianVolumeMeasure_regular
  riemannianVolumeMeasure_isFiniteMeasureOnCompacts)
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Real analysis -/

/-- **A `[0, 1]`-valued function rising from `0` to `1` with `|h'| ≤ C` spends time at least
`1 / C` strictly between `0` and `1`.** On `[a, b]`, `h` continuous, differentiable inside with
`|h'| ≤ C`, values in `[0, 1]` inside, `h(a) = 0` and `h(b) = 1`:
`1 ≤ C |(a, b) ∩ {0 < h < 1}|`. -/
theorem one_le_mul_measureReal_of_deriv_bound {h : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (hcont : ContinuousOn h (Icc a b)) (hd : ∀ s ∈ Ioo a b, DifferentiableAt ℝ h s)
    (hC : ∀ s ∈ Ioo a b, |deriv h s| ≤ C) (h01 : ∀ s ∈ Ioo a b, h s ∈ Icc (0 : ℝ) 1)
    (ha : h a = 0) (hb : h b = 1) :
    1 ≤ C * volume.real (Ioo a b ∩ h ⁻¹' Ioo 0 1) := by
  set U := Ioo a b ∩ h ⁻¹' Ioo 0 1 with hUdef
  have hUo : IsOpen U :=
    (hcont.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
  have hUsub : U ⊆ Ioo a b := inter_subset_left
  have hint : IntegrableOn (deriv h) (Ioo a b) := by
    refine Integrable.mono' (g := fun _ => C) (integrableOn_const measure_Ioo_lt_top.ne)
      (measurable_deriv h).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]
    exact hC s hs
  have hftc : ∫ s in a..b, deriv h s = h b - h a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont
      (fun s hs => (hd s hs).hasDerivAt)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hint)
  have hzero : ∀ s ∈ Ioo a b, s ∉ U → deriv h s = 0 := by
    intro s hs hsU
    have hnb : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    obtain ⟨h0, h1⟩ := h01 s hs
    by_cases hs0 : h s = 0
    · refine IsLocalMin.deriv_eq_zero ?_
      filter_upwards [hnb] with r hr
      rw [hs0]
      exact (h01 r hr).1
    · have hs1 : h s = 1 := by
        by_contra hne
        exact hsU ⟨hs, lt_of_le_of_ne h0 (Ne.symm hs0), lt_of_le_of_ne h1 hne⟩
      refine IsLocalMax.deriv_eq_zero ?_
      filter_upwards [hnb] with r hr
      rw [hs1]
      exact (h01 r hr).2
  have heq : ∫ s in Ioo a b, deriv h s = ∫ s in U, deriv h s := by
    rw [setIntegral_congr_fun measurableSet_Ioo (g := U.indicator (deriv h)) ?_,
      setIntegral_indicator hUo.measurableSet, inter_eq_right.2 hUsub]
    intro s hs
    by_cases hsU : s ∈ U
    · rw [indicator_of_mem hsU]
    · rw [indicator_of_notMem hsU, hzero s hs hsU]
  calc (1 : ℝ) = h b - h a := by rw [ha, hb]; ring
    _ = ∫ s in a..b, deriv h s := hftc.symm
    _ = ∫ s in Ioo a b, deriv h s := by
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    _ = ∫ s in U, deriv h s := heq
    _ ≤ ‖∫ s in U, deriv h s‖ := Real.le_norm_self _
    _ ≤ C * volume.real U :=
        norm_setIntegral_le_of_norm_le_const ((measure_mono hUsub).trans_lt measure_Ioo_lt_top)
          fun s hs => by rw [Real.norm_eq_abs]; exact hC s (hUsub hs)

/-! ## The FTC along a worldline -/

section Worldline

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜}

/-- **A smooth function along a survival worldline is locally a differentiable function with
`|∂_𝔱| ≤ Ct`**: near each survival time `s` of `y`, within the survival times, `t ↦ f(y(t))`
agrees with `r ↦ w(y', r)` for the chart function `w` of `IsSmoothWithGradientTimeBounds`. -/
theorem exists_local_deriv_bound_survivalPoint {f : 𝓜 → ℝ} {Cx Ct : ℝ}
    (hf : IsSmoothWithGradientTimeBounds 𝓢 f Cx Ct) (y : 𝓜) {s : ℝ}
    (hs : s ∈ 𝓢.survivalTimes y) :
    ∃ g : ℝ → ℝ, DifferentiableAt ℝ g s ∧ |deriv g s| ≤ Ct ∧
      (fun r => f (𝓢.survivalPoint y r)) =ᶠ[𝓝[𝓢.survivalTimes y] s] g := by
  obtain ⟨φ, hφ, y', hy'⟩ := 𝓢.isWorldlineOn_survivalPoint_survivalTimes y s hs
  obtain ⟨hsφ, -⟩ := hy'.self_of_nhdsWithin hs
  obtain ⟨⟨w, W, hW, hw, hwf⟩, -, hdt⟩ := hf φ hφ (y', ⟨s, hsφ⟩)
  have hW' : W ∈ 𝓝 (y', s) := hW
  have hmd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r => w (y', r)) s :=
    (hw.contMDiffAt hW').comp (I' := (𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) (f := fun r : ℝ => (y', r)) s
      (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨fun r => w (y', r),
    mdifferentiableAt_iff_differentiableAt.1 (hmd.mdifferentiableAt (by simp)),
    hdt w W hW hw hwf, ?_⟩
  have hWr : ∀ᶠ r in 𝓝 s, (y', r) ∈ W :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hW'
  filter_upwards [hy', nhdsWithin_le_nhds hWr] with r ⟨hr, hγr⟩ hrW
  rw [hγr]
  exact (hwf (y', ⟨r, hr⟩) hrW).symm

end Worldline

/-- **The FTC along a worldline (`Thm1560WorldlineCutoffFTCStatement`).** -/
theorem thm1560WorldlineCutoffFTC : Thm1560WorldlineCutoffFTCStatement.{u} := by
  intro I 𝓜 _ 𝓢 f Cx Ct hf hf01 y t₁ ht₁ δ hδ hW hzero hy1
  have hTW : 𝓢.time y ∈ 𝓢.survivalTimes y := 𝓢.time_mem_survivalTimes y
  have hWc : (𝓢.survivalTimes y).OrdConnected := 𝓢.ordConnected_survivalTimes y
  have hbdd : BddBelow (𝓢.survivalTimes y) := ⟨t₁, fun t ht => (hW t ht).le⟩
  have hT : sInf (𝓢.survivalTimes y) + δ ≤ 𝓢.time y := by
    by_contra hlt
    have h0 := hzero _ hTW (not_le.1 hlt)
    rw [𝓢.survivalPoint_time, hy1] at h0
    exact one_ne_zero h0
  obtain ⟨t₀, ht₀W, ht₀⟩ := exists_lt_of_csInf_lt ⟨_, hTW⟩
    (lt_add_of_pos_right (sInf (𝓢.survivalTimes y)) hδ)
  set u₀ := (t₀ + (sInf (𝓢.survivalTimes y) + δ)) / 2 with hu₀
  have htu : t₀ < u₀ := by rw [hu₀]; linarith
  have hu₀δ : u₀ < sInf (𝓢.survivalTimes y) + δ := by rw [hu₀]; linarith
  have huT : u₀ < 𝓢.time y := by linarith
  have hsub : Icc t₀ (𝓢.time y) ⊆ 𝓢.survivalTimes y := hWc.out ht₀W hTW
  have hu₀W : u₀ ∈ 𝓢.survivalTimes y := hsub ⟨htu.le, huT.le⟩
  have hsubu : Icc u₀ (𝓢.time y) ⊆ 𝓢.survivalTimes y :=
    (Icc_subset_Icc_left htu.le).trans hsub
  have hint : ∀ s ∈ Ioo u₀ (𝓢.time y), 𝓝[𝓢.survivalTimes y] s = 𝓝 s := by
    intro s hs
    refine nhdsWithin_eq_nhds.2 (mem_of_superset (isOpen_Ioo.mem_nhds ⟨htu.trans hs.1, hs.2⟩) ?_)
    exact Ioo_subset_Icc_self.trans hsub
  have key := one_le_mul_measureReal_of_deriv_bound (h := fun r => f (𝓢.survivalPoint y r))
    (C := Ct) huT ?hcont ?hd ?hC (fun s _ => hf01 _) (hzero u₀ hu₀W hu₀δ)
    (by simp only [𝓢.survivalPoint_time, hy1])
  case hcont =>
    intro s hs
    obtain ⟨g, hg, -, hgeq⟩ := exists_local_deriv_bound_survivalPoint hf y (hsubu hs)
    exact hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      (hgeq.filter_mono (nhdsWithin_mono _ hsubu)) (hgeq.eq_of_nhdsWithin (hsubu hs))
  case hd =>
    intro s hs
    obtain ⟨g, hg, -, hgeq⟩ :=
      exists_local_deriv_bound_survivalPoint hf y (hsubu (Ioo_subset_Icc_self hs))
    rw [hint s hs] at hgeq
    exact hg.congr_of_eventuallyEq hgeq
  case hC =>
    intro s hs
    obtain ⟨g, -, hgC, hgeq⟩ :=
      exists_local_deriv_bound_survivalPoint hf y (hsubu (Ioo_subset_Icc_self hs))
    rw [hint s hs] at hgeq
    rw [hgeq.deriv_eq]
    exact hgC
  have hCt : 0 ≤ Ct := by
    by_contra hneg
    have := measureReal_nonneg (μ := volume)
      (s := Ioo u₀ (𝓢.time y) ∩ (fun r => f (𝓢.survivalPoint y r)) ⁻¹' Ioo 0 1)
    nlinarith
  have hsubS : Ioo u₀ (𝓢.time y) ∩ (fun r => f (𝓢.survivalPoint y r)) ⁻¹' Ioo 0 1 ⊆
      {t : ℝ | t ∈ Icc t₁ (𝓢.time y) ∧ t ∈ 𝓢.survivalTimes y ∧ 0 < f (𝓢.survivalPoint y t) ∧
        f (𝓢.survivalPoint y t) < 1} := by
    rintro s ⟨hs, h0, h1⟩
    have ht₁t₀ : t₁ < t₀ := hW t₀ ht₀W
    exact ⟨⟨by linarith [hs.1], hs.2.le⟩, hsubu (Ioo_subset_Icc_self hs), h0, h1⟩
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (Ct * volume.real
        (Ioo u₀ (𝓢.time y) ∩ (fun r => f (𝓢.survivalPoint y r)) ⁻¹' Ioo 0 1)) :=
        ENNReal.ofReal_le_ofReal key
    _ = ENNReal.ofReal Ct * ENNReal.ofReal (volume.real
        (Ioo u₀ (𝓢.time y) ∩ (fun r => f (𝓢.survivalPoint y r)) ⁻¹' Ioo 0 1)) :=
        ENNReal.ofReal_mul hCt
    _ ≤ _ := by
        gcongr
        rw [measureReal_def]
        exact ENNReal.ofReal_toReal_le.trans (measure_mono hsubS)

/-! ## Continuity -/

section Continuity

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜}

/-- **A function smooth in the charts is continuous** (`IsSmoothWithGradientTimeBounds`): near
each chart point `f ∘ φ` is the continuous chart function `w`, and charts are open
embeddings. -/
theorem IsSmoothWithGradientTimeBounds.continuous {f : 𝓜 → ℝ} {Cx Ct : ℝ}
    (hf : IsSmoothWithGradientTimeBounds 𝓢 f Cx Ct) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨p, hp⟩ := 𝓢.mem_range_chartAt x
  obtain ⟨⟨w, W, hW, hw, hwf⟩, -, -⟩ := hf _ (𝓢.chartAt_mem_atlas x) p
  have hpair : Continuous fun q : (𝓢.chartAt x).Carrier × (𝓢.chartAt x).times =>
      (q.1, (q.2 : ℝ)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hwc : ContinuousAt w (p.1, (p.2 : ℝ)) := (hw.contMDiffAt hW).continuousAt
  have hcomp : ContinuousAt (f ∘ (𝓢.chartAt x).toFun) p := by
    have h1 : ContinuousAt (w ∘ fun q : (𝓢.chartAt x).Carrier × (𝓢.chartAt x).times =>
        (q.1, (q.2 : ℝ))) p :=
      ContinuousAt.comp (g := w) (f := fun q : (𝓢.chartAt x).Carrier × (𝓢.chartAt x).times =>
        (q.1, (q.2 : ℝ))) hwc hpair.continuousAt
    refine h1.congr ?_
    filter_upwards [hpair.continuousAt.preimage_mem_nhds hW] with q hq
    exact hwf q hq
  have h2 := ((𝓢.chartAt x).isOpenEmbedding.continuousAt_iff).1 hcomp
  have hpx : (𝓢.chartAt x).toFun p = x := hp
  rwa [hpx] at h2

end Continuity

/-- **`K(x₀; ·)` is continuous at every regular point before `𝔱(x₀)`** (journal Theorem 9.12(f):
`continuousAt_regularPartHeatKernel` and its zero-dimensional case). -/
theorem thm1560_continuousAt_kernel_regular {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x₀ : F.SpaceTime)
    (y : F.regularPart) (hlt : (((y : F.SpaceTime).time : ℝ)) < x₀.time) :
    ContinuousAt (fun w : F.SpaceTime => F.regularPartHeatKernel x₀ w) (y : F.SpaceTime) := by
  obtain ⟨φ, hφt, hφr⟩ := y.2
  have hpair : ContinuousAt (fun w : F.SpaceTime => (x₀, w)) (y : F.SpaceTime) :=
    continuousAt_const.prodMk continuousAt_id
  rcases Nat.eq_zero_or_pos φ.dim with h0 | hpos
  · exact (continuousAt_regularPartHeatKernel_of_dim_eq_zero hI hIl ⟨φ, h0, hφt, hφr⟩
      hlt).comp hpair
  · exact (continuousAt_regularPartHeatKernel hI hIl hpos ⟨φ, rfl, hφt, hφr⟩ hlt).comp hpair

/-- Every time of `(-∞, 0]` is a limit of earlier times. -/
theorem thm1560_exists_lt_of_Iic {I : Set ℝ} (hI0 : I = Iic 0) :
    ∀ t ∈ I, ∃ s ∈ I, s < t := fun t ht => by
  rw [hI0] at ht ⊢
  exact ⟨t - 1, mem_Iic.2 (by linarith [mem_Iic.1 ht]), by linarith⟩

/-! ## Countable chart packings bound the slice volume -/

section Packing

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]

/-- **Countably many measurable chart pieces with disjoint images in an open slice set have total
volume at most its slice volume.** Each finite subfamily is approximated from inside by compact
pieces (the chart volume measures are inner regular: regular and `σ`-finite), and compact
packings are bounded by `sum_compact_chart_volume_le_sliceVolume_of_isOpen`. -/
theorem tsum_chart_volume_le_sliceVolume_of_isOpen
    (𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜) {t : ℝ} {S : Set 𝓜}
    (hS : IsOpen (((↑) : 𝓢.slice t → 𝓜) ⁻¹' S))
    (φ : ℕ → RicciFlow.Geometry.SpacetimeChart I 𝓜 𝓢.time) (hφ : ∀ n, φ n ∈ 𝓢.atlas)
    (ht : ∀ n, t ∈ (φ n).times) (D : ∀ n, Set (φ n).Carrier)
    (hD : ∀ n, MeasurableSet[borel (φ n).Carrier] (D n))
    (hDS : ∀ n, 𝓢.chartSliceImage (φ n) t (D n) ⊆ S)
    (hdisj : Pairwise fun n m => Disjoint (𝓢.chartSliceImage (φ n) t (D n))
      (𝓢.chartSliceImage (φ m) t (D m))) :
    ∑' n, riemannianVolumeMeasure (𝓡 (φ n).dim) (φ n).Carrier ((φ n).metric t) (D n) ≤
      𝓢.sliceVolume t S := by
  classical
  have hmono : ∀ n {K : Set (φ n).Carrier}, K ⊆ D n →
      𝓢.chartSliceImage (φ n) t K ⊆ 𝓢.chartSliceImage (φ n) t (D n) :=
    fun n K hK x ⟨y, hy, hty, hx⟩ => ⟨y, hK hy, hty, hx⟩
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun n => riemannianVolumeMeasure (𝓡 (φ n).dim) (φ n).Carrier
    ((φ n).metric t) (D n)) N]
  have hreg : ∀ j : Fin N, riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier
      ((φ j).metric t) (D j) = ⨆ K : {K : Set (φ j).Carrier // K ⊆ D j ∧ IsCompact K},
        riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t) K.1 := by
    intro j
    let _ : MeasurableSpace (φ j).Carrier := borel _
    have _ : BorelSpace (φ j).Carrier := ⟨rfl⟩
    have _ := riemannianVolumeMeasure_regular (I := 𝓡 (φ j).dim) ((φ j).metric t)
    have _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 (φ j).dim)
      ((φ j).metric t)
    rw [(hD j).measure_eq_iSup_isCompact
      (riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t))]
    refine le_antisymm (iSup_le fun K => iSup_le fun hK => iSup_le fun hc =>
      le_iSup (fun K' : {K : Set (φ j).Carrier // K ⊆ D j ∧ IsCompact K} =>
        riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t) K'.1)
        ⟨K, hK, hc⟩) (iSup_le fun K => le_iSup_of_le K.1 (le_iSup_of_le K.2.1
          (le_iSup_of_le K.2.2 le_rfl)))
  let ι := ∀ j : Fin N, {K : Set (φ j).Carrier // K ⊆ D j ∧ IsCompact K}
  have hpi : ∀ j : Fin N, (⨆ K : {K : Set (φ j).Carrier // K ⊆ D j ∧ IsCompact K},
      riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t) K.1) =
      ⨆ i : ι, riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t) (i j).1 := by
    intro j
    refine le_antisymm (iSup_le fun K => ?_) (iSup_le fun i =>
      le_iSup (fun K : {K : Set (φ j).Carrier // K ⊆ D j ∧ IsCompact K} =>
        riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t) K.1) (i j))
    let d : ι := fun j' => ⟨∅, empty_subset _, isCompact_empty⟩
    refine le_iSup_of_le (Function.update d j K) ?_
    rw [Function.update_self]
  calc ∑ j : Fin N, riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t) (D j)
      = ∑ j : Fin N, ⨆ i : ι,
          riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t) (i j).1 :=
        Finset.sum_congr rfl fun j _ => (hreg j).trans (hpi j)
    _ = ⨆ i : ι, ∑ j : Fin N,
          riemannianVolumeMeasure (𝓡 (φ j).dim) (φ j).Carrier ((φ j).metric t) (i j).1 :=
        ENNReal.finsetSum_iSup fun i i' => ⟨fun j => ⟨(i j).1 ∪ (i' j).1,
          union_subset (i j).2.1 (i' j).2.1, (i j).2.2.union (i' j).2.2⟩,
          fun j => ⟨measure_mono subset_union_left, measure_mono subset_union_right⟩⟩
    _ ≤ 𝓢.sliceVolume t S := iSup_le fun i =>
        RicciFlow.Geometry.RicciFlowSpacetime.sum_compact_chart_volume_le_sliceVolume_of_isOpen
          𝓢 hS (fun j => φ j) (fun j => hφ j)
          (fun j => ht j) (fun j => (i j).1) (fun j => (i j).2.2)
          (fun j => (hmono j (i j).2.1).trans (hDS j))
          (fun j l hjl => by
            have hjl' : (j : ℕ) ≠ l := fun h => hjl (Fin.ext h)
            exact (hdisj hjl').mono (hmono j (i j).2.1) (hmono l (i l).2.1))

end Packing

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The moving support set is open -/

/-- **The moving support set is open in each slice (`Thm1560CutoffSupportMovingOpenStatement`).**
In `ℛ_t` the time conditions are constant; `x ↦ K(z(t + τ); x)` is continuous on `ℛ_t`
(`t < t + τ`) and `η_r` is continuous. -/
theorem thm1560CutoffSupportMovingOpen : Thm1560CutoffSupportMovingOpenStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat Δ C₀ Rad η hcd z τ t₁ t₂ hτ L r hr t
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat with h𝓢
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl := thm1560_exists_lt_of_Iic hI0
  have hηc : Continuous (η r) := (hcd.2.2 r hr).2.2.2.1.continuous
  have hηs : Continuous fun w : 𝓢.slice t => η r w.val := hηc.comp continuous_subtype_val
  by_cases hc : t₁ ≤ t ∧ t ≤ t₂ ∧ t + τ ∈ 𝓢.survivalTimes z
  · obtain ⟨h1, h2, h3⟩ := hc
    have hz' : (((𝓢.survivalPoint z (t + τ) : R.flow.regularPart) : R.flow.SpaceTime).time :
        ℝ) = t + τ := 𝓢.time_survivalPoint h3
    have hKc : Continuous fun w : 𝓢.slice t => R.flow.regularPartHeatKernel
        ((𝓢.survivalPoint z (t + τ) : R.flow.regularPart) : R.flow.SpaceTime)
        ((w.val : R.flow.regularPart) : R.flow.SpaceTime) := by
      refine continuous_iff_continuousAt.2 fun w => ?_
      have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = t := w.2
      refine ContinuousAt.comp (g := fun x : R.flow.SpaceTime => R.flow.regularPartHeatKernel
        ((𝓢.survivalPoint z (t + τ) : R.flow.regularPart) : R.flow.SpaceTime) x)
        (thm1560_continuousAt_kernel_regular hI hIl _ w.val (by rw [hwt, hz']; linarith)) ?_
      exact (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    have heq : ((↑) : 𝓢.slice t → R.flow.regularPart) ⁻¹'
        thm1560CutoffSupportMoving R.flow hI hIn hcompat z τ t₁ t₂ η L r =
        {w | Real.exp (-((L : ℝ) + 1)) < R.flow.regularPartHeatKernel
          ((𝓢.survivalPoint z (t + τ) : R.flow.regularPart) : R.flow.SpaceTime)
          ((w.val : R.flow.regularPart) : R.flow.SpaceTime)} ∩ {w | 0 < η r w.val} ∩
          {w | η r w.val < 1} := by
      ext w
      have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = t := w.2
      simp only [mem_preimage, thm1560CutoffSupportMoving, mem_ofPred_eq, mem_inter_iff, hwt]
      tauto
    rw [heq]
    exact ((isOpen_lt continuous_const hKc).inter (isOpen_lt continuous_const hηs)).inter
      (isOpen_lt hηs continuous_const)
  · convert isOpen_empty
    ext w
    have hwt : (((w.val : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = t := w.2
    simp only [mem_preimage, thm1560CutoffSupportMoving, mem_ofPred_eq, hwt,
      mem_empty_iff_false, iff_false]
    exact fun ⟨h1, h2, h3, _⟩ => hc ⟨h1, h2, h3⟩

/-! ## The graph is measurable -/

/-- **The graph is measurable (`Thm1560CutoffGraphMeasurableStatement`).** With `t₂ < 0`, the
graph is `O ∩ (𝒳_{t₂} × [t₁, t₂])` for the set `O` of `(y, s)` with `y` regular,
`K(z; y) > e^{-(L+1)}`, `s < 0` a survival time of `y` and `0 < η_r(y(s)) < 1`. `O` is open:
`ℛ` is open, the slice inclusion and `K(z; ·)` are continuous, survival to nearby times is open
(`isOpen_setOf_mem_survivalTimes`) and the flow map is continuous
(`continuousOn_survivalPoint_prod`). Open sets of `𝒳_{t₂} × ℝ` are product-measurable
(`ℝ` is second countable). -/
theorem thm1560CutoffGraphMeasurable : Thm1560CutoffGraphMeasurableStatement.{u} E := by
  classical
  intro _ Y Z hlim φ R C hZ hI hIn hcompat Δ C₀ Rad η hcd z τ t₁ hτ hs L r hr
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat with h𝓢
  set t₂ : ℝ := ((z : R.flow.SpaceTime).time : ℝ) - τ with ht₂
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hIl := thm1560_exists_lt_of_Iic hI0
  have hmemI : ∀ s ∈ R.times, s ≤ 0 := fun s hs => by
    rw [hI0] at hs
    exact hs
  have hz0 : ((z : R.flow.SpaceTime).time : ℝ) ≤ 0 := hmemI _ ((z : R.flow.SpaceTime).time).2
  have ht₂0 : t₂ < 0 := by rw [ht₂]; linarith
  have hηc : Continuous (η r) := (hcd.2.2 r hr).2.2.2.1.continuous
  set O : Set (R.flow.Slice ⟨_, hs⟩ × ℝ) :=
    {p | ∃ hy : (⟨⟨_, hs⟩, p.1⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart,
      Real.exp (-((L : ℝ) + 1)) < R.flow.regularPartHeatKernel z ⟨⟨_, hs⟩, p.1⟩ ∧
      p.2 < 0 ∧ p.2 ∈ 𝓢.survivalTimes ⟨_, hy⟩ ∧
      0 < η r (𝓢.survivalPoint ⟨_, hy⟩ p.2) ∧ η r (𝓢.survivalPoint ⟨_, hy⟩ p.2) < 1}
    with hOdef
  have hG : thm1560CutoffGraph R.flow hI hIn hcompat z τ t₁ hs η L r =
      O ∩ (univ ×ˢ Icc t₁ t₂) := by
    ext p
    constructor
    · rintro ⟨hy, hK, ht, hsv, h0, h1⟩
      exact ⟨⟨hy, hK, lt_of_le_of_lt ht.2 ht₂0, hsv, h0, h1⟩, mem_univ _, ht⟩
    · rintro ⟨⟨hy, hK, -, hsv, h0, h1⟩, -, ht⟩
      exact ⟨hy, hK, ht, hsv, h0, h1⟩
  rw [hG]
  refine IsOpen.measurableSet ?_ |>.inter (MeasurableSet.univ.prod measurableSet_Icc)
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y₀, s₀⟩ ⟨hy₀, hK₀, hs₀0, hsv₀, h0₀, h1₀⟩
  set ι : R.flow.Slice ⟨_, hs⟩ → R.flow.SpaceTime := fun y => ⟨⟨_, hs⟩, y⟩ with hιdef
  have hιc : Continuous ι := R.flow.continuous_sliceInclusion ⟨_, hs⟩ fun ε hε =>
    ⟨t₂ - ε / 2, by rw [hI0]; exact mem_Iic.2 (by linarith), by
      change t₂ - ε < t₂ - ε / 2; linarith, by change t₂ - ε / 2 < t₂; linarith⟩
  set x₀ : R.flow.regularPart := ⟨_, hy₀⟩ with hx₀
  set ρ : R.flow.Slice ⟨_, hs⟩ → R.flow.regularPart :=
    fun y => if h : ι y ∈ R.flow.regularPart then ⟨ι y, h⟩ else x₀ with hρdef
  have hA : ι ⁻¹' R.flow.regularPart ∈ 𝓝 y₀ :=
    hιc.continuousAt.preimage_mem_nhds (R.flow.isOpen_regularPart.mem_nhds hy₀)
  have hρ : ContinuousAt ρ y₀ := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine hιc.continuousAt.congr ?_
    filter_upwards [hA] with y hy
    have h : ρ y = ⟨ι y, hy⟩ := dite_eq_left hy
    simp only [Function.comp_apply, h]
  have hρ₀ : ρ y₀ = x₀ := dite_eq_left hy₀
  have hρt : ∀ y, 𝓢.time (ρ y) = t₂ := by
    intro y
    simp only [ρ]
    split_ifs <;> rfl
  -- survival to nearby times
  have hWn : 𝓢.survivalTimes x₀ ∈ 𝓝 s₀ := by
    obtain ⟨u', hu', hs₀u, hsub⟩ := mem_nhdsWithin.1 (thm1560_survivalTimes_mem_nhdsWithin hsv₀)
    refine mem_of_superset (inter_mem (hu'.mem_nhds hs₀u) (Iio_mem_nhds hs₀0)) ?_
    rintro r' ⟨h1, h2⟩
    exact hsub ⟨h1, by rw [hI0]; exact mem_Iic.2 (le_of_lt h2)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hWn
  have hlo : s₀ - ε / 2 ∈ 𝓢.survivalTimes x₀ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
  have hhi : s₀ + ε / 2 ∈ 𝓢.survivalTimes x₀ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
  set N : Set (𝓢.slice t₂) :=
    {w | s₀ - ε / 2 ∈ 𝓢.survivalTimes w} ∩ {w | s₀ + ε / 2 ∈ 𝓢.survivalTimes w} with hNdef
  have hN : IsOpen N :=
    (RicciFlow.Geometry.RicciFlowSpacetime.isOpen_setOf_mem_survivalTimes (𝓢 := 𝓢) t₂ _).inter
      (RicciFlow.Geometry.RicciFlowSpacetime.isOpen_setOf_mem_survivalTimes (𝓢 := 𝓢) t₂ _)
  obtain ⟨O', hO', hO'N⟩ := isOpen_induced_iff.1 hN
  have hx₀O' : x₀ ∈ O' := by
    have h : (⟨x₀, rfl⟩ : 𝓢.slice t₂) ∈ N := ⟨hlo, hhi⟩
    rw [← hO'N] at h
    exact h
  have hρO' : ∀ᶠ y in 𝓝 y₀, ρ y ∈ O' :=
    hρ.preimage_mem_nhds (hO'.mem_nhds (hρ₀ ▸ hx₀O'))
  have hsurvN : ∀ y, ρ y ∈ O' → Ioo (s₀ - ε / 2) (s₀ + ε / 2) ⊆ 𝓢.survivalTimes (ρ y) := by
    intro y hy r' hr'
    have h : (⟨ρ y, hρt y⟩ : 𝓢.slice t₂) ∈ N := by
      rw [← hO'N]
      exact hy
    exact (𝓢.ordConnected_survivalTimes _).out h.1 h.2 ⟨hr'.1.le, hr'.2.le⟩
  -- continuity of `η_r` along the flow
  set D := {q : R.flow.regularPart × ℝ | 𝓢.time q.1 = t₂ ∧ q.2 ∈ 𝓢.survivalTimes q.1}
    with hDdef
  have hflow := RicciFlow.Geometry.RicciFlowSpacetime.continuousOn_survivalPoint_prod
    (𝓢 := 𝓢) t₂ (x₀, s₀) ⟨rfl, hsv₀⟩
  have hρ1 : ContinuousAt (ρ ∘ Prod.fst) (y₀, s₀) := hρ.comp_of_eq continuousAt_fst rfl
  have hΨ : ContinuousAt (fun p : R.flow.Slice ⟨_, hs⟩ × ℝ => (ρ p.1, p.2)) (y₀, s₀) :=
    hρ1.prodMk continuousAt_snd
  have hΨD : ∀ᶠ p in 𝓝 (y₀, s₀), (ρ p.1, p.2) ∈ D := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds hρO',
      continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith) :
        Ioo (s₀ - ε / 2) (s₀ + ε / 2) ∈ 𝓝 s₀)] with p hp1 hp2
    exact ⟨hρt p.1, hsurvN p.1 hp1 hp2⟩
  have hcomp : Tendsto (fun p : R.flow.Slice ⟨_, hs⟩ × ℝ => η r (𝓢.survivalPoint (ρ p.1) p.2))
      (𝓝 (y₀, s₀)) (𝓝 (η r (𝓢.survivalPoint x₀ s₀))) := by
    have h1 : Tendsto (fun p : R.flow.Slice ⟨_, hs⟩ × ℝ => (ρ p.1, p.2)) (𝓝 (y₀, s₀))
        (𝓝[D] (x₀, s₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hΨD⟩
      have h := hΨ.tendsto
      simp only [hρ₀] at h
      exact h
    have h2 : Tendsto (fun q : R.flow.regularPart × ℝ => 𝓢.survivalPoint q.1 q.2)
        (𝓝[D] (x₀, s₀)) (𝓝 (𝓢.survivalPoint x₀ s₀)) := hflow
    have h3 : Tendsto (η r) (𝓝 (𝓢.survivalPoint x₀ s₀)) (𝓝 (η r (𝓢.survivalPoint x₀ s₀))) :=
      hηc.continuousAt
    have h4 := h3.comp (h2.comp h1)
    exact h4
  have hKc : ContinuousAt (fun y => R.flow.regularPartHeatKernel z (ι y)) y₀ :=
    ContinuousAt.comp (g := fun w : R.flow.SpaceTime => R.flow.regularPartHeatKernel z w)
      (thm1560_continuousAt_kernel_regular hI hIl (z : R.flow.SpaceTime) x₀
        (by change _ - τ < _; linarith)) hιc.continuousAt
  filter_upwards [continuousAt_fst.preimage_mem_nhds hA,
    continuousAt_fst.preimage_mem_nhds (hKc.preimage_mem_nhds (Ioi_mem_nhds hK₀)),
    continuousAt_snd.preimage_mem_nhds (Iio_mem_nhds hs₀0), hΨD,
    hcomp (Ioo_mem_nhds h0₀ h1₀)] with p hpA hpK hp0 hpD hpη
  have hρp : ρ p.1 = ⟨ι p.1, hpA⟩ := dite_eq_left hpA
  have hpη' : η r (𝓢.survivalPoint (ρ p.1) p.2) ∈ Ioo 0 1 := hpη
  rw [hρp] at hpD hpη'
  obtain ⟨hpη1, hpη2⟩ := hpη'
  exact ⟨hpA, hpK, hp0, hpD.2, hpη1, hpη2⟩

/-! ## Kernel mass against slice volume along survival -/

/-- **Kernel mass against slice volume along survival (`Thm1560SurvivalSliceVolumeStatement`).**
Near every `y ∈ Q` a flow-box chart `c` over a time interval `(lo, hi) ⊆ (a, 0)` containing `t`
and `t₂` (`thm1560_exists_flowBox`) has static metric (`Ric = 0`,
`thm1560_metric_eq_of_ricciFlat`), lines that are the survival worldlines, and
`c_{t₂}^* ν = K(z; ·) dg_{t₂}` (`comap_kernel_eq_withDensity_regularPartHeatKernel`). Countably
many of the open chart ranges cover `Q` (Lindelöf); the pieces
`A_n = {p : c_n(p, t) ∈ S, K(z; c_n(p, t₂)) ≤ Kmax}` are measurable, and their disjointed images
`J_n` cover `Q` and carry `ν(J_n) ≤ Kmax |D_n|_{g_t}`, `D_n = c_n⁻¹(J_n)`. The pieces `D_n` at
time `t` have disjoint images in `S` (survival maps are injective), so
`Σ |D_n|_{g_t} ≤ |S|_t` (`tsum_chart_volume_le_sliceVolume_of_isOpen`). -/
theorem thm1560SurvivalSliceVolume : Thm1560SurvivalSliceVolumeStatement.{u} E := by
  classical
  intro _ Y Z hlim φ R C hZ a hRic hI hIn hcompat z τ hτ hs hza hz0 t hat ht₂ Kmax S hS Q hQ
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat with h𝓢
  set t₂ : ℝ := ((z : R.flow.SpaceTime).time : ℝ) - τ with ht₂def
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hI0]; exact h
  have hIl := thm1560_exists_lt_of_Iic hI0
  have hnhds : ∀ s : ℝ, s < 0 → R.times ∈ 𝓝 s := fun s h => by rw [hI0]; exact Iic_mem_nhds h
  have ht₂0 : t₂ < 0 := by rw [ht₂def]; linarith
  have ht0 : t < 0 := by linarith
  have hsx : t₂ < ((z : R.flow.SpaceTime).time : ℝ) := by rw [ht₂def]; linarith
  have hacc : IsLeftAccumulationTime R.times t₂ := isLeftAccumulationTime_of_leftOpen hI hIl hs
  set ν := thm1560NashMeasure R.flow (z : R.flow.SpaceTime) hτ hs with hν
  -- a flow-box chart through every point of `Q`
  have hch : ∀ y : Q, ∃ (c : R.flow.RegularChart) (h₂ : t₂ ∈ c.openTimes)
      (h₁ : t ∈ c.openTimes),
      (y : R.flow.Slice ⟨t₂, hs⟩) ∈ range (c.slice ⟨t₂, h₂.1⟩) ∧
      (∀ p, ∃ hp : c.toSpaceTime (p, ⟨t₂, h₂.1⟩) ∈ R.flow.regularPart,
        t ∈ 𝓢.survivalTimes ⟨_, hp⟩ ∧
        𝓢.survivalPoint ⟨_, hp⟩ t = c.toRegularPartChart (p, ⟨t, h₁⟩)) ∧
      ∀ D : Set c.Carrier, MeasurableSet[borel c.Carrier] D →
        (∀ p ∈ D, R.flow.regularPartHeatKernel (z : R.flow.SpaceTime)
          (c.toSpaceTime (p, ⟨t₂, h₂.1⟩)) ≤ Kmax) →
        ν (c.slice ⟨t₂, h₂.1⟩ '' D) ≤
          ENNReal.ofReal Kmax * riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t) D := by
    intro y
    obtain ⟨hy, -, hyt, -⟩ := hQ y y.2
    set w : R.flow.regularPart := ⟨_, hy⟩ with hwdef
    have hw2 : t₂ ∈ 𝓢.survivalTimes w := 𝓢.time_mem_survivalTimes w
    have hNt : 𝓢.survivalTimes w ∈ 𝓝 t := by
      have h := thm1560_survivalTimes_mem_nhdsWithin hyt
      rwa [nhdsWithin_eq_nhds.2 (hnhds _ ht0)] at h
    have hNt₂ : 𝓢.survivalTimes w ∈ 𝓝 t₂ := by
      have h := thm1560_survivalTimes_mem_nhdsWithin hw2
      rwa [nhdsWithin_eq_nhds.2 (hnhds _ ht₂0)] at h
    obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.1 (inter_mem hNt (Ioi_mem_nhds hat))
    obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 (inter_mem hNt₂ (Iio_mem_nhds ht₂0))
    have hlo := hεb (show t - ε / 2 ∈ Metric.ball t ε by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    have hhi := hδb (show t₂ + δ / 2 ∈ Metric.ball t₂ δ by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    have hhi0 : t₂ + δ / 2 < 0 := hhi.2
    have halo : a < t - ε / 2 := hlo.2
    have hJI : Ioo (t - ε / 2) (t₂ + δ / 2) ⊆ R.times := fun r hr => hmem r (by linarith [hr.2])
    obtain ⟨c, base, hct, hbt, hbs, hcs, q₀, hq₀⟩ :=
      thm1560_exists_flowBox hI hIn hcompat w hJI hlo.1 hhi.1
    have hJ₁ : t ∈ Ioo (t - ε / 2) (t₂ + δ / 2) := ⟨by linarith, by linarith⟩
    have hJ₂ : t₂ ∈ Ioo (t - ε / 2) (t₂ + δ / 2) := ⟨by linarith, by linarith⟩
    have hopen : ∀ r ∈ Ioo (t - ε / 2) (t₂ + δ / 2), r ∈ c.openTimes := fun r hr =>
      ⟨hct ▸ hr, by rw [hct]; exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)⟩
    have hbase : ∀ q, c.toSpaceTime (q, ⟨t₂, (hopen t₂ hJ₂).1⟩) =
        (base q : R.flow.SpaceTime) := by
      intro q
      rw [hcs]
      have h := 𝓢.survivalPoint_time (base q)
      have ht' : 𝓢.time (base q) = t₂ := hbt q
      rw [ht'] at h
      rw [h]
    have hreg : ∀ r (hr : r ∈ c.times) (p : c.Carrier),
        c.toSpaceTime (p, ⟨r, hr⟩) ∈ thm1550Reg R.flow a := by
      intro r hr p
      have hr' : r ∈ Ioo (t - ε / 2) (t₂ + δ / 2) := hct ▸ hr
      have htr : 𝓢.time (𝓢.survivalPoint (base p) r) = r := 𝓢.time_survivalPoint (hbs p hr')
      rw [hcs]
      refine ⟨(𝓢.survivalPoint (base p) r).2, ?_, ?_⟩
      · change a < 𝓢.time (𝓢.survivalPoint (base p) r)
        rw [htr]
        linarith [hr'.1]
      · change 𝓢.time (𝓢.survivalPoint (base p) r) < 0
        rw [htr]
        linarith [hr'.2]
    refine ⟨c, hopen t₂ hJ₂, hopen t hJ₁, ⟨q₀, ?_⟩, ?_, ?_⟩
    · exact thm1560_point_eq_of_mk_eq ((hbase q₀).trans (congrArg Subtype.val hq₀))
    · intro p
      have hp : c.toSpaceTime (p, ⟨t₂, (hopen t₂ hJ₂).1⟩) ∈ R.flow.regularPart := by
        rw [hbase p]
        exact (base p).2
      have hb : (⟨_, hp⟩ : R.flow.regularPart) = base p := Subtype.ext (hbase p)
      refine ⟨hp, ?_, ?_⟩
      · rw [hb]
        exact hbs p hJ₁
      · rw [hb]
        apply Subtype.ext
        rw [← hcs p t (hopen t hJ₁).1]
        rfl
    · intro D hD hDK
      have hemb := c.measurableEmbedding_slice_of_leftAccumulation ⟨t₂, (hopen t₂ hJ₂).1⟩ hacc
      have e1 := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl c
        (z : R.flow.SpaceTime) (hopen t₂ hJ₂) hsx
      rw [hν, ← hemb.comap_apply]
      erw [e1]
      rw [withDensity_apply _ hD]
      calc ∫⁻ p in D, ENNReal.ofReal (R.flow.regularPartHeatKernel (z : R.flow.SpaceTime)
            (c.toSpaceTime (p, ⟨t₂, (hopen t₂ hJ₂).1⟩)))
            ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t₂)
          ≤ ∫⁻ _ in D, ENNReal.ofReal Kmax
            ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t₂) :=
            setLIntegral_mono' hD fun p hp => ENNReal.ofReal_le_ofReal (hDK p hp)
        _ = ENNReal.ofReal Kmax *
            riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t₂) D := setLIntegral_const _ _
        _ = _ := by
            rw [thm1560_metric_eq_of_ricciFlat hRic c hct hreg (hopen t₂ hJ₂).1 (hopen t hJ₁).1]
  choose c h₂ h₁ hrange hsurv hbound using hch
  -- countably many chart ranges cover `Q`
  let O : Q → Set (R.flow.Slice ⟨t₂, hs⟩) := fun y => range ((c y).slice ⟨t₂, (h₂ y).1⟩)
  have hO : ∀ y, IsOpen (O y) := fun y =>
    ((c y).isOpenEmbedding_slice_of_leftAccumulation ⟨t₂, (h₂ y).1⟩ hacc).isOpen_range
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · rw [hQe, measure_empty]
    exact zero_le
  have hcovT : ∀ y ∈ Q, ∃ i ∈ T, (y : R.flow.Slice ⟨t₂, hs⟩) ∈ O i := by
    intro y hy
    have h : y ∈ ⋃ i ∈ T, O i := by
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hrange ⟨y, hy⟩⟩
    obtain ⟨i, hiT, hi⟩ := mem_iUnion₂.1 h
    exact ⟨i, hiT, hi⟩
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hQne
    obtain ⟨i, hiT, -⟩ := hcovT y hy
    exact ⟨i, hiT⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  -- the measurable chart pieces
  let A : ∀ n, Set (c (f n)).Carrier := fun n =>
    {p | (c (f n)).toRegularPartChart (p, ⟨t, h₁ (f n)⟩) ∈ S} ∩
      {p | R.flow.regularPartHeatKernel (z : R.flow.SpaceTime)
        ((c (f n)).toSpaceTime (p, ⟨t₂, (h₂ (f n)).1⟩)) ≤ Kmax}
  have hemb := fun n =>
    (c (f n)).measurableEmbedding_slice_of_leftAccumulation ⟨t₂, (h₂ (f n)).1⟩ hacc
  have hA : ∀ n, MeasurableSet[borel (c (f n)).Carrier] (A n) := by
    intro n
    let _ : MeasurableSpace (c (f n)).Carrier := borel _
    have _ : BorelSpace (c (f n)).Carrier := ⟨rfl⟩
    have hopenS : IsOpen {p : (c (f n)).Carrier |
        (c (f n)).toRegularPartChart (p, ⟨t, h₁ (f n)⟩) ∈ S} :=
      hS.preimage (𝓢.isOpenEmbedding_chartSliceMap (φ := (c (f n)).toRegularPartChart)
        (h₁ (f n))).continuous
    have hcont : Continuous fun p => R.flow.regularPartHeatKernel (z : R.flow.SpaceTime)
        ((c (f n)).toSpaceTime (p, ⟨t₂, (h₂ (f n)).1⟩)) := by
      refine continuous_iff_continuousAt.2 fun p => ?_
      obtain ⟨hp, -, -⟩ := hsurv (f n) p
      exact ContinuousAt.comp (g := fun x : R.flow.SpaceTime =>
        R.flow.regularPartHeatKernel (z : R.flow.SpaceTime) x)
        (thm1560_continuousAt_kernel_regular hI hIl _ ⟨_, hp⟩ hsx)
        ((c (f n)).isOpenEmbedding_toSpaceTime.continuous.comp
          (Continuous.prodMk_left _)).continuousAt
    exact hopenS.measurableSet.inter (measurableSet_le hcont.measurable measurable_const)
  let Iₙ : ℕ → Set (R.flow.Slice ⟨t₂, hs⟩) := fun n =>
    (c (f n)).slice ⟨t₂, (h₂ (f n)).1⟩ '' A n
  have hIm : ∀ n, MeasurableSet (Iₙ n) := fun n => (hemb n).measurableSet_image.2 (hA n)
  have hQsub : Q ⊆ ⋃ n, Iₙ n := by
    intro y hy
    obtain ⟨i, hiT, p, hp⟩ := hcovT y hy
    rw [hf] at hiT
    obtain ⟨n, rfl⟩ := hiT
    obtain ⟨hy', hyK, -, hyS⟩ := hQ y hy
    obtain ⟨hreg', -, heqp⟩ := hsurv (f n) p
    have hpt : (c (f n)).toSpaceTime (p, ⟨t₂, (h₂ (f n)).1⟩) = ⟨⟨t₂, hs⟩, y⟩ := by
      change (⟨⟨t₂, _⟩, (c (f n)).slice ⟨t₂, (h₂ (f n)).1⟩ p⟩ : R.flow.SpaceTime) = _
      rw [hp]
    have hw : (⟨_, hreg'⟩ : R.flow.regularPart) = ⟨_, hy'⟩ := Subtype.ext hpt
    refine mem_iUnion.2 ⟨n, p, ⟨?_, ?_⟩, hp⟩
    · change (c (f n)).toRegularPartChart (p, ⟨t, h₁ (f n)⟩) ∈ S
      rw [← heqp, hw]
      exact hyS
    · change R.flow.regularPartHeatKernel (z : R.flow.SpaceTime)
        ((c (f n)).toSpaceTime (p, ⟨t₂, (h₂ (f n)).1⟩)) ≤ Kmax
      rw [hpt]
      exact hyK
  -- disjointed images and their chart pieces
  let J := disjointed Iₙ
  have hJm : ∀ n, MeasurableSet (J n) := MeasurableSet.disjointed hIm
  have hJdisj : Pairwise (Function.onFun Disjoint J) := disjoint_disjointed Iₙ
  let D : ∀ n, Set (c (f n)).Carrier := fun n => (c (f n)).slice ⟨t₂, (h₂ (f n)).1⟩ ⁻¹' J n
  have hDA : ∀ n, D n ⊆ A n := by
    intro n p hp
    obtain ⟨p', hp', he⟩ := disjointed_subset Iₙ n hp
    rwa [← (c (f n)).injective_slice ⟨t₂, (h₂ (f n)).1⟩ he]
  have hDm : ∀ n, MeasurableSet[borel (c (f n)).Carrier] (D n) := fun n => by
    let _ : MeasurableSpace (c (f n)).Carrier := borel _
    exact (hemb n).measurable (hJm n)
  have hJD : ∀ n, J n = (c (f n)).slice ⟨t₂, (h₂ (f n)).1⟩ '' D n := fun n =>
    (image_preimage_eq_of_subset ((disjointed_subset Iₙ n).trans (image_subset_range _ _))).symm
  have hJν : ∀ n, ν (J n) ≤ ENNReal.ofReal Kmax * riemannianVolumeMeasure (𝓡 (c (f n)).dim)
      (c (f n)).Carrier ((c (f n)).metric t) (D n) := fun n => by
    rw [hJD n]
    exact hbound (f n) (D n) (hDm n) fun p hp => (hDA n hp).2
  -- the pieces at time `t`
  have hvol := tsum_chart_volume_le_sliceVolume_of_isOpen 𝓢 hS
    (fun n => (c (f n)).toRegularPartChart) (fun n => ⟨c (f n), rfl⟩) (fun n => h₁ (f n)) D hDm
    (fun n => by
      rintro x ⟨p, hp, ht', rfl⟩
      exact (hDA n hp).1)
    (fun n m hnm => by
      refine Set.disjoint_left.2 ?_
      rintro x ⟨p, hp, ht', rfl⟩ ⟨p', hp', ht'', hx⟩
      obtain ⟨hr, hsv, he⟩ := hsurv (f n) p
      obtain ⟨hr', hsv', he'⟩ := hsurv (f m) p'
      have h1 : 𝓢.survivalPoint ⟨_, hr⟩ t = 𝓢.survivalPoint ⟨_, hr'⟩ t := by
        rw [he, he']
        exact hx.symm
      have h2 := RicciFlow.Geometry.RicciFlowSpacetime.eq_of_survivalPoint_eq (𝓢 := 𝓢)
        (by rfl) hsv hsv' h1
      have h3 : (c (f n)).slice ⟨t₂, (h₂ (f n)).1⟩ p = (c (f m)).slice ⟨t₂, (h₂ (f m)).1⟩ p' :=
        thm1560_point_eq_of_mk_eq (i := ⟨t₂, hs⟩) (congrArg Subtype.val h2)
      have hp'' : (c (f n)).slice ⟨t₂, (h₂ (f n)).1⟩ p ∈ J m := by
        rw [h3]
        exact hp'
      exact disjoint_left.1 (hJdisj hnm) hp hp'')
  calc ν Q ≤ ν (⋃ n, Iₙ n) := measure_mono hQsub
    _ = ν (⋃ n, J n) := by rw [iUnion_disjointed]
    _ = ∑' n, ν (J n) := measure_iUnion hJdisj hJm
    _ ≤ ∑' n, ENNReal.ofReal Kmax * riemannianVolumeMeasure (𝓡 (c (f n)).dim)
          (c (f n)).Carrier ((c (f n)).metric t) (D n) := ENNReal.tsum_le_tsum hJν
    _ = ENNReal.ofReal Kmax * ∑' n, riemannianVolumeMeasure (𝓡 (c (f n)).dim)
          (c (f n)).Carrier ((c (f n)).metric t) (D n) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal Kmax * 𝓢.sliceVolume t S := by
        gcongr
        exact hvol

/-! ## The moving transport step -/

/-- **The worldline/Fubini step with the moving base point
(`Thm1560CutoffTransportMovingStatement`; Bamler III, l.5559–5566)**, with its four children
proved. -/
theorem thm1560CutoffTransportMoving_closed {n Δ : ℕ} :
    Thm1560CutoffTransportMovingStatement.{u} E n Δ :=
  thm1560CutoffTransportMoving thm1560WorldlineCutoffFTC thm1560CutoffGraphMeasurable
    thm1560SurvivalSliceVolume thm1560CutoffSupportMovingOpen

end RicciFlow.Bamler.Structure
