/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantDisplacementPrimeSplit
import RicciFlow.Bamler.Structure.Thm1560RicciFlatLocalCharts

/-! # Theorem 15.60, (F3′): the image volume of the slices of one local chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
TeX lines 5470–5479 (the bounded image volume `vol Ψ_{k,σ}(L) ≤ V`).

The child (S) `Thm1560LocalChartsSliceVolumeStatement` of
`Thm1560RowTransplantDisplacementPrimeSplit`, the upper-bound mirror of
`thm1560SliceVolumeFloor_localMaps`:

* `thm1560LocalChartsSliceVolume_local`: about a point `q₀ ∈ K`, in the chart `c'` at `q₀`, the
  area formula `lintegral_image_compact_eq` on a coordinate ball `B̄(z₀, r)` and the joint `C⁰`
  convergence of the Gram coefficients (`joint_metric`) bound the Jacobian of `Ψ_{k,t}` by
  `m + 1`, `m` the maximum of `√det g^∞` on the compact box `[t₀, t₁] × B̄(z₀, r)`;
* `thm1560LocalChartsSliceVolume`: (S), by a finite subcover of `K`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- **The image volume about one point, in its chart.** In the situation of (S) with
`t₀ < t₁` and `c.dim = dim E`: for `q₀ ∈ K` there are an open `U ∋ q₀` and `V ≥ 0` with
`vol_{g_k(T_k + t)} Ψ_{k,t}(U) ≤ V` for large `k` and all window times `t`. -/
theorem thm1560LocalChartsSliceVolume_local [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    (c : R.flow.RegularChart) {K : Set c.Carrier} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hd : c.dim = Module.finrank ℝ E) (hint : ∀ t ∈ Icc t₀ t₁, t ∈ interior c.times)
    (hdom : ∀ t ∈ Icc t₀ t₁, ∀ ht : t ∈ c.times, ∀ q ∈ K, c.toSpaceTime (q, ⟨t, ht⟩) ∈ A.dom α)
    {q₀ : c.Carrier} (hq₀ : q₀ ∈ K) :
    ∃ U : Set c.Carrier, IsOpen U ∧ q₀ ∈ U ∧ ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ k in atTop,
      ∀ t ∈ Icc t₀ t₁, sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t)
        (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t '' U) ≤ ENNReal.ofReal V := by
  classical
  have hJ' : Icc t₀ t₁ ⊆ c.times := fun s hs => interior_subset (hint s hs)
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ with hc'
  have hc'a : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q₀
  have hps : q₀ ∈ c'.source := mem_chart_source _ q₀
  set z₀ := c' q₀ with hz₀def
  have hz₀t : z₀ ∈ c'.target := c'.map_source hps
  have hz₀q : c'.symm z₀ = q₀ := c'.left_inv hps
  -- a coordinate ball `B̄(z₀, r)` with `[t₀, t₁] × B̄(z₀, r)` in the chart region of `W_α`
  set seg : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := (fun s => (s, z₀)) '' Icc t₀ t₁ with hseg
  have hsegc : IsCompact seg := isCompact_Icc.image (by fun_prop)
  have hO : IsOpen (lrstChartRegion₀ c c' (A.dom α)) :=
    isOpen_lrstChartRegion₀ c c' (A.dom_open α)
  have hsegs : seg ⊆ lrstChartRegion₀ c c' (A.dom α) := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hint s hs, hz₀t, fun h => ?_⟩
    dsimp only
    rw [hz₀q]
    exact hdom s hs h q₀ hq₀
  obtain ⟨r₁, hr₁, hthick⟩ := hsegc.exists_thickening_subset_open hO hsegs
  set r := r₁ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hreg : ∀ t ∈ Icc t₀ t₁, ∀ z ∈ Metric.closedBall z₀ r,
      ((t, z) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ lrstChartRegion₀ c c' (A.dom α) := by
    intro t ht z hz
    apply hthick
    have hmem : ((t, z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ seg := ⟨t, ht, rfl⟩
    refine Metric.ball_subset_thickening hmem r₁ ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt hr₁ (lt_of_le_of_lt (Metric.mem_closedBall.1 hz) (by linarith))
  set L := Metric.closedBall z₀ r with hL
  have hLc : IsCompact L := isCompact_closedBall z₀ r
  have hLt : L ⊆ c'.target := fun z hz => (hreg t₀ ⟨le_rfl, ht.le⟩ z hz).2.1
  -- the identification `e : E ≃ ℝ^{dim}` and the scale `sc`
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) := by
    rw [finrank_euclideanSpace_fin, hd]
  set e : E ≃L[ℝ] EuclideanSpace ℝ (Fin c.dim) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.modelEquiv hfr with he
  let β := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  set sc : ℝ := (1 + ∑ i, ‖e (β i)‖)⁻¹ with hsc
  have hsc0 : 0 < sc := by positivity
  have heβ (i) : sc • e (β i) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hsc0.le, hsc,
      inv_mul_le_iff₀ (by positivity)]
    have := Finset.single_le_sum (f := fun i => ‖e (β i)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  set Bp : Set E := e ⁻¹' L with hBp
  have hBpc : IsCompact Bp := e.toHomeomorph.isCompact_preimage.mpr hLc
  have hBpm : MeasurableSet Bp := hBpc.measurableSet
  have hBpfin : modelHaar (E := E) Bp ≠ ⊤ := hBpc.measure_lt_top.ne
  -- the limit Gram matrices, reindexed to `Fin (dim E)`
  set σi : Fin (Module.finrank ℝ E) ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    finCongr hfr with hσi
  have heβ' (i) : e (β i) = DifferentialGeometry.Tensor.Coordinates.chartModelBasis
      (EuclideanSpace ℝ (Fin c.dim)) (σi i) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.modelEquiv_basis hfr i
  set H : ℝ × E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun x i j => lrstChartMetricCoord c c' (x.1, e x.2, e (β i), e (β j)) with hH
  set Q := Icc t₀ t₁ ×ˢ Bp with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod hBpc
  have hQne : Q.Nonempty := ⟨(t₀, e.symm z₀), ⟨le_rfl, ht.le⟩, by simp [hBp, hL, hr0.le]⟩
  have hHc : ContinuousOn H Q := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have h1 := RegularChart.continuousOn_lrstChartMetricCoord c ht hJ' q₀ (σi i) (σi j)
    have h2 : ContinuousOn (fun x : ℝ × E => (x.1, e x.2)) Q :=
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)).continuousOn
    refine (h1.comp h2 fun x hx => ⟨hx.1, hLt hx.2⟩).congr fun x _ => ?_
    simp only [hH, Function.comp_apply, heβ']
    rfl
  have hdetc : ContinuousOn (fun x => Real.sqrt (Matrix.of (H x)).det) Q :=
    Real.continuous_sqrt.comp_continuousOn
      ((Continuous.matrix_det (by exact continuous_id)).comp_continuousOn hHc)
  obtain ⟨x₁, hx₁, hmax⟩ := hQc.exists_isMaxOn hQne hdetc
  set m := Real.sqrt (Matrix.of (H x₁)).det with hm
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hSc : IsCompact (H '' Q) := hQc.image_of_continuousOn hHc
  obtain ⟨ρ, hρ, hρc⟩ := exists_sqrtDet_close hSc (δ := 1) one_pos
  -- the joint `C⁰` convergence of the Gram coefficients on the chart box
  set K4 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) :=
    Icc t₀ t₁ ×ˢ (L ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) with hK4
  have hK4c : IsCompact K4 :=
    isCompact_Icc.prod (hLc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hK4sub : K4 ⊆ lrstChartRegion c c' (A.dom α) := by
    intro q hq
    have h := hreg q.1 hq.1 q.2.1 hq.2.1
    exact ⟨h.1, h.2.1, h.2.2⟩
  obtain ⟨k0, hk0⟩ := A.joint_metric α c c' hc'a K4 hK4c hK4sub 0 (ρ * (sc * sc))
    (by positivity)
  refine ⟨c'.source ∩ c' ⁻¹' Metric.ball z₀ r, c'.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hps, Metric.mem_ball_self hr0⟩, (m + 1) * (modelHaar (E := E) Bp).toReal,
    by positivity, ?_⟩
  filter_upwards [A.eventually_injOn α, A.eventually_slice_smooth α, eventually_ge_atTop k0]
    with k hinjk hsmk hk t htI
  have hσ : t ∈ c.times := hJ' htI
  set g := (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t) with hg
  set fk : E → (Z (φ (κ k))).M := fun w => A.map α k (c.toSpaceTime (c'.symm (e w), ⟨t, hσ⟩))
    with hfk
  set W := c'.target ∩ c'.symm ⁻¹' {y | c.toSpaceTime (y, ⟨t, hσ⟩) ∈ A.dom α} with hW
  have hWo : IsOpen W :=
    c'.isOpen_inter_preimage_symm
      ((A.dom_open α).preimage (LimitRowSpacetimeMaps.continuous_chartSlice c hσ))
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target := contMDiffOn_chart_symm
  have hhs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (fun q => A.map α k (c.toSpaceTime (c'.symm q, ⟨t, hσ⟩))) W :=
    (hsmk c t hσ).comp (hcs.mono inter_subset_left) (fun q hq => hq.2)
  have hfks : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fk (e ⁻¹' W) :=
    hhs.comp e.contDiff.contMDiff.contMDiffOn (fun w hw => hw)
  have hBW : Bp ⊆ e ⁻¹' W := fun w hw => ⟨hLt hw, (hreg t htI (e w) hw).2.2 hσ⟩
  have hci : InjOn c'.symm L := c'.symm.injOn.mono (by rw [c'.symm_source]; exact hLt)
  have hinj : InjOn fk Bp := by
    intro w₁ h₁ w₂ h₂ h12
    have h := hinjk _ (hBW h₁).2 _ (hBW h₂).2 rfl h12
    have h' := congrArg Prod.fst (c.injective_toSpaceTime h)
    exact e.injective (hci h₁ h₂ h')
  have hsubimg : thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t ''
      (c'.source ∩ c' ⁻¹' Metric.ball z₀ r) ⊆ fk '' Bp := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨e.symm (c' q), ?_, ?_⟩
    · change e (e.symm (c' q)) ∈ L
      rw [e.apply_symm_apply]
      exact Metric.ball_subset_closedBall hq.2
    · rw [thm1560RowSliceMap_of_mem _ _ _ hσ]
      simp only [hfk, ContinuousLinearEquiv.apply_symm_apply, c'.left_inv hq.1]
  have hvol : sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t) (fk '' Bp) =
      ∫⁻ w in Bp, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g fk w) ∂modelHaar (E := E) := by
    have h := lintegral_image_compact_eq g (hWo.preimage e.continuous) hBpc hBW
      (hfks.of_le (by simp)) hinj (fun _ => 1)
    simp only [mul_one, setLIntegral_one] at h
    rw [sliceVolume]
    exact h
  -- the pulled back Gram matrix in the parameter `w`
  have hP : ∀ w ∈ Bp, ∀ i j, paramGramMatrix (I := 𝓘(ℝ, E)) g fk w i j =
      rowSliceMetricCoord g (fun y => A.map α k (c.toSpaceTime (y, ⟨t, hσ⟩))) c'
        (e w, e (β i), e (β j)) := by
    intro w hw i j
    have hw' : w ∈ e ⁻¹' W := hBW hw
    have hh : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E)
        (fun q => A.map α k (c.toSpaceTime (c'.symm q, ⟨t, hσ⟩))) (e w) :=
      (hhs.contMDiffAt (hWo.mem_nhds hw')).mdifferentiableAt (by simp)
    have hem : MDifferentiableAt 𝓘(ℝ, E) (𝓡 c.dim) e w :=
      (e.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) fk w =
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun q => A.map α k (c.toSpaceTime (c'.symm q, ⟨t, hσ⟩)))
          (e w)).comp (e : E →L[ℝ] EuclideanSpace ℝ (Fin c.dim)) := by
      rw [show fk = (fun q => A.map α k (c.toSpaceTime (c'.symm q, ⟨t, hσ⟩))) ∘ e from rfl,
        mfderiv_comp w hh hem, mfderiv_eq_fderiv, e.fderiv]
      ext v
      rfl
    rw [paramGramMatrix_apply, hd']
    rfl
  have hpt : ∀ w ∈ Bp, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g fk w) ≤
      ENNReal.ofReal (m + 1) := by
    intro w hw
    have hwL : e w ∈ L := hw
    have hxQ : (t, w) ∈ Q := ⟨htI, hw⟩
    have hclose := hρc (H (t, w)) ⟨(t, w), hxQ, rfl⟩ (paramGramMatrix (I := 𝓘(ℝ, E)) g fk w)
      (fun i j => by
        rw [hP w hw i j]
        have h1 := hk0 k hk 0 le_rfl (t, e w, sc • e (β i), sc • e (β j))
          ⟨htI, hwL, heβ i, heβ j⟩
        simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
        simp only [lrstRowMetricCoord, hσ, ↓reduceDIte] at h1
        change |rowSliceMetricCoord g (fun y => A.map α k (c.toSpaceTime (y, ⟨t, hσ⟩))) c'
            (e w, sc • e (β i), sc • e (β j)) -
          sliceMetricCoord (c.metric t) c' (e w, sc • e (β i), sc • e (β j))| ≤
            ρ * (sc * sc) at h1
        rw [rowSliceMetricCoord_smul, sliceMetricCoord_smul, ← mul_sub, abs_mul,
          abs_of_pos (by positivity)] at h1
        have hss' : 0 < sc * sc := by positivity
        change |rowSliceMetricCoord g (fun y => A.map α k (c.toSpaceTime (y, ⟨t, hσ⟩))) c'
            (e w, e (β i), e (β j)) -
          sliceMetricCoord (c.metric t) c' (e w, e (β i), e (β j))| ≤ ρ
        nlinarith)
    have hmx : Real.sqrt (Matrix.of (H (t, w))).det ≤ m := hmax hxQ
    rw [paramDensity_apply]
    apply ENNReal.ofReal_le_ofReal
    have := (abs_le.1 hclose).2
    change Real.sqrt (paramGramMatrix (I := 𝓘(ℝ, E)) g fk w).det -
      Real.sqrt (Matrix.of (H (t, w))).det ≤ 1 at this
    linarith
  calc sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t)
        (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t ''
          (c'.source ∩ c' ⁻¹' Metric.ball z₀ r))
      ≤ sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t) (fk '' Bp) :=
        measure_mono hsubimg
    _ = ∫⁻ w in Bp, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g fk w)
        ∂modelHaar (E := E) := hvol
    _ ≤ ∫⁻ _w in Bp, ENNReal.ofReal (m + 1) ∂modelHaar (E := E) := setLIntegral_mono' hBpm hpt
    _ = ENNReal.ofReal (m + 1) * modelHaar (E := E) Bp := setLIntegral_const Bp _
    _ = ENNReal.ofReal ((m + 1) * (modelHaar (E := E) Bp).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hBpfin]

/-- **(S): the image volume of the slices of one local chart**, by a finite subcover of `K` by
the neighbourhoods of `thm1560LocalChartsSliceVolume_local`. -/
theorem thm1560LocalChartsSliceVolume : Thm1560LocalChartsSliceVolumeStatement.{u} E := by
  intro _ Y Z φ R C M a hI hIn hcompat hR κ A α c K t₀ t₁ hK ht hd hint hdom
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, Eventually.of_forall fun _ _ _ => by simp⟩
  have hloc := fun q (hq : q ∈ K) =>
    thm1560LocalChartsSliceVolume_local A α c ht (hd hKne) hint hdom hq
  choose U hUo hqU V hV0 hev using hloc
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' U fun q hq => (hUo q hq).mem_nhds (hqU q hq)
  refine ⟨∑ i ∈ s, V i.1 i.2, ?_⟩
  filter_upwards [(Filter.eventually_all_finset s).2 fun i _ => hev i.1 i.2] with k hk t htI
  have himg : thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t '' K ⊆
      ⋃ i ∈ s, thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t '' U i.1 i.2 := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hs hq)
    exact mem_iUnion₂.2 ⟨i, hi, q, hqi, rfl⟩
  calc sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t)
        (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t '' K)
      ≤ ∑ i ∈ s, sliceVolume (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t)
        (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t '' U i.1 i.2) :=
        (measure_mono himg).trans (measure_biUnion_finset_le s _)
    _ ≤ ∑ i ∈ s, ENNReal.ofReal (V i.1 i.2) := Finset.sum_le_sum fun i hi => hk i hi t htI
    _ = ENNReal.ofReal (∑ i ∈ s, V i.1 i.2) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => hV0 i.1 i.2).symm

end RicciFlow.Bamler.Structure
