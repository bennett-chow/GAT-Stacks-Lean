/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RicciEnergyDetectsProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMassLocal
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula
import RicciFlow.Geometry.RicciFlowSolution
import RicciFlow.Geometry.Metric.Family.TensorNormContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ChartGramContinuity
import RicciFlow.Bamler.Structure.ConeLimitRowSliceRicciFlat
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly

/-! # Theorem 15.60, first step: the Ricci and volume floors

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
first sentence of the proof, with the glued maps `ψ_k` of Bamler II, Theorem 9.31
(`LimitRowSpacetimeMapsAlong'`).

* `thm1560SliceVolumeFloor : Thm1560SliceVolumeFloorStatement E`, proved.
* `thm1560RicciFloor_of_rowRicciNorm`: `Thm1560RicciFloorStatement E` over the child
  `Thm1560RowRicciNormChartStatement E` (uniform convergence of `|Ric|²` along `ψ_k` on chart
  compacta of `ℛ*`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-! ## The limit chart metrics -/

/-- **Continuity of `|Ric_∞|²` in space-time.** At an interior chart time the chart flow is a
DifferentialGeometry solution on a closed slab around it, whose metric and Ricci families are
jointly continuous. -/
theorem RegularChart.continuousAt_normSq_ricci {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {s : ℝ} (hs : s ∈ interior c.times) (p : c.Carrier) :
    ContinuousAt (fun q : ℝ × c.Carrier =>
      normSq0S (c.metric q.1) q.2 2 (metricRicciAt (c.metric q.1) q.2)) (s, p) := by
  obtain ⟨c₁, d₁, hcd, hs', -, hS⟩ :=
    c.isRicciFlowOn.exists_isSolutionOn_closed_of_mem_interior hs
  have h := continuousOn_normSq0S_family
    (RicciFlow.Geometry.toSolutionOn c.metric (RealTimeInterval.closed c₁ d₁ hcd.le)).family.metric
    (fun t x => (RicciFlow.Geometry.toSolutionOn c.metric
      (RealTimeInterval.closed c₁ d₁ hcd.le)).ricci t x)
    hS.smoothMetric.metricTensor_cont hS.ricciCont
  have hmem : (RealTimeInterval.closed c₁ d₁ hcd.le).carrier ×ˢ (univ : Set c.Carrier) ∈
      𝓝 (s, p) :=
    prod_mem_nhds (Icc_mem_nhds hs'.1 hs'.2) univ_mem
  exact h.continuousAt hmem

/-- **Joint continuity of the limit chart Gram coefficients.** On a closed slab of chart times
and the target of the chart at `x₀`, `(σ, z) ↦ g'_σ(dc'⁻¹ eᵢ, dc'⁻¹ eⱼ)(c'⁻¹ z)` is continuous. -/
theorem RegularChart.continuousOn_lrstChartMetricCoord {I : Set ℝ} {F : MetricFlow.{u} I}
    (c : F.RegularChart) {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ c.times) (x₀ : c.Carrier)
    (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      lrstChartMetricCoord c (chartAt (EuclideanSpace ℝ (Fin c.dim)) x₀)
        (q.1, q.2, Tensor.Coordinates.chartModelBasis _ i,
          Tensor.Coordinates.chartModelBasis _ j))
      (Icc a b ×ˢ (chartAt (EuclideanSpace ℝ (Fin c.dim)) x₀).target) := by
  have hS := c.isRicciFlowOn.isSolutionOn_closed hab hsub
  have h := SolutionOn.continuousOn_chartGram _ hS x₀ i j
  have hext : ((extChartAt (𝓡 c.dim) x₀).symm : EuclideanSpace ℝ (Fin c.dim) → c.Carrier) =
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) x₀).symm := by
    rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id]
  have hmap : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      (q.1, (chartAt (EuclideanSpace ℝ (Fin c.dim)) x₀).symm q.2))
      (Icc a b ×ˢ (chartAt (EuclideanSpace ℝ (Fin c.dim)) x₀).target) :=
    continuousOn_fst.prodMk
      ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x₀).continuousOn_symm.comp continuousOn_snd
        fun q hq => hq.2)
  refine (h.comp hmap fun q hq => ⟨hq.1, ?_⟩).congr fun q hq => ?_
  · rw [trivializationAt_baseSet_eq_chartAt_source]
    exact (chartAt (EuclideanSpace ℝ (Fin c.dim)) x₀).map_target hq.2
  · have hy : q.2 ∈ (extChartAt (𝓡 c.dim) x₀).target := by
      rw [extChartAt_target]
      exact ⟨hq.2, mem_range_self _⟩
    have h1 := ChartFormula.chartGramOnE_eq (c.metric q.1) x₀ hy i j
    rw [Geometry.Operator.chartGramOnE_def, hext] at h1
    simp only [Function.comp_apply]
    rw [show (RicciFlow.Geometry.toSolutionOn c.metric
      (RealTimeInterval.closed a b hab.le)).family.metric q.1 = c.metric q.1 from rfl, h1,
      Geometry.pullbackMetricCoefficients_apply]
    rfl

/-! ## The volume floor -/

/-- **The volume floor of the slice images, proved.** Take `p ∈ interior B`, the chart `c'` at
`p` and a closed coordinate ball `L ∋ c' p` with `c'⁻¹(L) ⊆ interior B`. By the change of variables
`lintegral_image_compact_eq`, `vol_{g_k(T_k + σ)}(ψ_k(c(c'⁻¹ L × {σ})))` is the integral over
`L` (identified with a compact set of `E`) of `√det` of the pulled back Gram matrix; by
`joint_metric` at order `0` this Gram matrix is uniformly close on `[s - η, s + η] × L` to the
limit chart Gram matrix, whose `√det` is continuous and positive, hence `≥ m > 0` there. -/
theorem thm1560SliceVolumeFloor : Thm1560SliceVolumeFloorStatement.{u} E := by
  classical
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D c s η hη hJ B hBc hBint hbox
  obtain ⟨p, hp⟩ := hBint
  have hJ' : Icc (s - η) (s + η) ⊆ c.times := hJ.trans interior_subset
  have hs : s ∈ c.times := hJ' ⟨by linarith, by linarith⟩
  have hss : |s - s| ≤ η := by rw [sub_self, abs_zero]; exact hη.le
  have hd : c.dim = Module.finrank ℝ E :=
    D.dim_eq c (p, ⟨s, hs⟩) (hbox s hs hss p (interior_subset hp))
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'
  have hc'a : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p
  have hps : p ∈ c'.source := mem_chart_source _ p
  set q₀ := c' p with hq₀
  have hq₀t : q₀ ∈ c'.target := c'.map_source hps
  have hO : IsOpen (c'.target ∩ c'.symm ⁻¹' interior B) :=
    c'.isOpen_inter_preimage_symm isOpen_interior
  have hq₀O : q₀ ∈ c'.target ∩ c'.symm ⁻¹' interior B := by
    refine ⟨hq₀t, ?_⟩
    change c'.symm (c' p) ∈ interior B
    rw [c'.left_inv hps]
    exact hp
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hq₀O)
  set L := Metric.closedBall q₀ r with hL
  have hLc : IsCompact L := isCompact_closedBall q₀ r
  have hLt : L ⊆ c'.target := fun z hz => (hrO hz).1
  have hLB : ∀ z ∈ L, c'.symm z ∈ B := fun z hz => interior_subset (hrO hz).2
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
  have hBp0 : 0 < modelHaar (E := E) Bp := by
    have hop : IsOpen (e ⁻¹' Metric.ball q₀ r) := Metric.isOpen_ball.preimage e.continuous
    have hne : (e ⁻¹' Metric.ball q₀ r).Nonempty :=
      ⟨e.symm q₀, by simp [Metric.mem_ball, hr]⟩
    exact (hop.measure_pos (modelHaar (E := E)) hne).trans_le
      (measure_mono (preimage_mono Metric.ball_subset_closedBall))
  -- the limit Gram matrices, reindexed to `Fin (dim E)`
  set σi : Fin (Module.finrank ℝ E) ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    finCongr hfr with hσi
  have heβ' (i) : e (β i) = DifferentialGeometry.Tensor.Coordinates.chartModelBasis
      (EuclideanSpace ℝ (Fin c.dim)) (σi i) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.modelEquiv_basis hfr i
  set H : ℝ × E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun x i j => lrstChartMetricCoord c c' (x.1, e x.2, e (β i), e (β j)) with hH
  set Q := Icc (s - η) (s + η) ×ˢ Bp with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod hBpc
  have hQne : Q.Nonempty := ⟨(s, e.symm q₀), ⟨by linarith, by linarith⟩,
    by simp [hBp, hL, hr.le]⟩
  have hHc : ContinuousOn H Q := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have h1 := RegularChart.continuousOn_lrstChartMetricCoord c (by linarith : s - η < s + η)
      hJ' p (σi i) (σi j)
    have h2 : ContinuousOn (fun x : ℝ × E => (x.1, e x.2)) Q :=
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)).continuousOn
    refine (h1.comp h2 fun x hx => ⟨hx.1, hLt hx.2⟩).congr fun x _ => ?_
    simp only [hH, Function.comp_apply, heβ']
    rfl
  have hdetc : ContinuousOn (fun x => Real.sqrt (Matrix.of (H x)).det) Q :=
    Real.continuous_sqrt.comp_continuousOn
      ((Continuous.matrix_det (by exact continuous_id)).comp_continuousOn hHc)
  have hdetpos : ∀ x ∈ Q, 0 < Real.sqrt (Matrix.of (H x)).det := by
    intro x hx
    have hxt : e x.2 ∈ c'.target := hLt hx.2
    have hpd := RicciFlow.Analysis.Manifold.ParamDensityTransfer.paramDensity_pos_of_injective
      (c.metric x.1) c'.symm (w := e x.2) (by
        have hext : e x.2 ∈ (extChartAt (𝓡 c.dim) p).target := by
          rw [extChartAt_target]
          exact ⟨hxt, mem_range_self _⟩
        exact Geometry.MetricSmoothing.injective_mfderiv_extChartAt_symm (I := 𝓡 c.dim) p hext)
    rw [paramDensity_apply, ← Matrix.det_submatrix_equiv_self σi] at hpd
    convert hpd using 3
    ext i j
    simp only [hH, Matrix.of_apply, Matrix.submatrix_apply, heβ']
    rfl
  obtain ⟨x₁, hx₁, hmin⟩ := hQc.exists_isMinOn hQne hdetc
  set m := Real.sqrt (Matrix.of (H x₁)).det with hm
  have hm0 : 0 < m := hdetpos x₁ hx₁
  have hSc : IsCompact (H '' Q) := hQc.image_of_continuousOn hHc
  obtain ⟨ρ, hρ, hρc⟩ := exists_sqrtDet_close hSc (δ := m / 2) (by positivity)
  -- the joint `C⁰` convergence of the Gram coefficients on the chart box
  set K4 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) :=
    Icc (s - η) (s + η) ×ˢ (L ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) with hK4
  have hK4c : IsCompact K4 :=
    isCompact_Icc.prod (hLc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hK4sub : K4 ⊆ lrstChartRegion c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
    intro q hq
    have hq1 : |q.1 - s| ≤ η := abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    exact ⟨hJ hq.1, hLt hq.2.1, fun h => hbox q.1 h hq1 _ (hLB _ hq.2.1)⟩
  obtain ⟨k0, hk0⟩ := D.joint_metric c c' hc'a K4 hK4c hK4sub 0 (ρ * (sc * sc)) (by positivity)
  have hboxset : chartBox c B s η ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro _ ⟨⟨y, τ⟩, ⟨hy, hτ⟩, rfl⟩
    exact hbox τ τ.2 hτ y hy
  refine ⟨ENNReal.ofReal (m / 2) * modelHaar (E := E) Bp,
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hBp0.ne', ?_⟩
  filter_upwards [eventually_box_subset_domain D c hBc hJ' hboxset, eventually_ge_atTop k0]
    with k hdom hk σ hσ hση
  have hσI : σ ∈ Icc (s - η) (s + η) :=
    ⟨by linarith [neg_abs_le (σ - s)], by linarith [le_abs_self (σ - s)]⟩
  set g := (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ) with hg
  set fk : E → (Z (φ (κ k))).M := fun w => D.map k (c.toSpaceTime (c'.symm (e w), ⟨σ, hσ⟩))
    with hfk
  set W := c'.target ∩ c'.symm ⁻¹' {y | c.toSpaceTime (y, ⟨σ, hσ⟩) ∈ D.domain k} with hW
  have hWo : IsOpen W :=
    c'.isOpen_inter_preimage_symm
      ((D.domain_open k).preimage (LimitRowSpacetimeMaps.continuous_chartSlice c hσ))
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target := contMDiffOn_chart_symm
  have hhs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (fun q => D.map k (c.toSpaceTime (c'.symm q, ⟨σ, hσ⟩))) W :=
    (D.slice_smooth c k σ hσ).comp (hcs.mono inter_subset_left) (fun q hq => hq.2)
  have hfks : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fk (e ⁻¹' W) :=
    hhs.comp e.contDiff.contMDiff.contMDiffOn (fun w hw => hw)
  have hBW : Bp ⊆ e ⁻¹' W := fun w hw =>
    ⟨hLt hw, hdom (mem_chartBox c hσ hση (hLB _ hw))⟩
  have hci : InjOn c'.symm L := c'.symm.injOn.mono (by rw [c'.symm_source]; exact hLt)
  have hinj : InjOn fk Bp := by
    intro w₁ h₁ w₂ h₂ h12
    have h := D.injOn k _ (hBW h₁).2 _ (hBW h₂).2 rfl h12
    have h' := congrArg Prod.fst (c.injective_toSpaceTime h)
    exact e.injective (hci h₁ h₂ h')
  have hsubimg : fk '' Bp ⊆ D.map k '' ((fun y => c.toSpaceTime (y, ⟨σ, hσ⟩)) '' B) := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, ⟨c'.symm (e w), hLB _ hw, rfl⟩, rfl⟩
  have hvol : RicciFlow.Analysis.Heat.Evolving.sliceVolume
      (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ) (fk '' Bp) =
      ∫⁻ w in Bp, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g fk w) ∂modelHaar (E := E) := by
    have h := lintegral_image_compact_eq g (hWo.preimage e.continuous) hBpc hBW
      (hfks.of_le (by simp)) hinj (fun _ => 1)
    simp only [mul_one, setLIntegral_one] at h
    rw [sliceVolume]
    exact h
  -- the pulled back Gram matrix in the parameter `w`
  have hP : ∀ w ∈ Bp, ∀ i j, paramGramMatrix (I := 𝓘(ℝ, E)) g fk w i j =
      rowSliceMetricCoord g (fun y => D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) c'
        (e w, e (β i), e (β j)) := by
    intro w hw i j
    have hw' : w ∈ e ⁻¹' W := hBW hw
    have hh : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E)
        (fun q => D.map k (c.toSpaceTime (c'.symm q, ⟨σ, hσ⟩))) (e w) :=
      (hhs.contMDiffAt (hWo.mem_nhds hw')).mdifferentiableAt (by simp)
    have hem : MDifferentiableAt 𝓘(ℝ, E) (𝓡 c.dim) e w :=
      (e.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) fk w =
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun q => D.map k (c.toSpaceTime (c'.symm q, ⟨σ, hσ⟩)))
          (e w)).comp (e : E →L[ℝ] EuclideanSpace ℝ (Fin c.dim)) := by
      rw [show fk = (fun q => D.map k (c.toSpaceTime (c'.symm q, ⟨σ, hσ⟩))) ∘ e from rfl,
        mfderiv_comp w hh hem, mfderiv_eq_fderiv, e.fderiv]
      ext v
      rfl
    rw [paramGramMatrix_apply, hd']
    rfl
  have hpt : ∀ w ∈ Bp, ENNReal.ofReal (m / 2) ≤
      ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g fk w) := by
    intro w hw
    have hwL : e w ∈ L := hw
    have hxQ : (σ, w) ∈ Q := ⟨hσI, hw⟩
    have hclose := hρc (H (σ, w)) ⟨(σ, w), hxQ, rfl⟩ (paramGramMatrix (I := 𝓘(ℝ, E)) g fk w)
      (fun i j => by
        rw [hP w hw i j]
        have h1 := hk0 k hk 0 le_rfl (σ, e w, sc • e (β i), sc • e (β j))
          ⟨hσI, hwL, heβ i, heβ j⟩
        simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
        simp only [lrstRowMetricCoord, hσ, ↓reduceDIte] at h1
        change |rowSliceMetricCoord g (fun y => D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) c'
            (e w, sc • e (β i), sc • e (β j)) -
          sliceMetricCoord (c.metric σ) c' (e w, sc • e (β i), sc • e (β j))| ≤
            ρ * (sc * sc) at h1
        rw [rowSliceMetricCoord_smul, sliceMetricCoord_smul, ← mul_sub, abs_mul,
          abs_of_pos (by positivity)] at h1
        have hss' : 0 < sc * sc := by positivity
        change |rowSliceMetricCoord g (fun y => D.map k (c.toSpaceTime (y, ⟨σ, hσ⟩))) c'
            (e w, e (β i), e (β j)) -
          sliceMetricCoord (c.metric σ) c' (e w, e (β i), e (β j))| ≤ ρ
        nlinarith)
    have hmx : m ≤ Real.sqrt (Matrix.of (H (σ, w))).det := hmin hxQ
    rw [paramDensity_apply]
    apply ENNReal.ofReal_le_ofReal
    have := (abs_le.1 hclose).1
    change -(m / 2) ≤ Real.sqrt (paramGramMatrix (I := 𝓘(ℝ, E)) g fk w).det -
      Real.sqrt (Matrix.of (H (σ, w))).det at this
    linarith
  calc ENNReal.ofReal (m / 2) * modelHaar (E := E) Bp
      = ∫⁻ _w in Bp, ENNReal.ofReal (m / 2) ∂modelHaar (E := E) :=
        (setLIntegral_const Bp _).symm
    _ ≤ ∫⁻ w in Bp, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g fk w)
        ∂modelHaar (E := E) := setLIntegral_mono' hBpm hpt
    _ = RicciFlow.Analysis.Heat.Evolving.sliceVolume
        (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + σ) (fk '' Bp) := hvol.symm
    _ ≤ _ := measure_mono hsubimg


/-! ## `|Ric|²` as a function of the metric two-jet -/

section RicNormJet

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `|Ric|²` as a function of a metric two-jet: `Σ J⁻¹ J⁻¹ jetRicci(J) jetRicci(J)`. -/
def ricNormJet (J : MatJet V (Module.finrank ℝ V)) : ℝ :=
  ∑ a : Fin 2 → Fin (Module.finrank ℝ V), ∑ b : Fin 2 → Fin (Module.finrank ℝ V),
    (∏ l : Fin 2, (Matrix.of J.1)⁻¹ (a l) (b l)) *
      jetRicci (chartModelBasis V) J (a 0) (a 1) * jetRicci (chartModelBasis V) J (b 0) (b 1)

variable {V}

theorem continuousAt_ricNormJet {J : MatJet V (Module.finrank ℝ V)}
    (hJ : (Matrix.of J.1).det ≠ 0) : ContinuousAt (ricNormJet V) J := by
  have h : ContDiffAt ℝ ∞ (ricNormJet V) J := by
    unfold ricNormJet
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ((contDiffAt_prod fun l _ => contDiffAt_jetInvGram hJ (a l) (b l)).mul
        (contDiffAt_jetRicci (chartModelBasis V) hJ (a 0) (a 1))).mul
        (contDiffAt_jetRicci (chartModelBasis V) hJ (b 0) (b 1))
  exact h.continuousAt

variable {E' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M'] [T2Space M']

/-- **Naturality of `|Ric|²` in a local parametrization.** If `ψ : V → M'` is smooth with
injective differential on an open `U` and `dim V = dim M'`, then `|Ric_g|²_g(ψ y₀)` is
`ricNormJet` of the two-jet of the pulled back Gram matrix at `y₀`. -/
theorem normSq_ricci_eq_ricNormJet (g : SmoothRiemannianMetric 𝓘(ℝ, E') M') {ψ : V → M'}
    {U : Set V} (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E') ∞ ψ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y))
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E') {y₀ : V} (hy₀ : y₀ ∈ U) :
    normSq0S g (ψ y₀) 2 (metricRicciAt g (ψ y₀)) =
      ricNormJet V (jet2 (coefficientGram (pullbackMetricCoefficients g ψ)) y₀) := by
  classical
  set L : V →L[ℝ] TangentSpace 𝓘(ℝ, E') (ψ y₀) := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y₀ with hL
  set bas := chartModelBasis V with hbas
  set e : V ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E') (ψ y₀) :=
    LinearMap.linearEquivOfInjective L.toLinearMap (hinj y₀ hy₀) hdim with he
  set b := bas.map e with hb
  have hbapp (l) : b l = L (bas l) := by
    rw [hb, Module.Basis.map_apply]
    rfl
  set J := jet2 (coefficientGram (pullbackMetricCoefficients g ψ)) y₀ with hJ
  have hJ1 : Matrix.of J.1 = Matrix.of fun i j => g.inner (ψ y₀) (b i) (b j) := by
    ext i j
    simp only [hJ, jet2, Matrix.of_apply, coefficientGram_apply,
      pullbackMetricCoefficients_apply, hbapp]
    rfl
  have hdet : (Matrix.of J.1).det ≠ 0 :=
    ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      pullbackMetricCoefficients_pos g (hinj y₀ hy₀) hv
  have hinv : MetricInverseInBasis g (ψ y₀) b (fun i j => (Matrix.of J.1)⁻¹ i j) := by
    intro i j
    have hu : IsUnit (Matrix.of J.1).det := isUnit_iff_ne_zero.2 hdet
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (Matrix.of J.1) hu) i) j
    have h2 := congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.of J.1) hu) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1 h2
    rw [hJ1] at h1 h2
    simp only [Matrix.of_apply] at h1 h2
    rw [← hJ1] at h1 h2
    exact ⟨h1, h2⟩
  rw [normSq0S_eq_coord g (ψ y₀) 2 b _ hinv]
  simp only [coordInner0S, tensor0SComponent]
  unfold ricNormJet
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  have hR (a : Fin 2 → Fin (Module.finrank ℝ V)) :
      metricRicciAt g (ψ y₀) (fun i => b (a i)) =
        jetRicci (chartModelBasis V) J (a 0) (a 1) := by
    have hv : (fun i => b (a i)) = vec2 (I := 𝓘(ℝ, E')) (x := ψ y₀) (b (a 0)) (b (a 1)) := by
      funext i
      fin_cases i <;> rfl
    rw [hv, metricRicciAt_apply_eq_ricciTensor, hbapp, hbapp]
    exact RicciFlow.Bamler.Structure.ChartScalar.ricciTensor_mfderiv_eq_jetRicci g hU hψ hinj
      hdim hy₀ (a 0) (a 1)
  rw [hR a, hR c]

end RicNormJet

/-! ## The Ricci floor -/

variable (E) in
/-- **Child (uniform convergence of `|Ric|²` along the glued maps on chart compacta of `ℛ*`).**
Source: proof of Theorem 15.60, first sentence, with Bamler II, Theorem 9.31
(`Thm_smooth_convergence`): `ψ_k^* g_k → g^∞` in `C^∞_loc(ℛ*)`.
*Why true:* let `c'` be a chart of `c.Carrier` and `K ⊆ lrstChartRegion₀ c c' ℛ*` compact, so
`K ⊆ (interior c.times) × c'.target` and the chart points of `K` lie in `ℛ*`. Write
`Ψ_{k,σ}(z) = ψ_k(c(c'⁻¹ z, σ))` and `G_k(σ, z)ᵢⱼ = g_k(T_k + σ)(dΨ eᵢ, dΨ eⱼ)` for the pulled
back Gram matrix, `G(σ, z)` for the limit Gram matrix of `g^∞_σ` in `c'`.
(1) For large `k` a compact neighbourhood of the chart image of `K` lies in `U_k` (`exhausts`),
and `T_k + σ` is an interior time of the `k`-th Ricci flow (the tolerances tend to `0`, so the
windows `[T_k - tol_k⁻¹, T_k]` exhaust the past); hence `G_k` is jointly smooth near `K`
(`joint_smooth` and the joint smoothness of the row metrics).
(2) By `joint_metric` (order `2`, at `v, w = eᵢ, eⱼ`) `G_k → G` in `C²` uniformly on `K`, so the
spatial `2`-jets of `G_k(σ, ·)` converge to those of `G(σ, ·)` uniformly on `K`; in particular
`det G_k ≥ ½ det G > 0` and `dΨ_{k,σ}` is injective for large `k`.
(3) With `dim c = dim E` (`dim_eq`), naturality of the Ricci tensor
(`ricciTensor_mfderiv_eq_jetRicci`) expresses `|Ric_{g_k}|²(Ψ_{k,σ} z)` as
`A(j²_z G_k(σ, ·))` with `A(J) = Σ J⁻¹ J⁻¹ jetRicci(J) jetRicci(J)`, and `|Ric_∞|²(c'⁻¹ z)` as
`A(j²_z G(σ, ·))` (take `Ψ = c'⁻¹`). `A` is continuous near the compact set of non-degenerate
limit jets, so the difference tends to `0` uniformly on `K`. -/
def Thm1560RowRicciNormChartStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ,
      ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      ∀ K ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat), IsCompact K →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ q ∈ K, ∀ hq : q.1 ∈ c.times,
        |normSq0S ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
            (D.map k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩))) 2
            (metricRicciAt ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
              (D.map k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)))) -
          normSq0S (c.metric q.1) (c'.symm q.2) 2
            (metricRicciAt (c.metric q.1) (c'.symm q.2))| < ε

/-- **The Ricci floor over the uniform convergence child.** In the chart `c'` at `p`, the limit
`f(σ, z) = |Ric_{g^∞_σ}|²(c'⁻¹ z)` is continuous at `(s, c' p)`
(`RegularChart.continuousAt_normSq_ricci`) and positive there, so `f > 2m` on a compact box
`[s - η, s + η] × B̄(c' p, r)` inside `lrstChartRegion₀ c c' ℛ*`
(`exists_compact_box_limitRowStar`), with `4m = f(s, c' p)`; the child gives
`|Ric_{g_k}|² ∘ ψ_k > f - m > m` there for large `k`. -/
theorem thm1560RicciFloor_of_rowRicciNorm (h : Thm1560RowRicciNormChartStatement.{u} E) :
    Thm1560RicciFloorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D c s hs p hx hne
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'
  have hc'a : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p
  have hps : p ∈ c'.source := mem_chart_source _ p
  set q₀ := c' p with hq₀
  have hq₀t : q₀ ∈ c'.target := c'.map_source hps
  have hq₀p : c'.symm q₀ = p := c'.left_inv hps
  obtain ⟨f, hf⟩ : ∃ f : ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ, f = fun q =>
      normSq0S (c.metric q.1) (c'.symm q.2) 2 (metricRicciAt (c.metric q.1) (c'.symm q.2)) :=
    ⟨_, rfl⟩
  have hfc : ContinuousAt f (s, q₀) := by
    have h1 := RegularChart.continuousAt_normSq_ricci c hs p
    have h2 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c'.symm q.2))
        (s, q₀) :=
      continuousAt_fst.prodMk
        (ContinuousAt.comp (x := (s, q₀)) (c'.continuousAt_symm hq₀t) continuousAt_snd)
    rw [← hq₀p] at h1
    rw [hf]
    exact ContinuousAt.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c'.symm q.2))
      h1 h2
  have hpos : 0 < f (s, q₀) := by
    have hf0 : f (s, q₀) = normSq0S (c.metric s) p 2 (metricRicciAt (c.metric s) p) := by
      rw [hf]
      dsimp only
      rw [hq₀p]
    rw [hf0]
    exact lt_of_le_of_ne (normSq0S_nonneg _ _ _ _)
      (fun h0 => hne ((normSq0S_eq_zero_iff _ _ _ _).1 h0.symm))
  set m := f (s, q₀) / 4 with hm
  have hm0 : 0 < m := by positivity
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.1 (hfc.eventually (lt_mem_nhds
    (show 2 * m < f (s, q₀) by linarith)))
  obtain ⟨B, -, hBp, -, η₁, hη₁, -, -, hJ, hbox⟩ :=
    exists_compact_box_limitRowStar D c hs p hx (c'.open_source.mem_nhds hps) one_pos
  have hO : IsOpen (c'.target ∩ c'.symm ⁻¹' interior B) :=
    c'.isOpen_inter_preimage_symm isOpen_interior
  have hq₀O : q₀ ∈ c'.target ∩ c'.symm ⁻¹' interior B :=
    ⟨hq₀t, by rw [mem_preimage, hq₀p]; exact mem_interior_iff_mem_nhds.2 hBp⟩
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hq₀O)
  set r := min r₁ (ε / 2) with hr
  have hr0 : 0 < r := lt_min hr₁ (by linarith)
  set η := min η₁ (ε / 2) with hηdef
  have hη0 : 0 < η := lt_min hη₁ (by linarith)
  set K := Icc (s - η) (s + η) ×ˢ Metric.closedBall q₀ r with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKO : ∀ q ∈ K, q.2 ∈ c'.target ∩ c'.symm ⁻¹' interior B := fun q hq =>
    hr₁O (Metric.closedBall_subset_closedBall (min_le_left _ _) hq.2)
  have hKη : ∀ q ∈ K, |q.1 - s| ≤ η := fun q hq =>
    abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have hKsub : K ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) := by
    intro q hq
    have hq1 : |q.1 - s| ≤ η₁ := (hKη q hq).trans (min_le_left _ _)
    refine ⟨hJ ⟨by linarith [(abs_le.1 hq1).1], by linarith [(abs_le.1 hq1).2]⟩,
      (hKO q hq).1, fun h1 => hbox (mem_chartBox c h1 hq1 (interior_subset (hKO q hq).2))⟩
  have hKf : ∀ q ∈ K, 2 * m < f q := by
    intro q hq
    apply hεf
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    have h2 : dist q.2 q₀ ≤ r := hq.2
    constructor
    · linarith [hKη q hq, min_le_right η₁ (ε / 2)]
    · linarith [min_le_right r₁ (ε / 2)]
  have hU : c'.source ∩ c' ⁻¹' Metric.ball q₀ r ∈ 𝓝 p :=
    inter_mem (c'.open_source.mem_nhds hps)
      ((c'.continuousAt hps).preimage_mem_nhds (Metric.ball_mem_nhds _ hr0))
  refine ⟨_, hU, η, hη0, m, hm0, ?_⟩
  filter_upwards [h Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D c c' hc'a K hKsub hKc
    m hm0] with k hk σ hσ hση y hy
  have hqK : (σ, c' y) ∈ K := ⟨⟨by linarith [neg_abs_le (σ - s)], by
    linarith [le_abs_self (σ - s)]⟩, Metric.ball_subset_closedBall hy.2⟩
  have h1 := hk (σ, c' y) hqK hσ
  have h2 := hKf _ hqK
  have hy' : c'.symm (c' y) = y := c'.left_inv hy.1
  rw [hf] at h2
  dsimp only at h2
  rw [hy'] at h1 h2
  linarith [(abs_lt.1 h1).1]

/-! ## Uniform convergence of `|Ric|²` over the joint smoothness of the row Gram reads -/

section Helpers

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']

omit [FiniteDimensional ℝ E'] in
/-- A parametrization whose pulled back Gram matrix is non-degenerate at `y` has injective
differential at `y`. -/
theorem injective_mfderiv_of_det_ne_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E') M')
    (ψ : V → M') (y : V)
    (h : (Matrix.of (coefficientGram (pullbackMetricCoefficients g ψ) y)).det ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hv0
  apply h
  set bas := chartModelBasis V with hbas
  refine (Matrix.exists_mulVec_eq_zero_iff).1
    ⟨bas.equivFun v, fun h0 => hv0 (bas.equivFun.map_eq_zero_iff.1 h0), ?_⟩
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, coefficientGram_apply, Pi.zero_apply]
  calc ∑ j, pullbackMetricCoefficients g ψ y (bas i) (bas j) * bas.equivFun v j
      = pullbackMetricCoefficients g ψ y (bas i) (∑ j, bas.equivFun v j • bas j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
    _ = 0 := by
        rw [bas.sum_equivFun v]
        change (g.inner (ψ y) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y (bas i)))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y v) = 0
        rw [hv, map_zero]

/-- **`ricNormJet` is uniformly continuous near a compact set of non-degenerate jets**, and
jets close to it stay non-degenerate. -/
theorem exists_ricNormJet_close {S : Set (MatJet V (Module.finrank ℝ V))} (hS : IsCompact S)
    (hSd : ∀ J ∈ S, (Matrix.of J.1).det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ J ∈ S, ∀ J' : MatJet V (Module.finrank ℝ V), dist J' J ≤ ρ →
      (Matrix.of J'.1).det ≠ 0 ∧ |ricNormJet V J' - ricNormJet V J| < ε := by
  let Mat := Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ
  have : FiniteDimensional ℝ (V →L[ℝ] Mat) := ContinuousLinearMap.finiteDimensional
  have : FiniteDimensional ℝ (V →L[ℝ] V →L[ℝ] Mat) := ContinuousLinearMap.finiteDimensional
  have : ProperSpace Mat := FiniteDimensional.proper ℝ Mat
  have : ProperSpace (V →L[ℝ] Mat) := FiniteDimensional.proper ℝ (V →L[ℝ] Mat)
  have : ProperSpace (V →L[ℝ] V →L[ℝ] Mat) := FiniteDimensional.proper ℝ (V →L[ℝ] V →L[ℝ] Mat)
  have : ProperSpace (MatJet V (Module.finrank ℝ V)) :=
    (inferInstance : ProperSpace (Mat × (V →L[ℝ] Mat) × (V →L[ℝ] V →L[ℝ] Mat)))
  have hdc : Continuous fun J : MatJet V (Module.finrank ℝ V) => (Matrix.of J.1).det :=
    Continuous.matrix_det (by exact continuous_fst)
  have hVo : IsOpen {J : MatJet V (Module.finrank ℝ V) | (Matrix.of J.1).det ≠ 0} :=
    isOpen_ne.preimage hdc
  obtain ⟨δ, hδ, hδV⟩ := hS.exists_cthickening_subset_open hVo hSd
  have hT : IsCompact (Metric.cthickening δ S) := hS.cthickening
  have hAc : ContinuousOn (ricNormJet V) (Metric.cthickening δ S) := fun J hJ =>
    (continuousAt_ricNormJet (hδV hJ)).continuousWithinAt
  obtain ⟨ρ₀, hρ₀, h⟩ :=
    Metric.uniformContinuousOn_iff.mp (hT.uniformContinuousOn_of_continuous hAc) ε hε
  refine ⟨min (ρ₀ / 2) δ, lt_min (half_pos hρ₀) hδ, fun J hJ J' hJ' => ?_⟩
  have hJ'T : J' ∈ Metric.cthickening δ S :=
    Metric.mem_cthickening_of_dist_le J' J δ S hJ (hJ'.trans (min_le_right _ _))
  refine ⟨hδV hJ'T, ?_⟩
  have h1 := h J' hJ'T J (Metric.self_subset_cthickening S hJ)
    (hJ'.trans_lt (by linarith [min_le_left (ρ₀ / 2) δ]))
  rw [Real.dist_eq] at h1
  exact h1

/-- **`|Ric|²` from a non-degenerate Gram matrix.** If the pulled back Gram matrix of a smooth
`ψ` on an open `W` is a continuous `Gm`, then at any `y₀ ∈ W` with `det Gm y₀ ≠ 0` the norm
`|Ric_g|²(ψ y₀)` is `ricNormJet` of the two-jet of `Gm`. -/
theorem normSq_ricci_eq_ricNormJet_of_det [T2Space M'] (g : SmoothRiemannianMetric 𝓘(ℝ, E') M')
    {ψ : V → M'} {W : Set V} (hW : IsOpen W)
    {Gm : V → Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ}
    (hGψ : coefficientGram (pullbackMetricCoefficients g ψ) = Gm) (hGc : ContinuousOn Gm W)
    (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E') ∞ ψ W)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E') {y₀ : V} (hy₀ : y₀ ∈ W)
    (hdet : (Matrix.of (Gm y₀)).det ≠ 0) :
    normSq0S g (ψ y₀) 2 (metricRicciAt g (ψ y₀)) = ricNormJet V (jet2 Gm y₀) := by
  have hdc : ContinuousOn (fun y => (Matrix.of (Gm y)).det) W :=
    (Continuous.matrix_det (by exact continuous_id)).comp_continuousOn hGc
  have hUo := hdc.isOpen_inter_preimage hW (isOpen_compl_singleton (x := (0 : ℝ)))
  rw [← hGψ]
  refine normSq_ricci_eq_ricNormJet g hUo (hψ.mono inter_subset_left) (fun y hy => ?_) hdim
    ⟨hy₀, hdet⟩
  refine injective_mfderiv_of_det_ne_zero g ψ y ?_
  rw [hGψ]
  exact hy.2

end Helpers

/-- The chart region over an open set of space-time is open. -/
theorem isOpen_lrstChartRegion₀ {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry in
/-- **`C^∞` convergence of Gram matrices from `C^∞` convergence of the bilinear reads.** If
`F_n → F₀` in `C^∞` on compacta of `{(t, z, v, w) | (t, z) ∈ U₀}`, then the Gram matrices
`(t, z) ↦ F_n (t, z, eᵢ, eⱼ)` converge in `C^∞` on compacta of `U₀` (affine slices). -/
theorem mapCInfConvergence_gram_of_reads {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {U₀ : Set (ℝ × V)} (hU₀o : IsOpen U₀)
    {F : ℕ → ℝ × V × V × V → ℝ} {F₀ : ℝ × V × V × V → ℝ}
    (hFO : ∀ n, ContDiffOn ℝ ∞ (F n) ((fun x : ℝ × V × V × V => (x.1, x.2.1)) ⁻¹' U₀))
    (hF₀O : ContDiffOn ℝ ∞ F₀ ((fun x : ℝ × V × V × V => (x.1, x.2.1)) ⁻¹' U₀))
    (hconv : ∀ S : Set (ℝ × V × V × V), IsCompact S →
      S ⊆ (fun x : ℝ × V × V × V => (x.1, x.2.1)) ⁻¹' U₀ → ∀ p, MapCPConvergenceOn S p F F₀) :
    MapCInfConvergenceOnCompacts U₀
      (fun n q (i j : Fin (Module.finrank ℝ V)) =>
        F n (q.1, q.2, chartModelBasis V i, chartModelBasis V j))
      (fun q (i j : Fin (Module.finrank ℝ V)) =>
        F₀ (q.1, q.2, chartModelBasis V i, chartModelBasis V j)) := by
  set bas := chartModelBasis V with hbas
  obtain ⟨O, hO⟩ : ∃ O : Set (ℝ × V × V × V), O = (fun x => (x.1, x.2.1)) ⁻¹' U₀ := ⟨_, rfl⟩
  rw [← hO] at hFO hF₀O hconv
  have hOo : IsOpen O := by
    rw [hO]
    exact hU₀o.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hmem (q : ℝ × V) (v w : V) (hq : q ∈ U₀) : (q.1, q.2, v, w) ∈ O := by
    rw [hO]
    exact hq
  have hGs (n : ℕ) : ContDiffOn ℝ ∞
      (fun q (i j : Fin (Module.finrank ℝ V)) => F n (q.1, q.2, bas i, bas j)) U₀ :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      (hFO n).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        fun q hq => hmem q _ _ hq
  have hG₀s : ContDiffOn ℝ ∞
      (fun q (i j : Fin (Module.finrank ℝ V)) => F₀ (q.1, q.2, bas i, bas j)) U₀ :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      hF₀O.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        fun q hq => hmem q _ _ hq
  intro Q hQ hQU p
  let Λ : ℝ × V →L[ℝ] ℝ × V × V × V :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod ((ContinuousLinearMap.snd ℝ ℝ _).prod 0)
  have hΛ : ‖Λ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simp [Λ, Prod.norm_def]
  refine ChartScalar.mapCPConvergenceOn_pi hU₀o hQU
    (fun i => ChartScalar.mapCPConvergenceOn_pi hU₀o hQU
    (fun j => ?_) (fun j n => ?_) (fun j => ?_)) (fun i n => ?_) (fun i => ?_)
  · let a₀ : ℝ × V × V × V := (0, 0, bas i, bas j)
    have hΛa (q : ℝ × V) : Λ q + a₀ = (q.1, q.2, bas i, bas j) := by
      simp [Λ, a₀]
    have hD : ∀ y ∈ Q, Λ y + a₀ ∈ ((fun q => Λ q + a₀) '' Q) ∩ O := fun y hy =>
      ⟨⟨y, hy, rfl⟩, by rw [hΛa]; exact hmem y _ _ (hQU hy)⟩
    have hSO : (fun q => Λ q + a₀) '' Q ⊆ O := by
      rintro _ ⟨q, hq, rfl⟩
      exact (hD q hq).2
    have hsl := ChartScalar.mapCPConvergenceOn_affine_slice hOo
      (fun n => ((hFO n).of_le ENat.LEInfty.out)) (hF₀O.of_le ENat.LEInfty.out) Λ hΛ a₀ hD
      (hconv _ (hQ.image (Λ.continuous.add continuous_const)) hSO p)
    simp only [hΛa] at hsl
    exact hsl
  · exact (contDiffOn_pi.1 (contDiffOn_pi.1 (hGs n) i) j).of_le ENat.LEInfty.out
  · exact (contDiffOn_pi.1 (contDiffOn_pi.1 hG₀s i) j).of_le ENat.LEInfty.out
  · exact (contDiffOn_pi.1 (hGs n) i).of_le ENat.LEInfty.out
  · exact (contDiffOn_pi.1 hG₀s i).of_le ENat.LEInfty.out

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry in
/-- **`ricNormJet` of converging spatial two-jets converges uniformly on compacta.** If
`G_n → G₀` in `C^∞` on compacta of an open `U₀` and the limit two-jets are non-degenerate on a
compact `K ⊆ U₀`, then eventually the row jets are non-degenerate on `K` and their `ricNormJet`
is uniformly `ε`-close to that of the limit. -/
theorem eventually_ricNormJet_close {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U₀ K : Set (ℝ × V)} (hU₀o : IsOpen U₀) (hKc : IsCompact K)
    (hKU₀ : K ⊆ U₀)
    {G : ℕ → ℝ × V → Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ}
    {G₀ : ℝ × V → Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ}
    (hGs : ∀ n, ContDiffOn ℝ ∞ (G n) U₀) (hG₀s : ContDiffOn ℝ ∞ G₀ U₀)
    (hconv : MapCInfConvergenceOnCompacts U₀ G G₀)
    (hd₀ : ∀ q ∈ K, (Matrix.of (jet2 (fun y => G₀ (q.1, y)) q.2).1).det ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ q ∈ K,
      (Matrix.of (jet2 (fun y => G n (q.1, y)) q.2).1).det ≠ 0 ∧
      |ricNormJet V (jet2 (fun y => G n (q.1, y)) q.2) -
        ricNormJet V (jet2 (fun y => G₀ (q.1, y)) q.2)| < ε := by
  have hjet := RicciFlow.Analysis.Compactness.mapCInfConvergence_spatial_jet2 hU₀o hconv hGs hG₀s
  have hJ₀c :=
    (RicciFlow.Analysis.Compactness.contDiffOn_spatial_jet2 hU₀o hG₀s).continuousOn
  have hS₀c : IsCompact ((fun q : ℝ × V => jet2 (fun y => G₀ (q.1, y)) q.2) '' K) :=
    hKc.image_of_continuousOn (hJ₀c.mono hKU₀)
  obtain ⟨ρ, hρ, hρc⟩ := exists_ricNormJet_close hS₀c
    (by rintro _ ⟨q, hq, rfl⟩; exact hd₀ q hq) hε
  obtain ⟨n₀, hn₀⟩ := hjet K hKc hKU₀ 0 ρ hρ
  refine ⟨n₀, fun n hn q hq => hρc _ ⟨q, hq, rfl⟩ _ ?_⟩
  have h1 := hn₀ n hn 0 le_rfl q hq
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h1
  rw [dist_eq_norm]
  exact h1

variable (E) in
/-- **Child (joint smoothness of the row Gram reads).** Source: Bamler II, Theorem 9.31, and the
smoothness of the rows. *Why true:* on `lrstChartRegion c c' U_k` the chart time `σ` lies in
`interior c.times ∩ (a, 0)` (since `U_k ⊆ ℛ*`) and the chart point lies in `U_k`. For
`κ k ≥ M` the row `Z (φ (κ k))` has `shiftStart = -tol⁻¹ < a` (`hlt`), so `T_k + σ` lies in
`(T_k - tol⁻¹, T_k)`, an open subset of the Ricci flow interval (`window`), where the row metrics
are jointly smooth (`flow`). The read `(σ, z) ↦ ψ_k(c(c'⁻¹ z, σ))` is jointly smooth there
(`joint_smooth`), hence so is its spatial differential, and so is
`(σ, z, v, w) ↦ g_k(T_k + σ)(dΨ v, dΨ w)`. -/
def Thm1560RowGramSmoothStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)) (κ : ℕ → ℕ),
      StrictMono κ → ∀ D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ,
      ∀ (c : R.flow.RegularChart), ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier,
      ∀ k, M ≤ κ k →
        ContDiffOn ℝ ∞
          (lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (D.map k) c c')
          (lrstChartRegion c c' (D.domain k))

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry in
/-- **Uniform convergence of `|Ric|²` along the glued maps, over the joint smoothness of the row
Gram reads.** On an open `U₀ ⊇ K` (chart region over `U_N`, at the times of a slab of the chart
flow), the row Gram matrices `G_n` and the limit Gram matrix `G` are jointly smooth and
`G_n → G` in `C^∞` (`joint_metric` along the affine slices `v, w = eᵢ, eⱼ`), so the spatial
two-jets converge uniformly on `K` (`mapCInfConvergence_spatial_jet2`). The limit jets form a
compact set of non-degenerate jets; near it `ricNormJet` is uniformly continuous and the row
jets are non-degenerate, so `dΨ_n` is injective and `normSq_ricci_eq_ricNormJet` applies to
the rows and to `c'⁻¹`. -/
theorem thm1560RowRicciNormChart_of_rowGramSmooth (hsm : Thm1560RowGramSmoothStatement.{u} E) :
    Thm1560RowRicciNormChartStatement.{u} E := by
  classical
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D c c' hc' K hKsub hKc ε hε
  rcases K.eq_empty_or_nonempty with hK0 | ⟨q₀, hq₀⟩
  · exact Eventually.of_forall fun k q hq => absurd (hK0 ▸ hq) (notMem_empty q)
  have hq₀t : q₀.1 ∈ c.times := interior_subset (hKsub hq₀).1
  have hd : c.dim = Module.finrank ℝ E :=
    D.dim_eq c (c'.symm q₀.2, ⟨q₀.1, hq₀t⟩) ((hKsub hq₀).2.2 hq₀t)
  have hdimV : Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  -- a slab `[c₁, d₁]` of chart times whose interior contains the times of `K`
  have hKt : IsCompact (Prod.fst '' K) := hKc.image continuous_fst
  obtain ⟨t₀, ht₀⟩ := hKt.exists_isLeast ⟨q₀.1, q₀, hq₀, rfl⟩
  obtain ⟨t₁, ht₁⟩ := hKt.exists_isGreatest ⟨q₀.1, q₀, hq₀, rfl⟩
  have hint : ∀ t ∈ Prod.fst '' K, t ∈ interior c.times := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hKsub hq).1
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.1 isOpen_interior t₀ (hint t₀ ht₀.1)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 isOpen_interior t₁ (hint t₁ ht₁.1)
  have hc₁ : t₀ - δ₀ / 2 ∈ c.times := interior_subset (hball₀ (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩))
  have hd₁ : t₁ + δ₁ / 2 ∈ c.times := interior_subset (hball₁ (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩))
  have ht01 : t₀ ≤ t₁ := ht₀.2 ht₁.1
  have hcd : t₀ - δ₀ / 2 < t₁ + δ₁ / 2 := by linarith
  have hslab : Icc (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ⊆ c.times := c.ordConnected_times.out hc₁ hd₁
  have hSol := c.isRicciFlowOn.isSolutionOn_closed hcd hslab
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2)
      (Ioo (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  -- the index `N` with the chart image of `K` in `U_N`
  set d₀ := c.toSpaceTime (c'.symm q₀.2, ⟨q₀.1, hq₀t⟩) with hd₀
  have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c') K :=
    (continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKsub hq).1, (hKsub hq).2.1⟩
  have hKst : lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' K ⊆
      limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKsub hq)).2.2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (D.exhausts _ (hKc.image_of_continuousOn hrc) hKst)
  set N := max N₀ M with hN
  set U₀ := lrstChartRegion₀ c c' (D.domain N) ∩
    (Ioo (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin c.dim)))) with hU₀
  have hU₀o : IsOpen U₀ :=
    (isOpen_lrstChartRegion₀ c c' (D.domain_open N)).inter (isOpen_Ioo.prod isOpen_univ)
  have hKU₀ : K ⊆ U₀ := by
    intro q hq
    have hdom := hN₀ N (le_max_left _ _) ⟨q, hq, rfl⟩
    refine ⟨(mem_lrstChartRegion₀_iff c c' d₀ _ q).2 ⟨(hKsub hq).1, (hKsub hq).2.1, hdom⟩,
      ⟨?_, ?_⟩, mem_univ _⟩
    · linarith [ht₀.2 ⟨q, hq, rfl⟩]
    · linarith [ht₁.2 ⟨q, hq, rfl⟩]
  have hU₀sub (n : ℕ) : U₀ ⊆ lrstChartRegion₀ c c' (D.domain (n + N)) := fun q hq =>
    ⟨hq.1.1, hq.1.2.1, fun h => D.domain_mono (by omega) (hq.1.2.2 h)⟩
  have hU₀P : U₀ ⊆ Ioo (t₀ - δ₀ / 2) (t₁ + δ₁ / 2) ×ˢ c'.target := fun q hq =>
    ⟨hq.2.1, hq.1.2.1⟩
  have hU₀R : U₀ ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) :=
    fun q hq => ⟨hq.1.1, hq.1.2.1, fun h => D.domain_subset N (hq.1.2.2 h)⟩
  -- the row and limit Gram matrices
  set bas := chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) with hbas
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) → ℝ, F = fun n =>
        lrstRowMetricCoord (Z (φ (κ (n + N)))).S.base.metric (Z (φ (κ (n + N)))).T
          (D.map (n + N)) c c' := ⟨_, rfl⟩
  have hFs (n : ℕ) : ContDiffOn ℝ ∞ (F n) (lrstChartRegion c c' (D.domain (n + N))) := by
    rw [hFdef]
    exact hsm Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ D c c' hc' (n + N)
      ((le_max_right N₀ M).trans ((Nat.le_add_left N n).trans (hκ.id_le _)))
  set G : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → Fin (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin c.dim))) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
    fun n q i j => F n (q.1, q.2, bas i, bas j) with hG
  have hF₀O : ContDiffOn ℝ ∞ (lrstChartMetricCoord c c')
      ((fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' U₀) := by
    have h1 := (hP.mono hU₀P).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun x hx => hx) (s := (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) ⁻¹' U₀)
    exact (h1.clm_apply (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).clm_apply
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  set G₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) → Fin (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin c.dim))) → Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
    fun q i j => lrstChartMetricCoord c c' (q.1, q.2, bas i, bas j) with hG₀
  have hG₀eq (t : ℝ) : (fun y => G₀ (t, y)) =
      coefficientGram (pullbackMetricCoefficients (c.metric t) c'.symm) := by
    funext y i j
    rfl
  have hGs (n : ℕ) : ContDiffOn ℝ ∞ (G n) U₀ := by
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    refine (hFs n).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun q hq => ?_
    exact hU₀sub n hq
  have hG₀s : ContDiffOn ℝ ∞ G₀ U₀ := by
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    exact hF₀O.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun q hq => hq
  -- `C^∞` convergence of the Gram matrices on `U₀`
  have hconv : MapCInfConvergenceOnCompacts U₀ G G₀ :=
    mapCInfConvergence_gram_of_reads (F := F) (F₀ := lrstChartMetricCoord c c') hU₀o
      (fun n => (hFs n).mono fun x hx => hU₀sub n hx) hF₀O
      fun S hSc hSO p => by
        rw [hFdef]
        exact (D.joint_metric c c' hc' S hSc (fun x hx => hU₀R (hSO hx)) p).comp_subseq
          (φ := fun n => n + N) (fun x y h => Nat.add_lt_add_right h N)
  -- uniform convergence of `ricNormJet` of the spatial two-jets on `K`
  have hd₀ : ∀ q ∈ K, (Matrix.of (jet2 (fun y => G₀ (q.1, y)) q.2).1).det ≠ 0 := by
    intro q hq
    rw [hG₀eq q.1]
    exact ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      pullbackMetricCoefficients_pos (c.metric q.1) (hmd.symm.mfderiv_injective (hKsub hq).2.1) hv
  obtain ⟨n₀, hn₀⟩ := eventually_ricNormJet_close hU₀o hKc hKU₀ hGs hG₀s hconv hd₀ hε
  refine eventually_atTop.2 ⟨n₀ + N, fun k hk q hq hq1 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + N := ⟨k - N, by omega⟩
  obtain ⟨hdetn, hclose⟩ := hn₀ n (by omega) q hq
  -- the row side
  set g := (Z (φ (κ (n + N)))).S.base.metric ((Z (φ (κ (n + N)))).T + q.1) with hg
  set Ψ : EuclideanSpace ℝ (Fin c.dim) → (Z (φ (κ (n + N)))).M :=
    fun y => D.map (n + N) (c.toSpaceTime (c'.symm y, ⟨q.1, hq1⟩)) with hΨ
  have hGΨ : coefficientGram (pullbackMetricCoefficients g Ψ) = fun y => G n (q.1, y) := by
    funext y i j
    simp only [hG, hFdef, lrstRowMetricCoord, hq1, ↓reduceDIte, coefficientGram_apply,
      pullbackMetricCoefficients_apply]
    rfl
  have hsl : IsOpen {y : EuclideanSpace ℝ (Fin c.dim) | (q.1, y) ∈ U₀} :=
    hU₀o.preimage (continuous_const.prodMk continuous_id)
  have hGnc : ContinuousOn (fun y => G n (q.1, y)) {y | (q.1, y) ∈ U₀} :=
    (hGs n).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => hy
  have hΨs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ Ψ {y | (q.1, y) ∈ U₀} :=
    (D.slice_smooth c (n + N) q.1 hq1).comp (hcs.mono fun y hy => (hU₀sub n hy).2.1)
      fun y hy => (hU₀sub n hy).2.2 hq1
  have hrow := normSq_ricci_eq_ricNormJet_of_det g hsl hGΨ hGnc hΨs hdimV (hKU₀ hq) hdetn
  -- the limit side
  have hlimf := normSq_ricci_eq_ricNormJet (c.metric q.1) c'.open_target hcs
    (fun y hy => hmd.symm.mfderiv_injective hy) rfl (hKsub hq).2.1
  have e1 : normSq0S g (D.map (n + N) (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩))) 2
      (metricRicciAt g (D.map (n + N) (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq1⟩)))) =
      ricNormJet _ (jet2 (fun y => G n (q.1, y)) q.2) := hrow
  have e2 : normSq0S (c.metric q.1) (c'.symm q.2) 2 (metricRicciAt (c.metric q.1) (c'.symm q.2)) =
      ricNormJet _ (jet2 (fun y => G₀ (q.1, y)) q.2) := by
    rw [hG₀eq q.1]
    exact hlimf
  rw [e1, e2]
  exact hclose

/-- **The Ricci floor of Theorem 15.60 over the joint smoothness of the row Gram reads.** -/
theorem thm1560RicciFloor_of_rowGramSmooth (hsm : Thm1560RowGramSmoothStatement.{u} E) :
    Thm1560RicciFloorStatement.{u} E :=
  thm1560RicciFloor_of_rowRicciNorm (thm1560RowRicciNormChart_of_rowGramSmooth hsm)

end RicciFlow.Bamler.Structure
