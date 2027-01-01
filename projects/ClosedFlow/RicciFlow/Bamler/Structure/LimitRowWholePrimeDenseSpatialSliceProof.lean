/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseSpatial
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity
import RicciFlow.Bamler.Structure.Thm1560RicciEnergyFloorsProof
import RicciFlow.Analysis.Manifold.PullbackSegmentDistance

/-! # Same-slice closeness of the glued images

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430).

`limitRowWholePrimeDenseSpatialSlice` proves the frozen
`LimitRowWholePrimeDenseSpatialSliceStatement E` (`LimitRowWholePrimeDenseSpatial.lean`), with
no children.

*Proof.* Let `x ∈ ℛ*`. Then `t(x) < 0` and `x ∈ ℛ` (`limitRowStar_subset_regularPart`), so a
regular chart `c` at `x` has `t(x)` interior to `c.times` (`R.times = Iic 0`). With the chart
`c'` of the carrier at the chart point of `x`, choose a closed box `[t(x) - δ, t(x) + δ] × B̄(z₀,
r₁)` of chart coordinates over `ℛ*` (open, `isOpen_limitRowStar`). The limit Gram coefficients
are continuous there (`RegularChart.continuousOn_lrstChartMetricCoord`), hence bounded, and
`D.joint_metric` at order `0` bounds the pulled-back metrics `ψ_k^* g_k(T_k + σ) ≤ Λ |·|²` on the
box for large `k`. The box image is a compact subset of `ℛ*`, hence eventually of `U_k`
(`D.exhausts`), where the slices of `ψ_k` are smooth (`D.slice_smooth`). For same-time points
`q, q'` with coordinates in `B(z₀, r)` the image of the coordinate segment gives
`d_{g_k(T_k + σ)}(ψ_k q, ψ_k q') ≤ √Λ · 2r < ε` for `r` small
(`riemannianEDistOf_le_of_pullbackMetric_segment`). This follows
`limitRowGlueCenterFieldsEquicont` (`LimitRowGlueCenterFieldsEquicontProof.lean`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Same-slice closeness of the glued images** (`LimitRowWholePrimeDenseSpatialSliceStatement`;
see the module docstring). -/
theorem limitRowWholePrimeDenseSpatialSlice :
    LimitRowWholePrimeDenseSpatialSliceStatement.{u} E := by
  intro _ Y Z _ φ R C hZ a M _ hS hI hIn hcompat D x hx ε' hε'
  obtain ⟨ε, -, hε0, hεε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε'
  have hε : 0 < ε := ENNReal.ofReal_pos.1 hε0
  set S := limitRowStar Z φ R C M a hI hIn hcompat with hSdef
  have hSo : IsOpen S := isOpen_limitRowStar hZ.2.1 hS hI hIn hcompat
  obtain ⟨hsw, -⟩ := id hx
  obtain ⟨c, hct, ⟨p0, s0⟩, hxp⟩ :=
    limitRowStar_subset_regularPart hZ.2.1 hS hI hIn hcompat hx
  have hs0 : (s0 : ℝ) = x.time := by rw [← hxp]; rfl
  -- `c.times` is a neighbourhood of `t(x)`
  have hRn : R.times ∈ 𝓝 (x.time : ℝ) := by
    refine Filter.mem_of_superset (Iio_mem_nhds hsw.2) fun t ht => ?_
    rw [hZ.2.1]
    exact (show t < 0 from ht).le
  have hcn : c.times ∈ 𝓝 (s0 : ℝ) := by
    rw [hs0, ← nhdsWithin_eq_nhds.2 hRn]
    exact hct
  obtain ⟨ε1, hε1, hball1⟩ := Metric.mem_nhds_iff.1 hcn
  -- the chart of the carrier
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p0 with hc'
  have hc'a : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p0
  have hp0 : p0 ∈ c'.source := mem_chart_source _ p0
  set z0 := c' p0 with hz0
  have hz0t : z0 ∈ c'.target := c'.map_source hp0
  -- a box of chart coordinates over `ℛ*`
  let Fm : EuclideanSpace ℝ (Fin c.dim) × c.times → R.flow.SpaceTime :=
    fun q => c.toSpaceTime (c'.symm q.1, q.2)
  have hFm : ContinuousOn Fm (c'.target ×ˢ univ) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      ((c'.continuousOn_symm.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd)
  have hO : IsOpen (c'.target ×ˢ univ ∩ Fm ⁻¹' S) :=
    hFm.isOpen_inter_preimage (c'.open_target.prod isOpen_univ) hSo
  have hxO : (z0, s0) ∈ c'.target ×ˢ univ ∩ Fm ⁻¹' S := by
    refine ⟨⟨hz0t, trivial⟩, ?_⟩
    change c.toSpaceTime (c'.symm (c' p0), s0) ∈ S
    rw [c'.left_inv hp0, hxp]
    exact hx
  obtain ⟨t1, ht1, t2, ht2, hsub⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hxO)
  obtain ⟨r1, hr1, hr1t⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ht1
  obtain ⟨u2, hu2, hu2t⟩ := (mem_nhds_subtype _ _ _).1 ht2
  obtain ⟨ε2, hε2, hball2⟩ := Metric.mem_nhds_iff.1 hu2
  set δ := min ε1 ε2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hIcc : ∀ σ ∈ Icc ((s0 : ℝ) - δ) (s0 + δ),
      σ ∈ Metric.ball (s0 : ℝ) ε1 ∧ σ ∈ Metric.ball (s0 : ℝ) ε2 := by
    intro σ hσ
    rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    have h1 := min_le_left ε1 ε2
    have h2 := min_le_right ε1 ε2
    exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩⟩
  have hIc : Icc ((s0 : ℝ) - δ) (s0 + δ) ⊆ c.times := fun σ hσ => hball1 (hIcc σ hσ).1
  have hIint : ∀ σ ∈ Icc ((s0 : ℝ) - δ) (s0 + δ), σ ∈ interior c.times :=
    fun σ hσ => interior_maximal hball1 Metric.isOpen_ball (hIcc σ hσ).1
  have hgood : ∀ σ ∈ Icc ((s0 : ℝ) - δ) (s0 + δ), ∀ z ∈ Metric.closedBall z0 r1,
      z ∈ c'.target ∧ ∀ h : σ ∈ c.times, c.toSpaceTime (c'.symm z, ⟨σ, h⟩) ∈ S := by
    intro σ hσ z hz
    have hm := fun h : σ ∈ c.times =>
      hsub (show (z, (⟨σ, h⟩ : c.times)) ∈ t1 ×ˢ t2 from
        ⟨hr1t hz, hu2t (show σ ∈ u2 from hball2 (hIcc σ hσ).2)⟩)
    exact ⟨(hm (hIc hσ)).1.1, fun h => (hm h).2⟩
  have hBt : Metric.closedBall z0 r1 ⊆ c'.target := fun z hz =>
    (hgood s0 ⟨by linarith, by linarith⟩ z hz).1
  -- the compact image of the box in space-time
  set T2 : Set c.times := Subtype.val ⁻¹' Icc ((s0 : ℝ) - δ) (s0 + δ) with hT2
  have hT2c : IsCompact T2 := by
    rw [Subtype.isCompact_iff, hT2, Subtype.image_preimage_coe, inter_eq_right.2 hIc]
    exact isCompact_Icc
  set Kst := Fm '' (Metric.closedBall z0 r1 ×ˢ T2) with hKst
  have hKc : IsCompact Kst :=
    ((isCompact_closedBall _ _).prod hT2c).image_of_continuousOn
      (hFm.mono fun q hq => ⟨hBt hq.1, trivial⟩)
  have hKs : Kst ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hgood _ hq.2 q.1 hq.1).2 q.2.2
  -- the limit Gram coefficients are bounded on the box
  let G : ℝ × EuclideanSpace ℝ (Fin c.dim) →
      EuclideanSpace ℝ (Fin c.dim) →L[ℝ] EuclideanSpace ℝ (Fin c.dim) →L[ℝ] ℝ :=
    fun q => pullbackMetricCoefficients (c.metric q.1) c'.symm q.2
  have hGc : ContinuousOn G (Icc ((s0 : ℝ) - δ) (s0 + δ) ×ˢ c'.target) := by
    refine continuousOn_bilin_of_basis (chartModelBasis (EuclideanSpace ℝ (Fin c.dim)))
      fun i j => ?_
    exact (RegularChart.continuousOn_lrstChartMetricCoord c
      (by linarith : (s0 : ℝ) - δ < s0 + δ) hIc p0 i j).congr fun q _ => rfl
  obtain ⟨B0, hB0⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall z0 r1)).exists_bound_of_continuousOn
      (hGc.mono (prod_mono subset_rfl hBt))
  -- the joint `C⁰` convergence of the pulled-back metrics on the box
  set K4 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) :=
    Icc ((s0 : ℝ) - δ) (s0 + δ) ×ˢ (Metric.closedBall z0 r1 ×ˢ
      (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) with hK4
  have hK4c : IsCompact K4 :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hK4s : K4 ⊆ lrstChartRegion c c' S := fun q hq =>
    ⟨hIint q.1 hq.1, (hgood _ hq.1 _ hq.2.1).1, (hgood _ hq.1 _ hq.2.1).2⟩
  obtain ⟨k0, hk0⟩ := D.joint_metric c c' hc'a K4 hK4c hK4s 0 1 one_pos
  set Λ : ℝ := |B0| + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hPk : ∀ k, k0 ≤ k → ∀ σ ∈ Icc ((s0 : ℝ) - δ) (s0 + δ), ∀ h : σ ∈ c.times,
      ∀ w ∈ Metric.closedBall z0 r1, ∀ v,
        pullbackMetricCoefficients
          ((Z (φ (id k))).S.base.metric ((Z (φ (id k))).T + σ))
          (lrstSliceRead (D.map k) c c' σ h) w v v ≤ Λ * ‖v‖ ^ 2 := by
    intro k hk σ hσ h w hw
    refine bilin_apply_self_le_of_unit _ fun u hu => ?_
    have h1 := hk0 k hk 0 le_rfl (σ, w, u, u)
      ⟨hσ, hw, mem_closedBall_zero_iff.2 hu, mem_closedBall_zero_iff.2 hu⟩
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    simp only [lrstRowMetricCoord, h, ↓reduceDIte] at h1
    change |pullbackMetricCoefficients ((Z (φ (id k))).S.base.metric ((Z (φ (id k))).T + σ))
      (lrstSliceRead (D.map k) c c' σ h) w u u - G (σ, w) u u| ≤ 1 at h1
    have h2 : G (σ, w) u u ≤ |B0| := by
      have h3 : G (σ, w) u u ≤ ‖G (σ, w)‖ * ‖u‖ * ‖u‖ :=
        (Real.le_norm_self _).trans ((G (σ, w)).le_opNorm₂ u u)
      have hGB : ‖G (σ, w)‖ ≤ |B0| := (hB0 (σ, w) ⟨hσ, hw⟩).trans (le_abs_self B0)
      have hu0 := norm_nonneg u
      have hG0 := norm_nonneg (G (σ, w))
      calc G (σ, w) u u ≤ ‖G (σ, w)‖ * ‖u‖ * ‖u‖ := h3
        _ ≤ ‖G (σ, w)‖ * 1 * 1 := by gcongr
        _ ≤ |B0| := by simpa using hGB
    linarith [(abs_le.1 h1).2]
  -- the radius of the neighbourhood
  set r := min r1 (ε / (2 * (Real.sqrt Λ + 1))) with hr
  have hr0 : 0 < r := lt_min hr1 (by positivity)
  have hrr1 : r ≤ r1 := min_le_left _ _
  have hrε : r ≤ ε / (2 * (Real.sqrt Λ + 1)) := min_le_right _ _
  set W := (c'.source ∩ c' ⁻¹' Metric.ball z0 r) ×ˢ
    (Subtype.val ⁻¹' Ioo ((s0 : ℝ) - δ) (s0 + δ) : Set c.times) with hW
  have hWo : IsOpen W :=
    (c'.isOpen_inter_preimage Metric.isOpen_ball).prod
      (isOpen_Ioo.preimage continuous_subtype_val)
  have hU : c.toSpaceTime '' W ∈ 𝓝 x := by
    refine (c.isOpenEmbedding_toSpaceTime.isOpenMap _ hWo).mem_nhds
      ⟨(p0, s0), ⟨⟨hp0, ?_⟩, ?_⟩, hxp⟩
    · exact Metric.mem_ball_self hr0
    · exact ⟨by linarith, by linarith⟩
  refine ⟨c.toSpaceTime '' W, hU, ?_⟩
  rintro _ ⟨⟨a1, s1⟩, ⟨⟨ha1s, ha1b⟩, hs1⟩, rfl⟩ - _ ⟨⟨a2, s2⟩, ⟨⟨ha2s, ha2b⟩, -⟩, rfl⟩ - hts
  have hs12 : s1 = s2 := Subtype.ext hts.symm
  subst hs12
  filter_upwards [D.exhausts Kst hKc hKs, eventually_ge_atTop k0] with k hKk hk
  have hσI : (s1 : ℝ) ∈ Icc ((s0 : ℝ) - δ) (s0 + δ) := Ioo_subset_Icc_self hs1
  set f := lrstSliceRead (D.map k) c c' (s1 : ℝ) s1.2 with hf
  have hfa : ∀ a ∈ c'.source, D.map k (c.toSpaceTime (a, s1)) = f (c' a) := by
    intro a ha
    simp only [hf, lrstSliceRead, c'.left_inv ha, Subtype.coe_eta]
  rw [hfa a1 ha1s, hfa a2 ha2s]
  have hball : Metric.ball z0 r ⊆ Metric.ball z0 r1 := Metric.ball_subset_ball hrr1
  have hseg : segment ℝ (c' a1) (c' a2) ⊆ Metric.ball z0 r :=
    (convex_ball z0 r).segment_subset ha1b ha2b
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target := contMDiffOn_chart_symm
  have hfs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) 1 f
      (Metric.ball z0 r1) :=
    ((D.slice_smooth c k (s1 : ℝ) s1.2).comp
      (hcs.mono (Metric.ball_subset_closedBall.trans hBt))
      fun z hz => hKk ⟨(z, s1), ⟨Metric.ball_subset_closedBall hz, hσI⟩, rfl⟩).of_le
        (by simp)
  have hd := riemannianEDistOf_le_of_pullbackMetric_segment
    ((Z (φ (id k))).S.base.metric ((Z (φ (id k))).T + (s1 : ℝ))) Metric.isOpen_ball hfs
    (hseg.trans hball) hΛ0.le fun w hw =>
      hPk k hk _ hσI s1.2 w (Metric.ball_subset_closedBall (hball (hseg hw))) _
  refine (hd.trans (ENNReal.ofReal_le_ofReal ?_)).trans hεε.le
  have hdist : ‖c' a2 - c' a1‖ < 2 * r := by
    rw [← dist_eq_norm]
    have h1 := Metric.mem_ball.1 ha1b
    have h2 := Metric.mem_ball.1 ha2b
    calc dist (c' a2) (c' a1) ≤ dist (c' a2) z0 + dist z0 (c' a1) := dist_triangle _ _ _
      _ < r + r := by rw [dist_comm z0]; exact add_lt_add h2 h1
      _ = 2 * r := by ring
  have hsq0 := Real.sqrt_nonneg Λ
  have hden : 0 < Real.sqrt Λ + 1 := by positivity
  calc Real.sqrt Λ * ‖c' a2 - c' a1‖ ≤ Real.sqrt Λ * (2 * r) :=
        mul_le_mul_of_nonneg_left hdist.le hsq0
    _ ≤ Real.sqrt Λ * (ε / (Real.sqrt Λ + 1)) := by
        gcongr
        calc 2 * r ≤ 2 * (ε / (2 * (Real.sqrt Λ + 1))) := by gcongr
          _ = ε / (Real.sqrt Λ + 1) := by field_simp
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hden]
        nlinarith

end RicciFlow.Bamler.Structure
