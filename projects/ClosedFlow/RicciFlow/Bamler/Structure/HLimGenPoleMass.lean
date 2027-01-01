/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenChartArea
import RicciFlow.Bamler.Structure.HLimGenKernelFloor
import RicciFlow.Bamler.Structure.HLimGenFlatWindowLocalGeometry

/-! # hLim general-`n` port, row 9: the pole mass in the unit chart ball, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7111–7116, citing `HKCenterConstantRmBound`), i.e. Bamler I,
arXiv:2008.07093v3, `Prop_Var_location_Ric_bound`, `HK08-arxiv-3.tex` lines 1907–1912.
Plan `the project notes`, §2 row 9.

`centredChartPoleMassGen n` proves `CentredChartPoleMassStatementGen E n` outright. The proof
is the n=4 proof `centredChartPoleMass` with three dimension changes:

* the kernel location `conjugateKernelMeasure_edistBall_ge` and the ball capture
  `chartBallCapture'` were already dimension-generic; the local geometry is the Gen
  `centredFlatWindowLocalGeometryGen` (row 6);
* the area inequality is `setLIntegral_image_le_of_pullback_leGen`, with factor `λ^{n/2}`
  in place of `λ² = λ^{4/2}`;
* **constants.** For `n = 4` the slice tolerance `1/5` gives `λ = 6/5` and
  `(6/5)² = 36/25 ≤ 3/2`. For large `n`, `(6/5)^{n/2} > 3/2`, so the tolerance is chosen
  depending on `n` (`exists_poleMass_toleranceGen`): `0 < ε ≤ 1/5` with
  `(1 + ε)^{n/2} ≤ 3/2`. Then `3/4 ≤ (3/2) ∫_{B(0,1)} K` and the constant `1/2` of the
  statement is kept in every dimension.

As in the n=4 proof, the curvature radius hypothesis is not used. No `hCharts`, Prop 17.3,
Cor 17.2, Nash-transfer, limit-flow or `hBoot` input is used. The n=4 files are unchanged.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology

set_option hygiene false in
/-- The model space `ℝⁿ` (local notation; `n` is the ambient variable). -/
local notation "En" => EuclideanSpace ℝ (Fin n)

universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The `n`-dependent slice tolerance.** There is `0 < ε ≤ 1/5` with `(1 + ε)^{n/2} ≤ 3/2`
(continuity of `ε ↦ (1 + ε)^n` at `0`, and `(1 + ε)^{n/2} ≤ (1 + ε)^n`). -/
theorem exists_poleMass_toleranceGen (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 5 ∧ (1 + ε) ^ ((n : ℝ) / 2) ≤ 3 / 2 := by
  have hc : Continuous fun ε : ℝ => (1 + ε) ^ n := (continuous_const.add continuous_id).pow n
  have ht : Tendsto (fun ε : ℝ => (1 + ε) ^ n) (𝓝 0) (𝓝 1) := by
    simpa using hc.tendsto 0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)))
  refine ⟨min (δ / 2) (1 / 5), lt_min (by linarith) (by norm_num), min_le_right _ _, ?_⟩
  set ε := min (δ / 2) (1 / 5) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεδ : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact (min_le_left _ _).trans_lt (by linarith)
  have h1 : (1 + ε) ^ n < 3 / 2 := hball hεδ
  calc (1 + ε) ^ ((n : ℝ) / 2) ≤ (1 + ε) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
    _ = (1 + ε) ^ n := Real.rpow_natCast _ _
    _ ≤ 3 / 2 := h1.le

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The pole mass in the unit chart ball, in dimension `n`**, proved. -/
theorem centredChartPoleMassGen (n : ℕ) : CentredChartPoleMassStatementGen.{u} E n := by
  intro hdim hn X T p hreg hks htime _ U χ hch hflat
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨ε, hε0, hε5, hεn⟩ := exists_poleMass_toleranceGen n
  set C := poleMassConstant (Module.finrank ℝ E) with hCdef
  have hC0 : 0 ≤ C := poleMassConstant_nonneg _
  refine ⟨min (1 / 8) (1 / (16 * C + 16)) ^ 2, by positivity, fun θ hθ => ?_⟩
  obtain ⟨hθ8, hCθ⟩ := poleMass_threshold hC0 hθ
  have hgeo := centredFlatWindowLocalGeometryGen n hdim X T p U χ hreg hch hflat 0
  have hsl := hflat.uniform_slice hreg hch (by norm_num) (by norm_num)
    (isCompact_closedBall (0 : En) 1) 0 hε0
  filter_upwards [hgeo, hsl] with i hgi hsi
  obtain ⟨hKU, hsl⟩ := hsi
  set g := (X i).data.S.base.metric with hgdef
  set s : ℝ := T i - θ with hsdef
  have hp0 : χ i 0 = p i := (hch.1 i).2.2
  -- `|Ric| ≤ 1` near the pole
  have hRic : ∀ r ∈ Icc (T i - 1 / 8) (T i), ∀ y : (X i).data.M,
      riemannianEDistOf (g (T i)) (p i) y < ENNReal.ofReal (1 / 4) →
        Real.sqrt (normSq0S (g r) y 2 ((X i).data.S.ricciAt r y)) ≤ 1 := by
    intro r hr y hy
    refine (hgi 0 (mem_closedBall_self le_rfl)).2 (T i) ⟨by linarith, by linarith⟩ r
      ⟨hr.1, by linarith [hr.2]⟩ y ?_
    rwa [hp0]
  have hmass := conjugateKernelMeasure_edistBall_ge (X i).data.S (X i).data.isSolution
    (X i).isKernel (hks i) (htime i) (hreg i) hRic hθ8 hCθ
  -- the pulled-back metric at time `s` on `B̄(0, 1)`
  have hs : s ∈ Icc (T i + -1 / 8) (T i + 1 / 8) :=
    ⟨by linarith [hθ8.2], by linarith [hθ8.1]⟩
  have hC0' : ∀ z ∈ closedBall (0 : En) 1, ∀ u : En, ‖u‖ ≤ 1 →
      |pullbackMetricCoefficients (g s) (χ i) z u u - ‖u‖ ^ 2| ≤ ε := by
    intro z hz u hu
    have h := hsl s hs z hz u u hu hu
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, real_inner_self_eq_norm_sq] at h
    rw [pullbackMetricCoefficients_apply]
    exact h
  have hlow : ∀ z ∈ closedBall (0 : En) 1, ∀ v : En,
      1 / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients (g s) (χ i) z v v := by
    intro z hz v
    refine le_bilin_of_unit _ (fun u hu => ?_) v
    have h := (abs_le.mp (hC0' z hz u hu.le)).1
    rw [hu] at h
    linarith
  have hup : ∀ z ∈ closedBall (0 : En) 1, ∀ v : En,
      pullbackMetricCoefficients (g s) (χ i) z v v ≤ (1 + ε) * ‖v‖ ^ 2 := by
    intro z hz v
    refine RicciFlow.Analysis.Manifold.bilin_apply_self_le_of_unit _ (fun u hu => ?_) v
    have h := (abs_le.mp (hC0' z hz u hu)).2
    have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
    linarith
  -- the ball `B(pᵢ, s, 1/4)` lies in `χᵢ(B(0, 1))`
  have hcap : {y | riemannianEDistOf (g s) (p i) y < ENNReal.ofReal (1 / 4)} ⊆
      χ i '' ball (0 : En) 1 := by
    intro y hy
    have hq : (1 / 4 : ℝ) ≤ Real.sqrt (1 / 2) * (1 / 2) := by
      have : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    have hhalf : closedBall (0 : En) (1 / 2) ⊆ closedBall (0 : En) 1 :=
      closedBall_subset_closedBall (by norm_num)
    obtain ⟨w, hw, hwy⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E n (X i).data.M
      (g s) (χ i) (U i) 0 (1 / 2) (1 / 2) hdim.symm (hch.1 i).1 (hch.2.2 i).1 (by norm_num)
      (hhalf.trans hKU) (fun z hz v => hlow z (hhalf hz) v) y
      (by rw [hp0]; exact (show _ < _ from hy).trans_le (ENNReal.ofReal_le_ofReal hq))
    refine ⟨w, ?_, hwy⟩
    rw [mem_ball, dist_zero_right]
    have := mem_closedBall_zero_iff.mp hw
    linarith
  -- the kernel column and its continuity
  have hsT : s < T i := by linarith [hθ8.1]
  have hks' : (X i).kernelStart ≤ s := by linarith [hks i, hθ8.2]
  have htT : T i ≤ (X i).time := by linarith [htime i]
  have hKc : Continuous fun y => (X i).kernel (p i) (T i) y s :=
    ((X i).isKernel.smooth.contMDiff_spatial hks' hsT htT).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hKpos : ∀ y, 0 < (X i).kernel (p i) (T i) y s :=
    fun y => (X i).isKernel.positive s (T i) hks' hsT htT (p i) y
  have hχc : ContinuousOn (χ i) (closedBall (0 : En) 1) :=
    (hch.2.2 i).1.continuousOn.mono hKU
  have hint : IntegrableOn (fun z => (X i).kernel (p i) (T i) (χ i z) s) (ball (0 : En) 1) :=
    ((hKc.comp_continuousOn hχc).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  -- mass in the chart image
  have : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hν : conjugateKernelMeasure g (X i).kernel (T i) (p i) s (χ i '' ball (0 : En) 1) =
      ∫⁻ y in χ i '' ball (0 : En) 1, ENNReal.ofReal ((X i).kernel (p i) (T i) y s)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X i).data.M (g s) := by
    rw [conjugateKernelMeasure_of_lt g (X i).kernel hsT (p i), withDensity_apply']
    rfl
  have harea := setLIntegral_image_le_of_pullback_leGen hdim (g s) (hch.1 i).1
    measurableSet_ball (ball_subset_closedBall.trans hKU)
    ((hch.2.2 i).1.of_le (by exact_mod_cast le_top)) (by linarith : (0 : ℝ) ≤ 1 + ε)
    (fun z hz v => by
      rw [← pullbackMetricCoefficients_apply]
      exact hup z (ball_subset_closedBall hz) v)
    (fun y => ENNReal.ofReal ((X i).kernel (p i) (T i) y s))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z => (hKpos (χ i z)).le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)] at harea
  have hfin := hmass.trans ((measure_mono hcap).trans (hν.le.trans harea))
  have hI0 : 0 ≤ ∫ z in ball (0 : En) 1, (X i).kernel (p i) (T i) (χ i z) s :=
    setIntegral_nonneg measurableSet_ball fun z _ => (hKpos (χ i z)).le
  have h := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) hI0)).mp hfin
  nlinarith [mul_le_mul_of_nonneg_right hεn hI0]

end RicciFlow.Bamler.Structure
