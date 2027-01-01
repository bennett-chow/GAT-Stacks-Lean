/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartCoordinateBoundStatement
import RicciFlow.Bamler.Structure.SliceChartCoordinateBoundTransfer
import RicciFlow.Bamler.Structure.SliceChartCoordinateBoundTransport
import RicciFlow.Bamler.Structure.SliceChartCoordinateBoundReproduction
import RicciFlow.Bamler.Entropy.NashDoubling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # The transformed coordinates are bounded near the pole

Proof of `SliceChartCoordinateBoundStatement`, Bamler III (arXiv:2009.03243v2),
`Lem_splitting_map_HE_control_beyond`. At the reference time `t - Λ s²` in the
transformed splitting band, the transformed coordinate has second moment
`≈ 2 Λ s²` for the pole kernel. Every point of the ordinary cylinder
`d_t(q, x) < 3s/10`, `|t' - t| ≤ s²/16` has kernel `W1`-close to the pole
kernel at the earlier time `t - s²/8` (curvature-radius transport). The native
two-pole comparison with the exponential potential moment, under the
waiting-time scalar floor and the pole entropy at age `Λ s²`, transfers the
second moment to an `L1` bound for that point's kernel, and heat reproduction of
the original coordinates evaluates the coordinate there.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- The dimensionless reference lag `Λ`; the reference time is `t - Λ s²`. -/
def sliceLag : ℝ := 2 + 24 * (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2

theorem two_le_sliceLag : 2 ≤ sliceLag := by
  unfold sliceLag
  nlinarith only [sq_nonneg (kernelProfileLipschitz 4 1 (-1) : ℝ)]

/-- The `W1` scale coefficient of the comparison. -/
def sliceCoordinateTransport : ℝ≥0 :=
  (sliceTransportConstant / Real.sqrt (sliceLag - 1 / 8)).toNNReal

/-- The waiting-gap coefficient of the pole. -/
def sliceCoordinateGap₀ : ℝ≥0 := ((1 / 8) / (sliceLag - 1 / 8)).toNNReal

/-- The waiting-gap coefficient of the cylinder point. -/
def sliceCoordinateGap₁ : ℝ≥0 := ((3 / 16) / (sliceLag - 1 / 8)).toNNReal

/-- The coordinate bound, depending only on the entropy floor. -/
def sliceCoordinateConstant (A : ℝ) : ℝ :=
  (weightedKernelComparisonConstant 4 (1 / 4) 0 (-1) A sliceCoordinateTransport
    sliceCoordinateGap₀ sliceCoordinateGap₁ * Real.sqrt (Real.exp 3)) *
      Real.sqrt (2 * sliceLag + 1)

theorem sliceChartCoordinateBoundStatement : SliceChartCoordinateBoundStatement.{u, uE} := by
  intro A
  have hΛ := two_le_sliceLag
  refine ⟨sliceCoordinateConstant A, 1 / 16, 1 / (4 * sliceLag), ?_,
    ⟨by norm_num, by norm_num⟩, by positivity, ?_⟩
  · unfold sliceCoordinateConstant
    have := weightedKernelComparisonConstant_pos 4 (1 / 4) 0 (-1) A sliceCoordinateTransport
      sliceCoordinateGap₀ sliceCoordinateGap₁
    have h2 : 0 < 2 * sliceLag + 1 := by linarith only [hΛ]
    positivity
  intro E _ _ _ hdim X δ y htime hJ hy q t η s B ht hη hs hkst hst0 hend hrad hent hv
    i t' x ht' hx
  let g := X.data.S.base.metric
  have hΛdef : sliceLag = 2 + 24 * (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2 := rfl
  have hLip : 0 ≤ (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2 := sq_nonneg _
  have hs2 : 0 < s ^ 2 := by have := hs.1; positivity
  have hs2le : s ^ 2 ≤ 1 / 100 := by nlinarith only [hs.1, hs.2]
  have hΛpos : 0 < sliceLag := by linarith only [hΛ]
  have hηsliceLag : η * (4 * sliceLag) ≤ 1 := (le_div_iff₀ (by positivity)).mp hη.2
  have hηinv : 4 * sliceLag ≤ η⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hη.1]
    linarith only [hηsliceLag]
  have hη14 : 4 * η ≤ 1 := by nlinarith only [hηsliceLag, hΛ, hη.1]
  have hkey : 4 * (sliceLag * s ^ 2) ≤ η⁻¹ * s ^ 2 := by
    have := mul_le_mul_of_nonneg_right hηinv hs2.le
    linarith only [this]
  have hΛs : 2 * s ^ 2 ≤ sliceLag * s ^ 2 := mul_le_mul_of_nonneg_right hΛ hs2.le
  have hkst' : X.kernelStart ≤ t - η⁻¹ * s ^ 2 := hkst
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart 0 :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo X.kernelStart 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have ht'0 : t' ≤ 0 := by linarith only [ht.2, ht'.2, hs2le]
  have hasσ : X.kernelStart ≤ t - sliceLag * s ^ 2 := by linarith only [hkst', hkey, hΛs, hs2]
  have hσu : t - sliceLag * s ^ 2 < t - s ^ 2 / 8 := by linarith only [hΛs, hs2]
  have hut : t - s ^ 2 / 8 ≤ t := by linarith only [hs2]
  have hut' : t - s ^ 2 / 8 ≤ t' := by linarith only [ht'.1, hs2]
  have hσt' : t - sliceLag * s ^ 2 < t' := by linarith only [ht'.1, hΛs, hs2]
  -- the cylinder point is transported close to the pole
  have hrad' : IsCurvatureRadius X.data.S q t (s / 2) :=
    isCurvatureRadius_of_lt X.data.S (by linarith only [hs.1])
      (((ENNReal.ofReal_lt_ofReal_iff hs.1).mpr (by linarith only [hs.1])).trans_le hrad)
  have hW0 := kernel_cylinder_wasserstein_le_of_isCurvatureRadius hdim X.data.S
    X.data.isSolution hK hg hcarrier hflow (t' := t') hs.1 hrad' hx
    (by linarith only [hkst', hkey, hΛs, hs2]) (by linarith only [ht.2, hs2le])
    ⟨by linarith only [ht'.1], by linarith only [ht'.2]⟩
  have hgap : 0 < sliceLag - 1 / 8 := by linarith only [hΛ]
  have hsqgap : 0 < Real.sqrt (sliceLag - 1 / 8) := Real.sqrt_pos.mpr hgap
  have hD : (sliceCoordinateTransport : ℝ) =
      sliceTransportConstant / Real.sqrt (sliceLag - 1 / 8) :=
    Real.coe_toNNReal _ (div_nonneg sliceTransportConstant_pos.le hsqgap.le)
  have hsq : Real.sqrt (t - s ^ 2 / 8 - (t - sliceLag * s ^ 2)) =
      Real.sqrt (sliceLag - 1 / 8) * s := by
    rw [show t - s ^ 2 / 8 - (t - sliceLag * s ^ 2) = (sliceLag - 1 / 8) * s ^ 2 by ring,
      Real.sqrt_mul hgap.le, Real.sqrt_sq hs.1.le]
  have hW : (riemannianWassersteinOne (g (t - s ^ 2 / 8))
      (conjugateKernelProbability g X.kernel hK (hasσ.trans hσu.le) hut ht0 q)
      (conjugateKernelProbability g X.kernel hK (hasσ.trans hσu.le) hut' ht'0 x)).toReal ≤
        sliceCoordinateTransport * Real.sqrt (t - s ^ 2 / 8 - (t - sliceLag * s ^ 2)) := by
    refine hW0.trans (le_of_eq ?_)
    rw [hD, hsq, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ s hsqgap.ne']
  -- waiting-time scalar floor at the reference time
  have hRnorm (z : X.data.M) : -1 / (t - s ^ 2 / 8 - (t - sliceLag * s ^ 2)) ≤
      metricScalarAt (g (t - sliceLag * s ^ 2)) z := by
    have hab : t - η⁻¹ * s ^ 2 < t - sliceLag * s ^ 2 := by linarith only [hkey, hΛs, hs2]
    have hR := scalar_curvature_ge_neg_dim_div_two_time_of_complete X.data.S X.data.isSolution
      hab (fun r hr => hcarrier ⟨hkst'.trans hr.1, hr.2.trans (by linarith only [ht0, hΛs, hs2])⟩)
      (fun r hr => hflow ⟨hkst'.trans_lt hr.1, hr.2.trans_le (by linarith only [ht0, hΛs, hs2])⟩)
      (fun r _ => RiemannianMetricComplete.of_compact (X.data.S.base.metric r)) z
    change -(Module.finrank ℝ E : ℝ) / (2 * (t - sliceLag * s ^ 2 - (t - η⁻¹ * s ^ 2))) ≤
      metricScalarAt (g (t - sliceLag * s ^ 2)) z at hR
    rw [hdim] at hR
    refine le_trans ?_ hR
    have hA0 : 0 < t - s ^ 2 / 8 - (t - sliceLag * s ^ 2) := by linarith only [hσu]
    have hB0 : 0 < 2 * (t - sliceLag * s ^ 2 - (t - η⁻¹ * s ^ 2)) := by linarith only [hab]
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hB0 hA0]
    push_cast
    linarith only [hkey, hs2, hΛs]
  -- the pole entropy at age sliceLag s²
  have hN : -A ≤ pointedNashEntropy g X.kernel (t - sliceLag * s ^ 2) t q := by
    have hm := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution hK hg ht0
      (fun r hr => hflow ⟨hr.1, hr.2.trans_le ht0⟩)
      (fun r hr => hcarrier ⟨hr.1, hr.2.trans ht0⟩) (by omega) q
    have hh := hm (show sliceLag * s ^ 2 ∈ Ioc 0 (t - X.kernelStart) from
        ⟨by positivity, by linarith only [hkst', hkey, hΛs, hs2]⟩)
      (show η⁻¹ * s ^ 2 ∈ Ioc 0 (t - X.kernelStart) from
        ⟨by have := hη.1; positivity, by linarith only [hkst']⟩)
      (by linarith only [hkey, hΛs, hs2])
    exact hent.trans hh
  -- the second moment at the reference time
  have hε : sliceLag⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hΛpos, inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hΛinv : sliceLag⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hΛ
  have hηε : η ≤ sliceLag⁻¹ / 2 := by
    rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity)]
    nlinarith only [hηsliceLag, hη.1]
  have hσband : t - sliceLag * s ^ 2 ∈
      Icc (splittingStart t sliceLag⁻¹ s) (splittingEnd t sliceLag⁻¹ s) := by
    simp only [splittingStart, splittingEnd, inv_inv]
    refine ⟨le_rfl, ?_⟩
    have := mul_le_mul_of_nonneg_right hΛinv hs2.le
    linarith only [this, hΛs, hs2]
  have hηs : 0 ≤ η * s ^ 2 := mul_nonneg hη.1.le hs2.le
  have hmom := hv.second_moment_error_le_on_epsilon_band X.data.isSolution hK hg hkst ht0
    (fun r hr => hflow ⟨hkst'.trans_lt hr.1, hr.2.trans_le ht0⟩)
    (fun r hr => hcarrier ⟨hkst'.trans hr.1, hr.2.trans (by
      simp only [splittingEnd]; linarith only [ht0, hηs])⟩)
    hη.1 hε hηε hs.1 hσband i
  have hmom' : (∫ z, splittingLinearAction B (poleShiftedCoordinates y t q) i
      (t - sliceLag * s ^ 2) z ^ 2 ∂conjugateKernelMeasure g X.kernel t q (t - sliceLag * s ^ 2)) ≤
        (2 * sliceLag + 1) * s ^ 2 := by
    have hh := (abs_le.mp hmom).2
    have h4 := mul_le_mul_of_nonneg_right hη14 hs2.le
    linarith only [hh, h4]
  -- heat reproduction of the original coordinates
  have hband0 {r : ℝ} (hr1 : t - η⁻¹ * s ^ 2 ≤ r) (hr2 : r ≤ t + s ^ 2) :
      r ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) :=
    ⟨hst0.trans hr1, hr2.trans hend⟩
  have hσ0 := hband0 (r := t - sliceLag * s ^ 2) (by linarith only [hkey, hΛs, hs2])
    (by linarith only [hΛs, hs2])
  have hrepro := hy.centered_row_action_eq_integral_of_le hK hasσ hσ0
    (hband0 (by linarith only [ht'.1, hkey, hΛs, hs2]) (by linarith only [ht'.2, hs2]))
    hσt' ht'0 B (fun j => y j t q) i x
  have hc (j : Fin 2) : Continuous (y j (t - sliceLag * s ^ 2)) :=
    continuousOn_univ.mp ((hy.smooth j).continuousOn.uncurry_left _ hσ0)
  have hψ : Continuous (fun z => ∑ j, B i j * (y j (t - sliceLag * s ^ 2) z - y j t q)) := by
    fun_prop
  -- the scale-free transfer
  have hsmall : 32 * (((1 - (1 / 4 : ℝ)) / (1 - 0)) / (1 - (1 - (1 / 4 : ℝ)) / (1 - 0))) *
      (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2 * sliceCoordinateGap₁ ≤ 1 := by
    have hL1 : (sliceCoordinateGap₁ : ℝ) = (3 / 16) / (sliceLag - 1 / 8) :=
      Real.coe_toNNReal _ (div_nonneg (by norm_num) hgap.le)
    rw [hL1]
    have h96 : (32 : ℝ) * (((1 - (1 / 4 : ℝ)) / (1 - 0)) / (1 - (1 - (1 / 4 : ℝ)) / (1 - 0))) =
      96 := by norm_num
    rw [h96, show (96 : ℝ) * (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2 *
        (3 / 16 / (sliceLag - 1 / 8)) =
          18 * (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2 / (sliceLag - 1 / 8) by ring,
      div_le_one hgap]
    linarith only [hΛdef, hLip]
  have hL0 : t - (t - s ^ 2 / 8) ≤
      sliceCoordinateGap₀ * (t - s ^ 2 / 8 - (t - sliceLag * s ^ 2)) := by
    have hL : (sliceCoordinateGap₀ : ℝ) = (1 / 8) / (sliceLag - 1 / 8) :=
      Real.coe_toNNReal _ (div_nonneg (by norm_num) hgap.le)
    rw [hL, show t - s ^ 2 / 8 - (t - sliceLag * s ^ 2) = (sliceLag - 1 / 8) * s ^ 2 by ring]
    have he : 1 / 8 / (sliceLag - 1 / 8) * ((sliceLag - 1 / 8) * s ^ 2) = 1 / 8 * s ^ 2 := by
      rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hgap.ne']
    linarith only [he]
  have hL1 : t' - (t - s ^ 2 / 8) ≤
      sliceCoordinateGap₁ * (t - s ^ 2 / 8 - (t - sliceLag * s ^ 2)) := by
    have hL : (sliceCoordinateGap₁ : ℝ) = (3 / 16) / (sliceLag - 1 / 8) :=
      Real.coe_toNNReal _ (div_nonneg (by norm_num) hgap.le)
    rw [hL, show t - s ^ 2 / 8 - (t - sliceLag * s ^ 2) = (sliceLag - 1 / 8) * s ^ 2 by ring]
    have he : 3 / 16 / (sliceLag - 1 / 8) * ((sliceLag - 1 / 8) * s ^ 2) = 3 / 16 * s ^ 2 := by
      rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hgap.ne']
    linarith only [he, ht'.2]
  have htr := integral_abs_le_common_reference_kernel_l2_scaled hdim A
    sliceCoordinateTransport sliceCoordinateGap₀ sliceCoordinateGap₁ hsmall X.data.S
    X.data.isSolution hK hg hflow hcarrier hasσ hσu hut hut' ht0 ht'0
    (by linarith only [hΛs, hs2]) q x hRnorm hN hL0 hL1 hW _ hψ
  have hC0 : 0 ≤ weightedKernelComparisonConstant 4 (1 / 4) 0 (-1) A sliceCoordinateTransport
      sliceCoordinateGap₀ sliceCoordinateGap₁ * Real.sqrt (Real.exp 3) :=
    mul_nonneg (weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _).le (Real.sqrt_nonneg _)
  have hroot : Real.sqrt ((2 * sliceLag + 1) * s ^ 2) = Real.sqrt (2 * sliceLag + 1) * s := by
    rw [Real.sqrt_mul (by linarith only [hΛ]), Real.sqrt_sq hs.1.le]
  change |∑ j, B i j * (y j t' x - y j t q)| ≤ sliceCoordinateConstant A * s
  calc
    _ = |∫ z, (∑ j, B i j * (y j (t - sliceLag * s ^ 2) z - y j t q))
        ∂conjugateKernelMeasure g X.kernel t' x (t - sliceLag * s ^ 2)| := by rw [hrepro]
    _ ≤ ∫ z, |∑ j, B i j * (y j (t - sliceLag * s ^ 2) z - y j t q)|
        ∂conjugateKernelMeasure g X.kernel t' x (t - sliceLag * s ^ 2) :=
      abs_integral_le_integral_abs
    _ ≤ _ := htr
    _ ≤ (weightedKernelComparisonConstant 4 (1 / 4) 0 (-1) A sliceCoordinateTransport
        sliceCoordinateGap₀ sliceCoordinateGap₁ * Real.sqrt (Real.exp 3)) *
          Real.sqrt ((2 * sliceLag + 1) * s ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmom') hC0
    _ = sliceCoordinateConstant A * s := by
      rw [hroot]
      unfold sliceCoordinateConstant
      ring

end RicciFlow.Bamler.Structure
