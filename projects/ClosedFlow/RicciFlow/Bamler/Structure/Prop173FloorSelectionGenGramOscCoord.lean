/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramOscTransport
import RicciFlow.Bamler.Structure.SliceChartCoordinateBound
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenShiftedSplittingGram

/-! # The transformed coordinates are bounded on the large ball, general dimension

Bamler III, arXiv:2009.03243v2, `Lem_splitting_map_HE_control_beyond`. The general-dimension
port of `sliceChartCoordinateBoundStatement`, on the large cylinder
`B_t(x, 19h/20) × [t - h²/16, t + h²/16]`, under the curvature-radius bound at radius
`39h/40`: there `|Rm| ≤ (39h/40)⁻²` and `|Ric| ≤ n² |Rm| ≤ 2n²/h²`.

The proof is that of dimension four: the second moment of `ŷᵢ` at the reference time
`t - Λh²` is `≤ (2Λ + 1)h²`; every cylinder point has kernel `W1`-close to the pole kernel at
`t - h²/8` (`gramOsc_cylinder_wasserstein_le_gen`); the native two-pole comparison
(`integral_abs_le_common_reference_kernel_l2_of_scalar_floor_budget_gen`) transfers the second
moment to an `L¹` bound; heat reproduction evaluates the coordinate. The lag is
`Λ = 2 + 24 Lip_n²`, and `η ≤ 1/(4(n+1)Λ)` makes the waiting-time scalar floor
`-n/(2(η⁻¹ - Λ)h²)` at least `-1/((Λ - 1/8)h²)`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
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

/-- The reference lag `Λ_n = 2 + 24 Lip_n²`; the reference time is `t - Λ_n h²`. -/
def gramOscLagGen (n : ℕ) : ℝ := 2 + 24 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2

theorem two_le_gramOscLagGen (n : ℕ) : 2 ≤ gramOscLagGen n := by
  unfold gramOscLagGen
  nlinarith only [sq_nonneg (kernelProfileLipschitz n 1 (-1) : ℝ)]

/-- The `W1` scale coefficient of the comparison. -/
def gramOscCoordTransportGen (n : ℕ) : ℝ≥0 :=
  (gramOscTransportConstGen n / Real.sqrt (gramOscLagGen n - 1 / 8)).toNNReal

/-- The waiting-gap coefficient of the pole. -/
def gramOscCoordGap₀Gen (n : ℕ) : ℝ≥0 := ((1 / 8) / (gramOscLagGen n - 1 / 8)).toNNReal

/-- The waiting-gap coefficient of the cylinder point. -/
def gramOscCoordGap₁Gen (n : ℕ) : ℝ≥0 := ((3 / 16) / (gramOscLagGen n - 1 / 8)).toNNReal

/-- The coordinate bound constant `C(n, Y)`. -/
def gramOscCoordConstGen (n : ℕ) (A : ℝ) : ℝ :=
  (weightedKernelComparisonConstant n (1 / 4) 0 (-1) A (gramOscCoordTransportGen n)
    (gramOscCoordGap₀Gen n) (gramOscCoordGap₁Gen n) *
      Real.sqrt (Real.exp (((n : ℝ) + 2) / 2))) * Real.sqrt (2 * gramOscLagGen n + 1)

theorem gramOscCoordConstGen_pos (n : ℕ) (A : ℝ) : 0 < gramOscCoordConstGen n A := by
  unfold gramOscCoordConstGen
  have := weightedKernelComparisonConstant_pos n (1 / 4) 0 (-1) A (gramOscCoordTransportGen n)
    (gramOscCoordGap₀Gen n) (gramOscCoordGap₁Gen n)
  have h2 : 0 < 2 * gramOscLagGen n + 1 := by linarith only [two_le_gramOscLagGen n]
  positivity

/-- The tolerance threshold `1/(4(n+1)Λ_n)`. -/
def gramOscCoordEtaGen (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 1) * gramOscLagGen n)

theorem gramOscCoordEtaGen_pos (n : ℕ) : 0 < gramOscCoordEtaGen n := by
  have := two_le_gramOscLagGen n
  unfold gramOscCoordEtaGen
  have : 0 < gramOscLagGen n := by linarith
  positivity

/-- On the curvature-radius ball of radius `39h/40` the Ricci tensor is at most `2n²/h²`. -/
theorem gramOsc_ricci_le_gen {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) {x : X.data.M} {t h : ℝ}
    (hh : 0 < h) (hrad : IsCurvatureRadius X.data.S x t (39 * h / 40)) {r : ℝ}
    (hr : r ∈ X.domain.carrier) (hrt : |r - t| ≤ (39 * h / 40) ^ 2) {y : X.data.M}
    (hy : riemannianEDistOf (X.data.S.base.metric t) x y < ENNReal.ofReal (39 * h / 40)) :
    Real.sqrt (normSq0S (X.data.S.base.metric r) y 2 (X.data.S.ricciAt r y)) ≤
      2 * (Module.finrank ℝ E : ℝ) ^ 2 / h ^ 2 := by
  have h1 := hrad.2 r hr hrt y hy
  have h2 := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
    X.data.S.base.metric X.domain r y
  have h3 : Real.sqrt (normSq0S (X.data.S.base.metric r) y 2 (X.data.S.ricciAt r y)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (X.data.S.base.metric r) y 4 (X.data.S.base.rm04 r y)) := h2
  have he : (39 * h / 40)⁻¹ ^ 2 ≤ 2 / h ^ 2 := by
    rw [inv_pow, div_pow, inv_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_nonneg h]
  have hN : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by positivity
  calc
    _ ≤ _ := h3
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (2 / h ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans he) hN
    _ = _ := by ring

/-- **`Lem_splitting_map_HE_control_beyond` on the large cylinder, dimension `n`.** -/
theorem gramOscCoordBoundGen {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : 0 < Module.finrank ℝ E) (A : ℝ)
    (X : ClosedUnitRicciSource.{u} E) {δ : ℝ} {k : ℕ} {y : Fin k → ℝ → X.data.M → ℝ}
    (htime : X.time = 0) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {q : X.data.M} {t η s : ℝ} (B : Matrix (Fin k) (Fin k) ℝ)
    (ht : t ∈ Icc (-2 : ℝ) (-1))
    (hη : η ∈ Ioc (0 : ℝ) (gramOscCoordEtaGen (Module.finrank ℝ E)))
    (hs : s ∈ Ioc (0 : ℝ) (1 / 10))
    (hkst : X.kernelStart ≤ splittingStart t η s)
    (hst0 : splittingStart 0 δ 1 ≤ splittingStart t η s)
    (hend : t + s ^ 2 ≤ splittingEnd 0 δ 1)
    (hrad : IsCurvatureRadius X.data.S q t (39 * s / 40))
    (hent : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η s) t q)
    (hv : IsStrongSplittingMap X.data.S.base.metric X.kernel t η s q
      (splittingLinearAction B (poleShiftedCoordinates y t q)))
    (i : Fin k) {t' : ℝ} {x : X.data.M} (ht' : t' ∈ Icc (t - s ^ 2 / 16) (t + s ^ 2 / 16))
    (hx : riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (19 * s / 20)) :
    |splittingLinearAction B (poleShiftedCoordinates y t q) i t' x| ≤
      gramOscCoordConstGen (Module.finrank ℝ E) A * s := by
  set n := Module.finrank ℝ E with hndef
  set Λ := gramOscLagGen n with hΛset
  have hΛ : 2 ≤ Λ := two_le_gramOscLagGen n
  let g := X.data.S.base.metric
  have hΛdef : Λ = 2 + 24 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 := rfl
  have hLip : 0 ≤ (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 := sq_nonneg _
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs2 : 0 < s ^ 2 := by have := hs.1; positivity
  have hs2le : s ^ 2 ≤ 1 / 100 := by nlinarith only [hs.1, hs.2]
  have hΛpos : 0 < Λ := by linarith only [hΛ]
  have hηΛ : η * (4 * ((n : ℝ) + 1) * Λ) ≤ 1 := by
    have h := hη.2
    unfold gramOscCoordEtaGen at h
    rwa [le_div_iff₀ (by positivity)] at h
  have hηinv : 4 * ((n : ℝ) + 1) * Λ ≤ η⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hη.1]
    linarith only [hηΛ]
  have hηsliceLag : η * (4 * Λ) ≤ 1 := by
    nlinarith only [hηΛ, hη.1, hΛpos, hnn]
  have hη14 : 4 * η ≤ 1 := by nlinarith only [hηsliceLag, hΛ, hη.1]
  have hkey : 4 * (Λ * s ^ 2) ≤ η⁻¹ * s ^ 2 := by
    have := mul_le_mul_of_nonneg_right hηinv hs2.le
    nlinarith only [this, mul_nonneg (mul_nonneg hnn hΛpos.le) hs2.le]
  have hΛs : 2 * s ^ 2 ≤ Λ * s ^ 2 := mul_le_mul_of_nonneg_right hΛ hs2.le
  have hkst' : X.kernelStart ≤ t - η⁻¹ * s ^ 2 := hkst
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [g, htime] using X.isKernel
  have hg : MetricFamilyLocallySmoothOn g X.kernelStart 0 :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo X.kernelStart 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have ht'0 : t' ≤ 0 := by linarith only [ht.2, ht'.2, hs2le]
  have hasσ : X.kernelStart ≤ t - Λ * s ^ 2 := by linarith only [hkst', hkey, hΛs, hs2]
  have hσu : t - Λ * s ^ 2 < t - s ^ 2 / 8 := by linarith only [hΛs, hs2]
  have hut : t - s ^ 2 / 8 ≤ t := by linarith only [hs2]
  have hut' : t - s ^ 2 / 8 ≤ t' := by linarith only [ht'.1, hs2]
  have hσt' : t - Λ * s ^ 2 < t' := by linarith only [ht'.1, hΛs, hs2]
  -- the Ricci bound near the cylinder point
  have hRicBall : ∀ r ∈ Icc (t - s ^ 2 / 8) (t + s ^ 2 / 16), ∀ w,
      riemannianEDistOf (g t) x w < ENNReal.ofReal (s / 40) →
        Real.sqrt (normSq0S (g r) w 2 (X.data.S.ricciAt r w)) ≤ 2 * (n : ℝ) ^ 2 / s ^ 2 := by
    intro r hr w hw
    refine gramOsc_ricci_le_gen X hs.1 hrad
      (hcarrier ⟨by linarith only [hkst', hkey, hΛs, hs2, hr.1],
        by linarith only [hr.2, ht.2, hs2le]⟩) ?_ ?_
    · rw [abs_le]
      constructor <;> nlinarith only [hr.1, hr.2, hs2]
    · calc riemannianEDistOf (g t) q w
          ≤ riemannianEDistOf (g t) q x + riemannianEDistOf (g t) x w :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (19 * s / 20) + ENNReal.ofReal (s / 40) := ENNReal.add_lt_add hx hw
        _ = ENNReal.ofReal (39 * s / 40) := by
            rw [← ENNReal.ofReal_add (by linarith only [hs.1]) (by linarith only [hs.1])]
            congr 1
            ring
  -- the cylinder point is transported close to the pole
  have hW0 := gramOsc_cylinder_wasserstein_le_gen X.data.S
    X.data.isSolution hK hg hcarrier hflow (t' := t') hn hs.1 hRicBall hx
    (by linarith only [hkst', hkey, hΛs, hs2]) (by linarith only [ht.2, hs2le])
    ⟨by linarith only [ht'.1], by linarith only [ht'.2]⟩
  have hgap : 0 < Λ - 1 / 8 := by linarith only [hΛ]
  have hsqgap : 0 < Real.sqrt (Λ - 1 / 8) := Real.sqrt_pos.mpr hgap
  have hD : (gramOscCoordTransportGen n : ℝ) =
      gramOscTransportConstGen n / Real.sqrt (Λ - 1 / 8) :=
    Real.coe_toNNReal _ (div_nonneg (gramOscTransportConstGen_pos n).le hsqgap.le)
  have hsq : Real.sqrt (t - s ^ 2 / 8 - (t - Λ * s ^ 2)) =
      Real.sqrt (Λ - 1 / 8) * s := by
    rw [show t - s ^ 2 / 8 - (t - Λ * s ^ 2) = (Λ - 1 / 8) * s ^ 2 by ring,
      Real.sqrt_mul hgap.le, Real.sqrt_sq hs.1.le]
  have hW : (riemannianWassersteinOne (g (t - s ^ 2 / 8))
      (conjugateKernelProbability g X.kernel hK (hasσ.trans hσu.le) hut ht0 q)
      (conjugateKernelProbability g X.kernel hK (hasσ.trans hσu.le) hut' ht'0 x)).toReal ≤
        gramOscCoordTransportGen n * Real.sqrt (t - s ^ 2 / 8 - (t - Λ * s ^ 2)) := by
    refine hW0.trans (le_of_eq ?_)
    rw [hD, hsq, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ s hsqgap.ne']
  -- waiting-time scalar floor at the reference time
  have hRnorm (z : X.data.M) : -1 / (t - s ^ 2 / 8 - (t - Λ * s ^ 2)) ≤
      metricScalarAt (g (t - Λ * s ^ 2)) z := by
    have hab : t - η⁻¹ * s ^ 2 < t - Λ * s ^ 2 := by linarith only [hkey, hΛs, hs2]
    have hR := scalar_curvature_ge_neg_dim_div_two_time_of_complete X.data.S X.data.isSolution
      hab (fun r hr => hcarrier ⟨hkst'.trans hr.1, hr.2.trans (by linarith only [ht0, hΛs, hs2])⟩)
      (fun r hr => hflow ⟨hkst'.trans_lt hr.1, hr.2.trans_le (by linarith only [ht0, hΛs, hs2])⟩)
      (fun r _ => RiemannianMetricComplete.of_compact (X.data.S.base.metric r)) z
    change -(n : ℝ) / (2 * (t - Λ * s ^ 2 - (t - η⁻¹ * s ^ 2))) ≤
      metricScalarAt (g (t - Λ * s ^ 2)) z at hR
    refine le_trans ?_ hR
    have hA0 : 0 < t - s ^ 2 / 8 - (t - Λ * s ^ 2) := by linarith only [hσu]
    have hB0 : 0 < 2 * (t - Λ * s ^ 2 - (t - η⁻¹ * s ^ 2)) := by linarith only [hab]
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hB0 hA0]
    have h1 := mul_le_mul_of_nonneg_right hηinv hs2.le
    nlinarith only [h1, mul_nonneg (mul_nonneg hnn hΛpos.le) hs2.le, mul_nonneg hnn hs2.le,
      hΛs, hs2]
  -- the pole entropy at age Λ s²
  have hN : -A ≤ pointedNashEntropy g X.kernel (t - Λ * s ^ 2) t q := by
    have hm := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution hK hg ht0
      (fun r hr => hflow ⟨hr.1, hr.2.trans_le ht0⟩)
      (fun r hr => hcarrier ⟨hr.1, hr.2.trans ht0⟩) hn q
    have hh := hm (show Λ * s ^ 2 ∈ Ioc 0 (t - X.kernelStart) from
        ⟨by positivity, by linarith only [hkst', hkey, hΛs, hs2]⟩)
      (show η⁻¹ * s ^ 2 ∈ Ioc 0 (t - X.kernelStart) from
        ⟨by have := hη.1; positivity, by linarith only [hkst']⟩)
      (by linarith only [hkey, hΛs, hs2])
    exact hent.trans hh
  -- the second moment at the reference time
  have hε : Λ⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr hΛpos, inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hΛinv : Λ⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hΛ
  have hηε : η ≤ Λ⁻¹ / 2 := by
    rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity)]
    nlinarith only [hηsliceLag, hη.1]
  have hσband : t - Λ * s ^ 2 ∈
      Icc (splittingStart t Λ⁻¹ s) (splittingEnd t Λ⁻¹ s) := by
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
      (t - Λ * s ^ 2) z ^ 2 ∂conjugateKernelMeasure g X.kernel t q (t - Λ * s ^ 2)) ≤
        (2 * Λ + 1) * s ^ 2 := by
    have hh := (abs_le.mp hmom).2
    have h4 := mul_le_mul_of_nonneg_right hη14 hs2.le
    linarith only [hh, h4]
  -- heat reproduction of the original coordinates
  have hband0 {r : ℝ} (hr1 : t - η⁻¹ * s ^ 2 ≤ r) (hr2 : r ≤ t + s ^ 2) :
      r ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) :=
    ⟨hst0.trans hr1, hr2.trans hend⟩
  have hσ0 := hband0 (r := t - Λ * s ^ 2) (by linarith only [hkey, hΛs, hs2])
    (by linarith only [hΛs, hs2])
  have hrepro := hy.centered_row_action_eq_integral_of_le hK hasσ hσ0
    (hband0 (by linarith only [ht'.1, hkey, hΛs, hs2]) (by linarith only [ht'.2, hs2]))
    hσt' ht'0 B (fun j => y j t q) i x
  have hc (j : Fin k) : Continuous (y j (t - Λ * s ^ 2)) :=
    continuousOn_univ.mp ((hy.smooth j).continuousOn.uncurry_left _ hσ0)
  have hψ : Continuous (fun z => ∑ j, B i j * (y j (t - Λ * s ^ 2) z - y j t q)) := by
    fun_prop
  -- the scale-free transfer
  have hsmall : 32 * (((1 - (1 / 4 : ℝ)) / (1 - 0)) / (1 - (1 - (1 / 4 : ℝ)) / (1 - 0))) *
      (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 * gramOscCoordGap₁Gen n ≤ 1 := by
    have hL1 : (gramOscCoordGap₁Gen n : ℝ) = (3 / 16) / (Λ - 1 / 8) :=
      Real.coe_toNNReal _ (div_nonneg (by norm_num) hgap.le)
    rw [hL1]
    have h96 : (32 : ℝ) * (((1 - (1 / 4 : ℝ)) / (1 - 0)) / (1 - (1 - (1 / 4 : ℝ)) / (1 - 0))) =
      96 := by norm_num
    rw [h96, show (96 : ℝ) * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 *
        (3 / 16 / (Λ - 1 / 8)) =
          18 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2 / (Λ - 1 / 8) by ring,
      div_le_one hgap]
    linarith only [hΛdef, hLip]
  have hL0 : t - (t - s ^ 2 / 8) ≤
      gramOscCoordGap₀Gen n * (t - s ^ 2 / 8 - (t - Λ * s ^ 2)) := by
    have hL : (gramOscCoordGap₀Gen n : ℝ) = (1 / 8) / (Λ - 1 / 8) :=
      Real.coe_toNNReal _ (div_nonneg (by norm_num) hgap.le)
    rw [hL, show t - s ^ 2 / 8 - (t - Λ * s ^ 2) = (Λ - 1 / 8) * s ^ 2 by ring]
    have he : 1 / 8 / (Λ - 1 / 8) * ((Λ - 1 / 8) * s ^ 2) = 1 / 8 * s ^ 2 := by
      rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hgap.ne']
    linarith only [he]
  have hL1 : t' - (t - s ^ 2 / 8) ≤
      gramOscCoordGap₁Gen n * (t - s ^ 2 / 8 - (t - Λ * s ^ 2)) := by
    have hL : (gramOscCoordGap₁Gen n : ℝ) = (3 / 16) / (Λ - 1 / 8) :=
      Real.coe_toNNReal _ (div_nonneg (by norm_num) hgap.le)
    rw [hL, show t - s ^ 2 / 8 - (t - Λ * s ^ 2) = (Λ - 1 / 8) * s ^ 2 by ring]
    have he : 3 / 16 / (Λ - 1 / 8) * ((Λ - 1 / 8) * s ^ 2) = 3 / 16 * s ^ 2 := by
      rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hgap.ne']
    linarith only [he, ht'.2]
  have hbudget : (t - (t - Λ * s ^ 2)) * (1 / (t - s ^ 2 / 8 - (t - Λ * s ^ 2))) ≤ 2 := by
    have hA0 : 0 < t - s ^ 2 / 8 - (t - Λ * s ^ 2) := by linarith only [hσu]
    rw [mul_one_div, div_le_iff₀ hA0]
    linarith only [hΛs, hs2]
  have hRκ (z : X.data.M) : -(1 / (t - s ^ 2 / 8 - (t - Λ * s ^ 2))) ≤
      metricScalarAt (g (t - Λ * s ^ 2)) z := by
    rw [← neg_div]
    exact hRnorm z
  have htr := integral_abs_le_common_reference_kernel_l2_of_scalar_floor_budget_gen hn A
    (gramOscCoordTransportGen n) (gramOscCoordGap₀Gen n) (gramOscCoordGap₁Gen n) hsmall
    X.data.S X.data.isSolution hK hg hflow hcarrier hasσ hσu hut hut' ht0 ht'0
    hbudget q x hRnorm hRκ hN hL0 hL1 hW _ hψ
  have hC0 : 0 ≤ weightedKernelComparisonConstant n (1 / 4) 0 (-1) A
      (gramOscCoordTransportGen n) (gramOscCoordGap₀Gen n) (gramOscCoordGap₁Gen n) *
        Real.sqrt (Real.exp (((n : ℝ) + 2) / 2)) :=
    mul_nonneg (weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _).le (Real.sqrt_nonneg _)
  have hroot : Real.sqrt ((2 * Λ + 1) * s ^ 2) = Real.sqrt (2 * Λ + 1) * s := by
    rw [Real.sqrt_mul (by linarith only [hΛ]), Real.sqrt_sq hs.1.le]
  change |∑ j, B i j * (y j t' x - y j t q)| ≤ gramOscCoordConstGen n A * s
  calc
    _ = |∫ z, (∑ j, B i j * (y j (t - Λ * s ^ 2) z - y j t q))
        ∂conjugateKernelMeasure g X.kernel t' x (t - Λ * s ^ 2)| := by rw [hrepro]
    _ ≤ ∫ z, |∑ j, B i j * (y j (t - Λ * s ^ 2) z - y j t q)|
        ∂conjugateKernelMeasure g X.kernel t' x (t - Λ * s ^ 2) :=
      abs_integral_le_integral_abs
    _ ≤ _ := htr
    _ ≤ (weightedKernelComparisonConstant n (1 / 4) 0 (-1) A (gramOscCoordTransportGen n)
        (gramOscCoordGap₀Gen n) (gramOscCoordGap₁Gen n) *
          Real.sqrt (Real.exp (((n : ℝ) + 2) / 2))) *
          Real.sqrt ((2 * Λ + 1) * s ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmom') hC0
    _ = gramOscCoordConstGen n A * s := by
      rw [hroot]
      unfold gramOscCoordConstGen
      ring

end RicciFlow.Bamler.Structure
