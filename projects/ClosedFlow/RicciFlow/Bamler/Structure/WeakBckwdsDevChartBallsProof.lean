/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPointChildren
import RicciFlow.Bamler.Structure.HLimGenChartArea
import RicciFlow.Bamler.Structure.ChartsControlledChartProof
import RicciFlow.Analysis.Manifold.PullbackSegmentDistance

/-! # Child (1c) of Claim `Cl_x_p_i_existence`: chart points give distance and volume

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7230–7231. Proof of the frozen `WeakBckwdsDevChartBallsStatement`
(`WeakBckwdsDevFarPointChildren.lean`).

Eventually `B̄(0, R + 1) ⊆ Uᵢ` and the chart coefficients are within `1 / (2n)` of `δ_ab`
there (`EuclideanChartsConverge`, `m = 0`), so `½ |v|² ≤ ψᵢ^* g_{Tᵢ}(v, v) ≤ (3/2) |v|²`
(`abs_bilinear_sub_norm_sq_le`). Along segments this gives `d_{Tᵢ}(ψᵢ a, ψᵢ b) ≤ (5/4)|b - a|`
(`riemannianEDistOf_le_of_pullbackMetric_segment`), hence `d_{Tᵢ}(xᵢ, ψᵢ zₖ) ≤ 2R + 1` and
`ψᵢ(B̄(zₖ, 1/2)) ⊆ B_{Tᵢ}(ψᵢ zₖ, 1)`. The closed balls `B̄(zₖ, 1/2)` are disjoint
(separation `2`), so their images are disjoint (`ψᵢ` injective on `Uᵢ`), compact, and each has
volume at least `c = 2^{-n/2} vol(B̄(0, 1/2))` (`lintegral_le_image_of_le_pullbackGen`).
Uses only `charts` of `WeakBckwdsRowHyps`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The volume constant of child (1c): `2^{-n/2} vol(B̄(0, 1/2))` in `ℝⁿ`. -/
def weakBckwdsDevBallConst (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ ((n : ℝ) / 2) *
    (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))).toReal

theorem weakBckwdsDevBallConst_pos (n : ℕ) : 0 < weakBckwdsDevBallConst n := by
  unfold weakBckwdsDevBallConst
  refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (ENNReal.toReal_pos ?_ ?_)
  · exact (measure_closedBall_pos volume _ (by norm_num)).ne'
  · exact measure_closedBall_lt_top.ne

omit [FiniteDimensional ℝ E] in
/-- Coefficients within `1 / (2n)` of `δ_ab` give `½ |v|² ≤ χ^* g(v, v) ≤ (3/2) |v|²`. -/
theorem weakBckwdsDev_pullback_bounds {n : ℕ} (hn : 0 < n) {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (χ : EuclideanSpace ℝ (Fin n) → M) (x : EuclideanSpace ℝ (Fin n))
    (hcoef : ∀ a b : Fin n, |g.inner (χ x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) χ x (EuclideanSpace.single a 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) χ x (EuclideanSpace.single b 1)) -
      (if a = b then 1 else 0)| ≤ 1 / (2 * n))
    (v : EuclideanSpace ℝ (Fin n)) :
    1 / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients g χ x v v ∧
      pullbackMetricCoefficients g χ x v v ≤ 3 / 2 * ‖v‖ ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := abs_bilinear_sub_norm_sq_le (pullbackMetricCoefficients g χ x)
    (div_pos one_pos (mul_pos two_pos hnR)).le (fun a b => hcoef a b) v
  have e : (n : ℝ) * (1 / (2 * n)) * ‖v‖ ^ 2 = 1 / 2 * ‖v‖ ^ 2 := by
    field_simp
  rw [e] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor <;> linarith

/-- Along a segment where `χ^* g ≤ (3/2) δ`, `d_g(χ a, χ b) ≤ (5/4) |b - a|`. -/
theorem weakBckwdsDev_edist_le {n : ℕ} (X : ClosedUnitRicciSource.{u} E)
    {χ : EuclideanSpace ℝ (Fin n) → X.data.M} {U S : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hχ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ χ U)
    (hSU : S ⊆ U) (hup : ∀ x ∈ S, ∀ v,
      pullbackMetricCoefficients (X.data.S.base.metric X.time) χ x v v ≤ 3 / 2 * ‖v‖ ^ 2)
    {a b : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ a b ⊆ S) :
    riemannianEDistOf (X.data.S.base.metric X.time) (χ a) (χ b) ≤
      ENNReal.ofReal (5 / 4 * ‖b - a‖) := by
  have hd := RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment
    (X.data.S.base.metric X.time) hU (hχ.of_le (by norm_num)) (hseg.trans hSU) (Λ := 3 / 2)
    (by norm_num) fun w hw => hup w (hseg hw) (b - a)
  refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs : Real.sqrt (3 / 2) ≤ 5 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

/-- **Child (1c) for one row.** If `B̄(0, R + 1) ⊆ U`, `χ` is smooth and injective on `U` with
`χ 0 = x`, and `½ δ ≤ χ^* g_T ≤ (3/2) δ` on `B̄(0, R + 1)`, then `2`-separated points of
`B̄(0, R)` have `d_T(x, χ zₖ) ≤ 2R + 1` and unit balls of total volume at least `c N`. -/
theorem weakBckwdsDev_chartBalls_row {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (X : ClosedUnitRicciSource.{u} E) {χ : EuclideanSpace ℝ (Fin n) → X.data.M}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ χ U) (hinj : InjOn χ U)
    (hp : χ 0 = X.data.basepoint) {R : ℝ}
    (hKU : closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) ⊆ U)
    (hcoef : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1), ∀ v,
      1 / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients (X.data.S.base.metric X.time) χ x v v ∧
      pullbackMetricCoefficients (X.data.S.base.metric X.time) χ x v v ≤ 3 / 2 * ‖v‖ ^ 2)
    (N : ℕ) (z : Fin N → EuclideanSpace ℝ (Fin n)) (hz : ∀ k, ‖z k‖ ≤ R)
    (hsep : ∀ k l, k ≠ l → 2 ≤ ‖z k - z l‖) :
    (∀ k, weakBckwdsDevDist X X.time X.data.basepoint (χ (z k)) ≤ 2 * R + 1) ∧
      ENNReal.ofReal (weakBckwdsDevBallConst n * N) ≤
        sliceVolume X.data.S.base.metric X.time
          {w | ∃ k, weakBckwdsDevDist X X.time (χ (z k)) w < 1} := by
  let g := X.data.S.base.metric X.time
  let K := closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)
  have hup : ∀ x ∈ K, ∀ v, pullbackMetricCoefficients g χ x v v ≤ 3 / 2 * ‖v‖ ^ 2 :=
    fun x hx v => (hcoef x hx v).2
  -- the distance bound
  refine ⟨fun k => ?_, ?_⟩
  · have hR : 0 ≤ R := (norm_nonneg _).trans (hz k)
    have hzK : z k ∈ K := mem_closedBall_zero_iff.mpr (by linarith [hz k])
    have hseg : segment ℝ 0 (z k) ⊆ K :=
      (convex_closedBall _ _).segment_subset (mem_closedBall_self (by linarith)) hzK
    have hd := weakBckwdsDev_edist_le X hU hχ hKU hup hseg
    rw [hp, sub_zero] at hd
    unfold weakBckwdsDevDist
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) (hd.trans (ENNReal.ofReal_le_ofReal ?_))
    linarith [hz k]
  -- the volume bound
  let B : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun k => closedBall (z k) (1 / 2)
  have hBK : ∀ k, B k ⊆ K := by
    intro k w hw
    have hw' : ‖w - z k‖ ≤ 1 / 2 := by
      rw [← dist_eq_norm]
      exact hw
    have h1 : ‖w‖ ≤ ‖w - z k‖ + ‖z k‖ := norm_le_norm_sub_add _ _
    exact mem_closedBall_zero_iff.mpr (by linarith [hz k])
  have hsub : (⋃ k, χ '' B k) ⊆ {w | ∃ k, weakBckwdsDevDist X X.time (χ (z k)) w < 1} := by
    intro y hy
    obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.mp hy
    refine ⟨k, ?_⟩
    have hw' : ‖w - z k‖ ≤ 1 / 2 := by
      rw [← dist_eq_norm]
      exact hw
    have hseg : segment ℝ (z k) w ⊆ K :=
      ((convex_closedBall _ _).segment_subset (mem_closedBall_self (by norm_num)) hw).trans
        (hBK k)
    have hd := weakBckwdsDev_edist_le X hU hχ hKU hup hseg
    unfold weakBckwdsDevDist
    have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hd
    linarith
  have hmeas : ∀ k, MeasurableSet (χ '' B k) := fun k =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      (hχ.continuousOn.mono ((hBK k).trans hKU))).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun k => χ '' B k) := by
    intro k l hkl
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hba : b = a := hinj (hKU (hBK l hb)) (hKU (hBK k ha)) hab
    subst hba
    have ha' : ‖b - z k‖ ≤ 1 / 2 := by
      rw [← dist_eq_norm]
      exact ha
    have hb' : ‖b - z l‖ ≤ 1 / 2 := by
      rw [← dist_eq_norm]
      exact hb
    have h1 := norm_sub_le_norm_sub_add_norm_sub (z k) b (z l)
    rw [norm_sub_rev (z k) b] at h1
    linarith [hsep k l hkl]
  have hvolk : ∀ k, ENNReal.ofReal (weakBckwdsDevBallConst n) ≤
      sliceVolume X.data.S.base.metric X.time (χ '' B k) := by
    intro k
    have h := lintegral_le_image_of_le_pullbackGen hdim g hU measurableSet_closedBall
      ((hBK k).trans hKU) (hχ.of_le (by norm_num)) (hinj.mono ((hBK k).trans hKU))
      (lam := 1 / 2) (by norm_num) (fun w hw v => (hcoef w (hBK k hw) v).1)
      (φ := fun _ => (1 : ℝ≥0∞)) measurable_const
    simp only [setLIntegral_const, one_mul] at h
    rw [Measure.addHaar_closedBall_center] at h
    unfold weakBckwdsDevBallConst
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
    exact h
  calc ENNReal.ofReal (weakBckwdsDevBallConst n * N)
      = ∑ _k : Fin N, ENNReal.ofReal (weakBckwdsDevBallConst n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (weakBckwdsDevBallConst_pos n).le, ENNReal.ofReal_natCast,
          mul_comm]
    _ ≤ ∑ k : Fin N, sliceVolume X.data.S.base.metric X.time (χ '' B k) :=
        Finset.sum_le_sum fun k _ => hvolk k
    _ = sliceVolume X.data.S.base.metric X.time (⋃ k, χ '' B k) := by
        rw [measure_iUnion hdisj hmeas, tsum_fintype]
    _ ≤ _ := measure_mono hsub

/-- **Child (1c) proved: chart points give distance control and volume** (Bamler III,
lines 7230–7231). -/
theorem weakBckwdsDevChartBalls : WeakBckwdsDevChartBallsStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hc := hrows.charts
  refine ⟨weakBckwdsDevBallConst n, weakBckwdsDevBallConst_pos n, fun R => ?_⟩
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) :=
    isCompact_closedBall _ _
  filter_upwards [hc.2.1 _ hK, hc.2.2.2 _ hK 0 (1 / (2 * n)) (div_pos one_pos
    (mul_pos two_pos hnR))] with i hKU hC0
  refine fun N z hz hsep => weakBckwdsDev_chartBalls_row hdim (X i) (hc.1 i).1
    (hc.2.2.1 i).1 (hc.2.2.1 i).2.1 (hc.1 i).2.2 hKU (fun x hx v => ?_) N z hz hsep
  refine weakBckwdsDev_pullback_bounds hn _ _ _ (fun a b => ?_) v
  have h := hC0 x hx a b
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h

end RicciFlow.Bamler.Structure
