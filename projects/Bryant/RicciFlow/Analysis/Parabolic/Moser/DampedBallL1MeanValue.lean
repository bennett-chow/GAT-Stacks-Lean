/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.DampedBallL2MeanValue
import RicciFlow.Analysis.Parabolic.Moser.CompactL1Absorption
import RicciFlow.Analysis.Parabolic.Moser.AbsorptionCylinderCosts
import RicciFlow.Analysis.Parabolic.Moser.NormalizedNestedIteration
import RicciFlow.Analysis.Parabolic.Moser.NormalizedCylinderGain
import RicciFlow.Analysis.Parabolic.Moser.CompactCylinderMoments
import RicciFlow.Analysis.Parabolic.Moser.DyadicCylinderCosts
import RicciFlow.Geometry.Metric.Distance.CompactBallCutoff
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff
import RicciFlow.Analysis.Parabolic.Moser.InnerCylinderMoment
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerReferenceEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.DampedPowerLocalEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactCutoffCost
import RicciFlow.Analysis.Parabolic.Energy.CutoffCost
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # Actual damped-power energy in the fixed reference geometry -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Analysis.Parabolic.Moser
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual positive damped PDE satisfies an L1 mean-value estimate on
the full smaller closed cylinder. Spatial and temporal gaps, metric comparison
and the dimension-safe local smooth-test Sobolev constant remain explicit; no
energy or supremum bound is assumed. -/
theorem damped_ball_l1_mean_value
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (n : ℕ) (hn : 2 < n) {a b c C L θ S κ N T : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hac : a < c) (hcb : c < b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ)
    (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂riemannianVolumeMeasure I M q) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
        S * ((∫ x, q.inner x (gradientFun q f x) (gradientFun q f x)
          ∂riemannianVolumeMeasure I M q) + κ * ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M q))
    (o : M) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (hKU : riemannianClosedBallOf q o R ⊆ U)
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    let γ := parabolicMoserGain n
    let A := max 1 (T * ((Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (64 * C / (R - r) ^ 2 + 4 * timeCutoffDerivConstant / (c - a))) *
      Real.sqrt (L ^ Module.finrank ℝ E)))
    let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
    let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
      (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
    let H := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
    ∀ t ∈ Icc c b, ∀ x ∈ riemannianClosedBallOf q o r,
      u t x ≤ D ^ 2 * H ^ 2 *
      ((∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2
        ∂volume.prod (riemannianVolumeMeasure I M q)) / N) := by
  dsimp only
  let : NeZero n := ⟨by omega⟩
  let γ := parabolicMoserGain n
  let K₀ := (Real.sqrt (C ^ Module.finrank ℝ E) * L) *
    (2 * (64 * C / (R - r) ^ 2 + 4 * timeCutoffDerivConstant / (c - a))) *
    Real.sqrt (L ^ Module.finrank ℝ E)
  let A := max 1 (T * K₀)
  let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
  let D := B ^ ((n : ℝ) / 4) * A ^ (((n : ℝ) + 2) / 4) *
    (16 : ℝ) ^ ((n : ℝ) * ((n : ℝ) + 2) / 8)
  let H' := (16 : ℝ) ^ (((n : ℝ) + 2) / 4)
  let a' := moserUpperTimeLevel a c
  let R' := moserTimeLevel r R
  let mid := fun k => (R' k + R' (k + 1)) / 2
  let Q := fun k => Icc (a' k) b ×ˢ riemannianClosedBallOf q o (R' k)
  let μ : Measure (ℝ × M) := volume.prod (riemannianVolumeMeasure I M q)
  have htime (k : ℕ) : Icc (a' k) b ⊆ Icc a b := fun _ ht =>
    ⟨(moserUpperTimeLevel_lt hac k).le.trans ht.1, ht.2⟩
  have htimeo (k : ℕ) : Ioo (a' k) b ⊆ Ioo a b := fun _ ht =>
    ⟨(moserUpperTimeLevel_lt hac k).trans ht.1, ht.2⟩
  have htb (k : ℕ) : a' k < b := (moserUpperTimeLevel_le hac k).trans_lt hcb
  have hR (k : ℕ) : r ≤ R' k := moserTimeLevel_le hrR k
  have hRR (k : ℕ) : R' k < R := moserTimeLevel_lt hrR k
  have hmid (k : ℕ) : R' k < mid k ∧ mid k < R' (k + 1) := by
    have h := moserTimeLevel_lt_succ hrR k
    dsimp [mid, R']
    constructor <;> linarith
  have hball (k : ℕ) : riemannianClosedBallOf q o (R' k) ⊆
      riemannianClosedBallOf q o R := fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hRR k).le)
  have hcompact (k : ℕ) : IsCompact (riemannianClosedBallOf q o (R' k)) :=
    hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (R' k)) (hball k)
  have hQK (k : ℕ) : Q k ⊆ Icc a b ×ˢ riemannianClosedBallOf q o R :=
    prod_mono (htime k) (hball k)
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hB) _)
      (Real.rpow_nonneg (zero_le_one.trans hA) _)) (Real.rpow_nonneg (by norm_num) _)
  have hH : 1 ≤ H' := Real.one_le_rpow (by norm_num) (by positivity)
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hstep (k : ℕ) (z : ℝ × M) (hz : z ∈ Q k) :
      u z.1 z.2 ≤ D * H' ^ k * ((∫ y in Q (k + 1), (u y.1 y.2) ^ 2 ∂μ) / N) ^ (1 / 2 : ℝ) := by
    have hpoint := damped_ball_l2_mean_value q g n hn hN hT
      (moserUpperTimeLevel_succ_lt hac k) (htb k) (hg.mono (htime (k + 1)))
      hC hL hθ hS hκ hU hsob o (hr.trans ((hR k).trans (hmid k).1.le))
      (hmid k).2 (hcompact (k + 1)) ((hball (k + 1)).trans hKU)
      u du (hu.mono (prod_mono (htime (k + 1)) Subset.rfl))
      (hdu.mono (prod_mono (htimeo (k + 1)) Subset.rfl))
      (fun t ht => hd t (htimeo (k + 1) ht)) (fun t ht => hpos t (htime (k + 1) ht))
      (fun t ht x hx => hlower t (htime (k + 1) ht) x (hball (k + 1) hx))
      (fun t ht x hx => hupper t (htime (k + 1) ht) x (hball (k + 1) hx))
      (fun t ht x hx => hheat t (htimeo (k + 1) ht) x (hball (k + 1) hx))
      (fun t ht x hx => hvol t (htimeo (k + 1) ht) x (hball (k + 1) hx)) z.1 hz.1
      (x := z.2) (hz.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
        (hr.trans_lt ((hR k).trans_lt (hmid k).1))).mpr (hmid k).1))
    let Ak := max 1 (T * ((Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (4 * C / (R' (k + 1) - mid k) ^ 2 +
        2 * timeCutoffDerivConstant / (a' k - a' (k + 1)))) *
      Real.sqrt (L ^ Module.finrank ℝ E)))
    let Bk := max 1 ((S * (1 / 2 + κ * (b - a' (k + 1)))) * N ^ (γ - 1) / T ^ γ)
    have hBB : Bk ≤ B := by
      apply max_le_max le_rfl
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hT.le _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN.le _)
      apply mul_le_mul_of_nonneg_left _ hS
      apply add_le_add_right
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (moserUpperTimeLevel_lt hac (k + 1)).le b) hκ
    have hcost := expanding_cylinder_cutoff_cost (r := r) (R := R) hac hC.le k
    have hAA : Ak ≤ A * 16 ^ k := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by norm_num))
      have hfac : 0 ≤ Real.sqrt (C ^ Module.finrank ℝ E) * L :=
        mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hL)
      have hc := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hfac)
          (Real.sqrt_nonneg (L ^ Module.finrank ℝ E))) hT.le
      have hfin := mul_le_mul_of_nonneg_right (le_max_right 1 (T * K₀))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) k)
      apply le_trans _ hfin
      simp only [inv_pow] at hc
      convert hc using 1 <;> dsimp only [K₀, R', a', mid] <;> ring_nf
    have hmult := l2_moser_cost_geometric_bound n (zero_lt_one.trans_le (le_max_left 1 _))
      (zero_lt_one.trans_le (le_max_left 1 _)) (zero_le_one.trans hB) (zero_le_one.trans hA)
      k hBB hAA
    have hmnon : 0 ≤ (∫ y in Q (k + 1), (u y.1 y.2) ^ 2 ∂μ) / N :=
      div_nonneg (integral_nonneg (fun y => sq_nonneg (u y.1 y.2))) hN.le
    simp only [Real.rpow_two] at hpoint
    exact hpoint.trans (mul_le_mul_of_nonneg_right hmult (Real.rpow_nonneg hmnon _))
  have hfinal := compact_l2_to_l1_absorption (isCompact_Icc.prod hK)
    (hu.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
    (fun z hz => (hpos z.1 hz.1 z.2).le)
    (fun k => measurableSet_Icc.prod (hcompact k).measurableSet) hQK hD hH hN hstep
  intro t ht x hx
  apply hfinal (t, x)
  simpa only [Q, a', R', moserTimeLevel_zero, moserUpperTimeLevel_zero, mem_prod] using
    And.intro ht hx

end RicciFlow.Analysis.Parabolic
