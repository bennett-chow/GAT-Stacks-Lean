/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.DampedDyadicCylinderGain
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

/-- The actual positive damped subsolution obeys a normalized L2-to-pointwise
mean-value bound on the smaller ball, including both closed time faces. The
local smooth-test Sobolev inequality is the sole unproved geometric input.
The exponent dimension n>2 is independent of the manifold dimension. -/
theorem damped_ball_l2_mean_value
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
      (2 * (4 * C / (R - r) ^ 2 + 2 * timeCutoffDerivConstant / (c - a))) *
      Real.sqrt (L ^ Module.finrank ℝ E)))
    let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
    ∀ t ∈ Icc c b, ∀ x ∈ riemannianBallOf q o r,
      u t x ≤ Real.exp (∑' k, moserIterationCost (parabolicMoserDecay n)
        ((parabolicMoserDecay n * Real.log B + Real.log A) / 2)
        (Real.log 16 / 2) k) *
      ((∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2 ^ (2 : ℝ)
        ∂volume.prod (riemannianVolumeMeasure I M q)) / N) ^ (1 / 2 : ℝ) := by
  dsimp only
  let : NeZero n := ⟨by omega⟩
  have hν : (2 : ℝ) < n := by exact_mod_cast hn
  let γ := parabolicMoserGain n
  let K := (Real.sqrt (C ^ Module.finrank ℝ E) * L) *
    (2 * (4 * C / (R - r) ^ 2 + 2 * timeCutoffDerivConstant / (c - a))) *
    Real.sqrt (L ^ Module.finrank ℝ E)
  let B := max 1 ((S * (1 / 2 + κ * (b - a))) * N ^ (γ - 1) / T ^ γ)
  let A := max 1 (T * K)
  let μ : Measure (ℝ × M) := volume.prod (riemannianVolumeMeasure I M q)
  let V := Ioo c b ×ˢ riemannianBallOf q o r
  let Q := fun k => Icc (moserTimeLevel a c k) b ×ˢ
    riemannianClosedBallOf q o (moserUpperTimeLevel r R k)
  let f := fun z : ℝ × M => max (u z.1 z.2) 0
  have hfn (z : ℝ × M) : 0 ≤ f z := le_max_right _ _
  have hQ (k : ℕ) : Q k ⊆ Icc a b ×ˢ univ := fun z hz =>
    ⟨⟨(moserTimeLevel_le hac k).trans hz.1.1, hz.1.2⟩, mem_univ z.2⟩
  have hfQ (k : ℕ) : EqOn f (Function.uncurry u) (Q k) := fun z hz =>
    max_eq_left (hpos z.1 (hQ k hz).1 z.2).le
  have hVQ (k : ℕ) : V ⊆ Q k := by
    intro z hz
    refine ⟨⟨(moserTimeLevel_lt hac k).le.trans hz.1.1.le, hz.1.2.le⟩, ?_⟩
    exact hz.2.le.trans (ENNReal.ofReal_le_ofReal (moserUpperTimeLevel_lt hrR k).le)
  have hV : IsOpen V := isOpen_Ioo.prod
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q o)
      continuous_const)
  let := riemannianVolumeMeasure_isOpenPosMeasure q
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let : IsFiniteMeasure (μ.restrict V) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (lt_of_le_of_lt (measure_mono (show V ⊆ Icc a b ×ˢ
      riemannianClosedBallOf q o R by simpa [Q, moserTimeLevel_zero,
        moserUpperTimeLevel_zero] using hVQ 0)) (isCompact_Icc.prod hK).measure_lt_top))
  have hraw := damped_dyadic_cylinder_moment_gain q g hac hcb.le hg hC hL hθ hν hS hκ hU hsob
    o hr hrR hK hKU u du hu hdu hd hpos hlower hupper hheat hvol
  have hi (k : ℕ) : IntegrableOn (fun z => f z ^ parabolicMoserExponent n 2 k) (Q k) μ := by
    apply (hraw k).1.congr_fun _ (measurableSet_Icc.prod
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o _).measurableSet)
    intro z hz
    dsimp only
    rw [hfQ k hz]
    rfl
  have hm (k : ℕ) : (∫ z in Q k, f z ^ parabolicMoserExponent n 2 k ∂μ) =
      ∫ z in Q k, u z.1 z.2 ^ (2 * γ ^ k) ∂μ := by
    apply setIntegral_congr_fun (measurableSet_Icc.prod
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o _).measurableSet)
    intro z hz
    dsimp only
    rw [hfQ k hz]
    rfl
  have hKnon : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hL))
      (mul_nonneg (by norm_num) (add_nonneg
        (div_nonneg (mul_nonneg (by norm_num) hC.le) (sq_nonneg _))
        (div_nonneg (mul_nonneg (by norm_num) timeCutoffDerivConstant_nonneg)
          (sub_pos.mpr hac).le)))) (Real.sqrt_nonneg _)
  have hstep (k : ℕ) :
      (∫ z in Q (k + 1), f z ^ parabolicMoserExponent n 2 (k + 1) ∂μ) / N ≤
      B * ((A * 16 ^ k) * ((∫ z in Q k, f z ^ parabolicMoserExponent n 2 k ∂μ) / N)) ^ γ := by
    rw [hm (k + 1), hm k]
    have h := normalized_cylinder_exponent_gain (hraw k).2.1
      (mul_nonneg hKnon (pow_nonneg (by norm_num) k)) hN hT (hraw k).2.2
    have hmnon := div_nonneg (hraw k).2.1 hN.le
    have hbase := mul_nonneg (mul_nonneg hT.le (mul_nonneg hKnon
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) k))) hmnon
    have hbasele : (T * (K * 16 ^ k)) *
        ((∫ z in Q k, u z.1 z.2 ^ (2 * γ ^ k) ∂μ) / N) ≤
      ((A * 16 ^ k) * ((∫ z in Q k, u z.1 z.2 ^ (2 * γ ^ k) ∂μ) / N)) := by
      calc
        _ = ((T * K) * 16 ^ k) * _ := by
          dsimp only [γ, Q, μ, parabolicMoserGain]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 (T * K))
            (pow_nonneg (by norm_num) k)) hmnon
    exact h.trans (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow hbase hbasele
      (parabolicMoserGain_pos n).le) (Real.rpow_nonneg hbase _)
      (zero_le_one.trans (le_max_left _ _)))
  have hpoint := normalized_nested_moser_bound (f := f) hV n (by norm_num : (0 : ℝ) < 2) hN
    (le_max_left _ _) (le_max_left _ _) hVQ
    (fun z hz => ((hu.continuousOn.mono ((hVQ 0).trans (hQ 0))) z hz).max
      continuousWithinAt_const) hfn hi hstep
  have hpoint' : ∀ t ∈ Ioo c b, ∀ x ∈ riemannianBallOf q o r,
      u t x ≤ Real.exp (∑' k, moserIterationCost (parabolicMoserDecay n)
        ((parabolicMoserDecay n * Real.log B + Real.log A) / 2)
        (Real.log 16 / 2) k) *
      ((∫ z in Icc a b ×ˢ riemannianClosedBallOf q o R, u z.1 z.2 ^ (2 : ℝ) ∂μ) / N) ^
        (1 / 2 : ℝ) := by
    intro t ht x hx
    have h := hpoint (t, x) ⟨ht, hx⟩
    have he0 := hm 0
    simp only [parabolicMoserExponent_zero, pow_zero, mul_one, Q,
      moserTimeLevel_zero, moserUpperTimeLevel_zero] at he0
    simp only [Q, moserTimeLevel_zero, moserUpperTimeLevel_zero] at h
    rw [he0, hfQ 0 (hVQ 0 ⟨ht, hx⟩)] at h
    exact h
  intro t ht x hx
  have hcont : ContinuousOn (fun s => u s x) (Icc c b) :=
    hu.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨⟨hac.le.trans hs.1, hs.2⟩, mem_univ x⟩)
  exact le_on_closure (fun s hs => hpoint' s hs x hx)
    (by simpa only [closure_Ioo hcb.ne] using hcont) continuousOn_const
    (by simpa only [closure_Ioo hcb.ne] using ht)

end RicciFlow.Analysis.Parabolic
