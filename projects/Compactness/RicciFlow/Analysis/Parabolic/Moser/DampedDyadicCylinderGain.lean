/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Moser.DampedBallCylinderGain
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

/-- The actual positive damped PDE produces all moments and the geometric
recurrence on one explicit nested-cylinder sequence. All energy, cutoff and
integrability inputs are discharged; the local smooth-test Sobolev inequality
remains the stated geometric input. -/
theorem damped_dyadic_cylinder_moment_gain
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c C L θ ν S κ : ℝ} (hac : a < c) (hcb : c ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ)
    (hν : 2 < ν) (hS : 0 ≤ S) (hκ : 0 ≤ κ) {U : Set M} (hU : IsOpen U)
    (hsob : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ U →
      (∫ x, |f x| ^ (2 * ν / (ν - 2)) ∂riemannianVolumeMeasure I M q) ^ ((ν - 2) / ν) ≤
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
    let γ := 1 + 2 / ν
    let A := (Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (4 * C / (R - r) ^ 2 + 2 * timeCutoffDerivConstant / (c - a))) *
      Real.sqrt (L ^ Module.finrank ℝ E)
    let Q := fun k => Icc (moserTimeLevel a c k) b ×ˢ
      riemannianClosedBallOf q o (moserUpperTimeLevel r R k)
    let m := fun k => ∫ z in Q k, u z.1 z.2 ^ (2 * γ ^ k)
      ∂volume.prod (riemannianVolumeMeasure I M q)
    ∀ k : ℕ, IntegrableOn (fun z : ℝ × M => u z.1 z.2 ^ (2 * γ ^ k)) (Q k)
        (volume.prod (riemannianVolumeMeasure I M q)) ∧ 0 ≤ m k ∧
      m (k + 1) ≤ S * (1 / 2 + κ * (b - a)) * ((A * 16 ^ k) * m k) ^ γ := by
  dsimp only
  let γ : ℝ := 1 + 2 / ν
  let a' := moserTimeLevel a c
  let R' := moserUpperTimeLevel r R
  have hab : a ≤ b := hac.le.trans hcb
  have hγ : 1 ≤ γ := by
    dsimp [γ]
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (show 0 ≤ ν by linarith)]
  have hγpos : 0 < γ := zero_lt_one.trans_le hγ
  have hat (k : ℕ) : a ≤ a' k := moserTimeLevel_le hac k
  have htb (k : ℕ) : a' k ≤ b := (moserTimeLevel_lt hac k).le.trans hcb
  have hR (k : ℕ) : R' k ≤ R := moserUpperTimeLevel_le hrR k
  have hr' (k : ℕ) : 0 ≤ R' k := hr.trans (moserUpperTimeLevel_lt hrR k).le
  have hball (k : ℕ) : riemannianClosedBallOf q o (R' k) ⊆
      riemannianClosedBallOf q o R := fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hR k))
  have hcompact (k : ℕ) : IsCompact (riemannianClosedBallOf q o (R' k)) :=
    hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (R' k)) (hball k)
  have htime (k : ℕ) : Icc (a' k) b ⊆ Icc a b := fun _ ht => ⟨(hat k).trans ht.1, ht.2⟩
  have htimeo (k : ℕ) : Ioo (a' k) b ⊆ Ioo a b := fun _ ht =>
    ⟨(hat k).trans_lt ht.1, ht.2⟩
  have hm (k : ℕ) := compact_cylinder_power_integral q (htb k)
    (show 0 ≤ 2 * γ ^ k by positivity) (hcompact k)
    (hu.continuousOn.mono (fun z hz => ⟨htime k hz.1, mem_univ z.2⟩))
  intro k
  have hp : 1 ≤ γ ^ k := one_le_pow₀ hγ
  have hpnon : 0 ≤ γ ^ k := (zero_lt_one.trans_le hp).le
  have hstep := damped_ball_cylinder_gain q g (moserTimeLevel_lt_succ hac k) (htb (k + 1))
    (hg.mono (htime k)) hC hL hp hθ hν hS hκ hU hsob o (hr' (k + 1))
    (moserUpperTimeLevel_succ_lt hrR k) (hcompact k) ((hball k).trans hKU)
    u du (hu.mono (prod_mono (htime k) Subset.rfl))
    (hdu.mono (prod_mono (htimeo k) Subset.rfl))
    (fun t ht => hd t (htimeo k ht)) (fun t ht => hpos t (htime k ht))
    (fun t ht x hx => hlower t (htime k ht) x (hball k hx))
    (fun t ht x hx => hupper t (htime k ht) x (hball k hx))
    (fun t ht x hx => hheat t (htimeo k ht) x (hball k hx))
    (fun t ht x hx => hvol t (htimeo k ht) x (hball k hx))
  have hexp : γ ^ k * (2 + 4 / ν) = 2 * γ ^ (k + 1) := by
    rw [pow_succ]; dsimp [γ]; ring
  rw [hexp] at hstep
  have hmass : (∫ t in a' k..b, ∫ x in riemannianClosedBallOf q o (R' k),
      (u t x ^ (γ ^ k)) ^ 2 ∂riemannianVolumeMeasure I M q) =
      ∫ z in Icc (a' k) b ×ˢ riemannianClosedBallOf q o (R' k), u z.1 z.2 ^ (2 * γ ^ k)
        ∂volume.prod (riemannianVolumeMeasure I M q) := by
    rw [(hm k).2]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t
    intro ht
    rw [uIoc_of_le (htb k)] at ht
    apply setIntegral_congr_fun (hcompact k).measurableSet
    intro x _
    dsimp only
    rw [← Real.rpow_natCast (u t x ^ (γ ^ k)) 2,
      ← Real.rpow_mul (hpos t (htime k ⟨ht.1.le, ht.2⟩) x).le]
    congr 1
    ring
  rw [hmass] at hstep
  have hnon : 0 ≤ ∫ z in Icc (a' k) b ×ˢ riemannianClosedBallOf q o (R' k),
      u z.1 z.2 ^ (2 * γ ^ k) ∂volume.prod (riemannianVolumeMeasure I M q) := by
    apply setIntegral_nonneg (measurableSet_Icc.prod (hcompact k).measurableSet)
    intro z hz
    exact Real.rpow_nonneg (hpos z.1 (htime k hz.1) z.2).le _
  refine ⟨(hm k).1, hnon, hstep.2.trans ?_⟩
  have hcost := dyadic_cylinder_cutoff_cost (r := r) (R := R) hac hC.le k
  have hfac : 0 ≤ Real.sqrt (C ^ Module.finrank ℝ E) * L :=
    mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hL)
  have hcost' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hfac)
      (Real.sqrt_nonneg (L ^ Module.finrank ℝ E))) hnon
  have hbase : 0 ≤ (Real.sqrt (C ^ Module.finrank ℝ E) * L) *
      (2 * (C * (R' k - R' (k + 1))⁻¹ ^ 2 +
        timeCutoffDerivConstant / (a' (k + 1) - a' k))) *
      Real.sqrt (L ^ Module.finrank ℝ E) *
      (∫ z in Icc (a' k) b ×ˢ riemannianClosedBallOf q o (R' k), u z.1 z.2 ^ (2 * γ ^ k)
        ∂volume.prod (riemannianVolumeMeasure I M q)) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg hfac ?_) (Real.sqrt_nonneg _)) hnon
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hC.le (sq_nonneg _))
      (div_nonneg timeCutoffDerivConstant_nonneg (sub_pos.mpr (moserTimeLevel_lt_succ hac k)).le))
  have hcoef : S * (1 / 2 + κ * (b - a' k)) ≤ S * (1 / 2 + κ * (b - a)) :=
    mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (hat k) b) hκ) _) hS
  have hh := mul_le_mul hcoef (Real.rpow_le_rpow hbase hcost' hγpos.le)
    (Real.rpow_nonneg hbase _) (mul_nonneg hS (by positivity : 0 ≤ 1 / 2 + κ * (b - a)))
  dsimp only [γ, a', R'] at hh ⊢
  convert hh using 1
  ring_nf

end RicciFlow.Analysis.Parabolic
