/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210ChartPiece
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # `Box210ChartVolumeStatement`

Bamler II, Theorem 9.21 (a) (metric line), integrated on a compact set at shifted times; Bamler
III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.5293–5302.

`box210ChartVolume` proves `Box210ChartVolumeStatement`. With `h_k = ψ_k^* g^k_{t_k}`
(`localPullMetric`) and `ρ_k` the volume density of `h_k` against `g^∞_s`:

* the area formula for injective local isometries
  (`setLIntegral_image_of_injective_local_isometry`) and
  `riemannianVolumeMeasure_eq_withDensity` give the integral identity;
* `ρ_k = ρ(g^∞_s, g^∞_{t_k}) · ρ(g^∞_{t_k}, h_k)` (`riemannianVolumeDensity_mul`). The first
  factor is jointly continuous in `(t, x)` near `s` (`riemannianVolumeDensity_family_continuousOn`
  with the smoothness of the limit Ricci flow on a window `[a, b] ∋ s`), equal to `1` at `t = s`,
  hence uniformly close to `1` on `Q` for `t` near `s`. The second factor is close to `1` on `Q`
  because `metric_tendsto` (`m = 0`) on `[a, b]` bounds `|h_k(v, v) - g^∞_t(v, v)|` by a small
  multiple of `g^∞_t(v, v)` (`metricQuadFormDiff_le_metricDerivNorm`), and the volume density is
  then pinched (`riemannianVolumeDensity_bounds_of_quad`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

universe u v

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **The volume density is pinched by a quadratic-form comparison.** If
`|h(v, v) - g(v, v)| ≤ e g(v, v)` at `x` with `0 ≤ e < 1`, then the volume density of `h`
against `g` at `x` lies between `√((1 - e)^n)` and `√((1 + e)^n)`, `n = dim`. -/
theorem riemannianVolumeDensity_bounds_of_quad (g h : SmoothRiemannianMetric I M) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e < 1) (x : M)
    (hq : ∀ v : TangentSpace I x, |h.inner x v v - g.inner x v v| ≤ e * g.inner x v v) :
    Real.sqrt ((1 - e) ^ Module.finrank ℝ E) ≤ riemannianVolumeDensity g h x ∧
      riemannianVolumeDensity g h x ≤ Real.sqrt ((1 + e) ^ Module.finrank ℝ E) := by
  have h1e : 0 < 1 - e := by linarith
  refine ⟨?_, riemannianVolumeDensity_le_of_inner_le g h (by linarith) x fun v => by
    have := (abs_le.1 (hq v)).2
    linarith⟩
  have hlow := riemannianVolumeDensity_le_of_inner_le h g (inv_pos.2 h1e) x fun v => by
    rw [le_inv_mul_iff₀ h1e]
    have := (abs_le.1 (hq v)).1
    linarith
  rw [inv_pow, Real.sqrt_inv] at hlow
  have hA : 0 < Real.sqrt ((1 - e) ^ Module.finrank ℝ E) := Real.sqrt_pos.2 (pow_pos h1e _)
  have hd2 : 0 < riemannianVolumeDensity h g x := riemannianVolumeDensity_pos h g x
  have hprod := riemannianVolumeDensity_mul_swap g h x
  have hle : Real.sqrt ((1 - e) ^ Module.finrank ℝ E) * riemannianVolumeDensity h g x ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlow hA.le
    rwa [mul_inv_cancel₀ hA.ne'] at this
  exact le_of_mul_le_mul_right (hle.trans_eq hprod.symm) hd2

end Density

/-- Tolerances for the pinching: for `ε > 0` there is `0 < e < 1` with
`1 - ε ≤ √((1 - e)^n)` and `√((1 + e)^n) ≤ 1 + ε`. -/
theorem exists_pinching_tolerance (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℝ, 0 < e ∧ e < 1 ∧
    1 - ε ≤ Real.sqrt ((1 - e) ^ n) ∧ Real.sqrt ((1 + e) ^ n) ≤ 1 + ε := by
  have c1 : Continuous fun e : ℝ => Real.sqrt ((1 + e) ^ n) := by fun_prop
  have c2 : Continuous fun e : ℝ => Real.sqrt ((1 - e) ^ n) := by fun_prop
  have t1 : Tendsto (fun e : ℝ => Real.sqrt ((1 + e) ^ n)) (𝓝 0) (𝓝 1) := by
    simpa using c1.tendsto 0
  have t2 : Tendsto (fun e : ℝ => Real.sqrt ((1 - e) ^ n)) (𝓝 0) (𝓝 1) := by
    simpa using c2.tendsto 0
  have hev := (t1.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))).and
    (t2.eventually (Ioi_mem_nhds (show 1 - ε < (1 : ℝ) by linarith)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (r / 2) (1 / 2), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have hd : dist (min (r / 2) (1 / 2)) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) (by norm_num))]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨h1, h2⟩ := hball hd
  exact ⟨h2.le, h1.le⟩

/-- `|d₁ d₂ - 1| ≤ 3η` from `|d₁ - 1| ≤ η`, `|d₂ - 1| ≤ η`, `η ≤ 1`. -/
theorem abs_mul_sub_one_le_three {d₁ d₂ η : ℝ} (h₁ : |d₁ - 1| ≤ η) (h₂ : |d₂ - 1| ≤ η)
    (hη : η ≤ 1) : |d₁ * d₂ - 1| ≤ 3 * η := by
  have hd2 : |d₂| ≤ 2 := by
    have := abs_le.1 h₂
    rw [abs_le]
    constructor <;> linarith
  rw [show d₁ * d₂ - 1 = (d₁ - 1) * d₂ + (d₂ - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hη0 : 0 ≤ η := (abs_nonneg _).trans h₁
  nlinarith [abs_nonneg (d₁ - 1), abs_nonneg d₂]

attribute [local instance] borelOf

/-- **`Box210ChartVolumeStatement`** (Bamler II, Theorem 9.21 (a), metric line, integrated). -/
theorem box210ChartVolume : Box210ChartVolumeStatement.{u, v} := by
  intro I P A C J K s hs t ht Q hQ δ hδ
  have := borelSpace_borelOf K.lim.Carrier
  obtain ⟨a, b, hsab, habN, habT⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (mem_interior_iff_mem_nhds.1 hs)
  have hab : a ≤ b := hsab.1.trans hsab.2
  set η : ℝ := min (δ / 3) 1 with hηdef
  have hη0 : 0 < η := lt_min (by positivity) one_pos
  have hη3 : 3 * η ≤ δ := by
    have := min_le_left (δ / 3) 1
    linarith
  have hη1 : η ≤ 1 := min_le_right _ _
  obtain ⟨e, he0, he1, hlo, hhi⟩ := exists_pinching_tolerance K.lim.dim hη0
  -- the time factor `ρ(g^∞_s, g^∞_r)` is uniformly close to `1` on `Q` for `r` near `s`
  have hgs : RicciFlow.Geometry.Metric.Family.LocallySmoothOn K.lim.metric (Icc a b) :=
    K.lim.isRicciFlowOn.locallySmooth a (habT ⟨le_rfl, hab⟩) b (habT ⟨hab, le_rfl⟩) hab
  have hρc := riemannianVolumeDensity_family_continuousOn (K.lim.metric s) K.lim.metric
    fun α i j =>
      (chartGramMatrix_joint_contMDiffOn K.lim.metric (Icc a b) hgs.contMDiffOn α i j).continuousOn
  have hev : ∀ᶠ r in 𝓝 s, ∀ z ∈ Q,
      |riemannianVolumeDensity (K.lim.metric s) (K.lim.metric r) z - 1| < η := by
    refine hQ.eventually_forall_of_forall_eventually fun z _ => ?_
    have hc : ContinuousAt (fun q : ℝ × K.lim.Carrier =>
        riemannianVolumeDensity (K.lim.metric s) (K.lim.metric q.1) q.2) (s, z) :=
      hρc.continuousAt (prod_mem_nhds habN univ_mem)
    have hm : Metric.ball (1 : ℝ) η ∈
        𝓝 (riemannianVolumeDensity (K.lim.metric s) (K.lim.metric (s, z).1) (s, z).2) := by
      rw [riemannianVolumeDensity_self]
      exact Metric.ball_mem_nhds 1 hη0
    filter_upwards [hc.eventually hm] with q hq
    rw [Real.dist_eq] at hq
    exact hq
  have hε' : 0 < e / ((K.lim.dim : ℝ) + 1) := by positivity
  filter_upwards [K.eventually_embedding, ht.eventually habN, ht.eventually hev,
    K.metric_tendsto Q hQ a b habT 0 _ hε'] with k hemb htk hevk hmk
  obtain ⟨hn, hsup⟩ := hmk
  have := borelSpace_borelOf (K.chart k).Carrier
  set h := localPullMetric ((K.chart k).metric (t k)) (K.toCarrier k) hn with hhdef
  set g := K.lim.metric (t k) with hgdef
  have hρm : Measurable (riemannianVolumeDensity (K.lim.metric s) h) :=
    (riemannianVolumeDensity_contMDiff _ _).continuous.measurable
  refine ⟨riemannianVolumeDensity (K.lim.metric s) h, hρm,
    fun p => (riemannianVolumeDensity_pos _ _ p).le, ?_, ?_⟩
  · intro p hp
    rw [← riemannianVolumeDensity_mul (K.lim.metric s) g h p]
    have h1 : |riemannianVolumeDensity (K.lim.metric s) g p - 1| ≤ η := (hevk p hp).le
    have hd : metricDerivNorm 0 h g g p < e / ((K.lim.dim : ℝ) + 1) :=
      (derivNorm_le_sup hQ le_rfl h g g hp).trans_lt (hsup (t k) htk)
    have hd0 : 0 ≤ metricDerivNorm 0 h g g p := Real.sqrt_nonneg _
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 K.lim.dim) p) = K.lim.dim :=
      finrank_euclideanSpace_fin
    have hcoef : (K.lim.dim : ℝ) * metricDerivNorm 0 h g g p ≤ e := by
      have hn0 : (0 : ℝ) ≤ K.lim.dim := Nat.cast_nonneg _
      have h2 := mul_le_mul_of_nonneg_left hd.le hn0
      have h3 : (K.lim.dim : ℝ) * (e / ((K.lim.dim : ℝ) + 1)) ≤ e := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hq : ∀ w : TangentSpace (𝓡 K.lim.dim) p,
        |h.inner p w w - g.inner p w w| ≤ e * g.inner p w w := by
      intro w
      have hb := metricQuadFormDiff_le_metricDerivNorm h g g p w
      rw [hfin] at hb
      have hg0 : 0 ≤ g.inner p w w := by
        by_cases hw : w = 0
        · simp [hw]
        · exact (g.pos p w hw).le
      exact hb.trans (mul_le_mul_of_nonneg_right hcoef hg0)
    obtain ⟨hl, hu⟩ := riemannianVolumeDensity_bounds_of_quad g h he0.le he1 p hq
    rw [finrank_euclideanSpace_fin] at hl hu
    have h2 : |riemannianVolumeDensity g h p - 1| ≤ η :=
      abs_le.2 ⟨by linarith, by linarith⟩
    exact (abs_mul_sub_one_le_three h1 h2 hη1).trans hη3
  · intro B _ hB w hw
    have hψc : Continuous (K.toCarrier k) := hn.contMDiff.continuous
    rw [setLIntegral_image_of_injective_local_isometry h ((K.chart k).metric (t k))
        (K.toCarrier k) hn hemb.2.1 (fun x v w => localPullMetric_inner _ _ _ x v w) B w,
      riemannianVolumeMeasure_eq_withDensity (K.lim.metric s) h,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (f := fun x => ENNReal.ofReal (riemannianVolumeDensity (K.lim.metric s) h x))
        (g := fun x => w (K.toCarrier k x)) (ENNReal.measurable_ofReal.comp hρm)
        (hw.comp hψc.measurable) hB]
    refine setLIntegral_congr_fun hB fun p _ => ?_
    rw [Pi.mul_apply, mul_comm]

/-- **`Box210ChartPieceStatement`**, unconditionally: `box210ChartPiece_of_children` over
`box210ChartVolume`. -/
theorem box210ChartPiece : Box210ChartPieceStatement.{u, v} :=
  box210ChartPiece_of_children box210ChartVolume

end RicciFlow.Bamler.Structure
