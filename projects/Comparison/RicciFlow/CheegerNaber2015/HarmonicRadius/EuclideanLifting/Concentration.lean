/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.HolderAlgebra
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.LocalMass

/-! # Small integral and a uniform chart modulus force small values at moving centers -/

noncomputable section
open Set Metric MeasureTheory Filter Manifold
open scoped ENNReal NNReal ProbabilityTheory Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Integral.Measure

theorem exists_ball_oscillation_of_uniformHolderBound {n : ℕ} {T : Type*} {t : ℝ} (ht : 0 < t)
    {v : T → Coordinates n → ℝ} {α : ℝ≥0} (hα : 0 < α)
    (h : UniformHolderBound α (fun s (x : closedBall (0 : Coordinates n) t) => v s x))
    {ε : ℝ} (hε : 0 < ε) : ∃ b : ℝ, 0 < b ∧ b < t ∧
      ∀ s, ∀ x ∈ ball 0 b, |v s x - v s 0| < ε := by
  obtain ⟨_, C, _, hC⟩ := h
  let q (x : Coordinates n) := (C : ℝ) * dist x 0 ^ (α : ℝ)
  have hc : Continuous q := continuous_const.mul
    ((Real.continuous_rpow_const α.coe_nonneg).comp (continuous_id.dist continuous_const))
  have har : (α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
  have hq : q 0 = 0 := by simp [q, Real.zero_rpow har]
  obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually_lt_const
    (show q 0 < ε from hq ▸ hε))
  refine ⟨min d (t / 2), lt_min hd (half_pos ht), (min_le_right ..).trans_lt (half_lt_self ht),
    fun s x hx => ?_⟩
  have hx' : x ∈ closedBall (0 : Coordinates n) t :=
    ball_subset_closedBall (ball_subset_ball ((min_le_right ..).trans (half_lt_self ht).le) hx)
  have h0 : (0 : Coordinates n) ∈ closedBall 0 t := mem_closedBall_self ht.le
  have he := (hC s).dist_le ⟨x, hx'⟩ ⟨0, h0⟩
  exact he.trans_lt (hdb (ball_subset_ball (min_le_left ..) hx))

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    [∀ s, T2Space (TangentBundle (𝓡 n) (M s))] [∀ s, ConnectedSpace (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {p o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)}
private local instance (s : ℕ) : MeasurableSpace (M s) := borel (M s)
private local instance (s : ℕ) : BorelSpace (M s) := ⟨rfl⟩

theorem eventually_lt_at_moving_centers (hr : r ≤ 1)
    (h : ∀ s, IsEllipticChart (g s) (1 / 2) 2 (o s) r (φ s))
    (hcomp : ∀ s, RiemannianMetricComplete (g s))
    (hRic : ∀ s, RicciBoundedBelow (g s) (-((n - 1 : ℕ) : ℝ)))
    (ho : ∀ s, o s ∈ riemannianBallOf (g s) (p s) 4) (f : ∀ s, M s → ℝ)
    {t : ℝ} (ht : 0 < t) (htr : t < r) {α : ℝ≥0} (hα : 0 < α)
    (hF : UniformHolderBound α (fun s (x : closedBall (0 : Coordinates n) t) => f s (φ s x)))
    (hsmall : Tendsto (fun s => ∫⁻ x, ENNReal.ofReal (f s x)
      ∂(riemannianVolumeMeasure (𝓡 n) (M s) (g s))[|riemannianBallOf (g s) (p s) 8])
        atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in atTop, f s (o s) < ε := by
  obtain ⟨b, hb, hbt, hbF⟩ := exists_ball_oscillation_of_uniformHolderBound
    (v := fun s x => f s (φ s x)) ht hα hF (half_pos hε)
  let V := hyperbolicRadialVolume 1 (n - 1)
  let c := V (b * (1 / 2)) / V 12
  have hc : 0 < c := div_pos (hyperbolicRadialVolume_pos (by norm_num) (by positivity))
    (hyperbolicRadialVolume_pos (by norm_num) (by norm_num))
  have hlim := hsmall.eventually_lt_const (ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne' (ENNReal.ofReal_pos.mpr hc).ne')
  filter_upwards [hlim] with s hs
  by_contra! hn
  let S := riemannianBallOf (g s) (o s) (b * (1 / 2))
  let μ := (riemannianVolumeMeasure (𝓡 n) (M s) (g s))[|riemannianBallOf (g s) (p s) 8]
  have hS : MeasurableSet S :=
    (isOpen_lt (continuous_riemannianEDist (g s) (o s)) continuous_const).measurableSet
  have hvol : ENNReal.ofReal c ≤ μ S :=
    cond_volume_moving_ball_ge (g s) (hcomp s) (p s) (o s) (ho s) (hRic s)
      (by positivity) (by linarith)
  have hlow (y : M s) (hy : y ∈ S) : ε / 2 ≤ f s y := by
    have hx : riemannianEDistOf (g s) (φ s 0) y < ENNReal.ofReal (b * (1 / 2)) := by
      rw [(h s).chart.center]
      exact hy
    obtain ⟨x, hxb, rfl⟩ := ((h s).chart.mem_image_and_edist_symm_of_edist_lt (h s).ellipticity
      0 hb (by simpa using hbt.trans htr) hx).1
    have hos := abs_lt.mp (hbF s x hxb)
    rw [(h s).chart.center] at hos
    linarith
  apply (not_le_of_gt hs)
  calc
    _ ≤ ENNReal.ofReal (ε / 2) * μ S := mul_le_mul' le_rfl hvol
    _ = ∫⁻ _x in S, ENNReal.ofReal (ε / 2) ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in S, ENNReal.ofReal (f s x) ∂μ :=
      setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (hlow x hx)
    _ ≤ _ := setLIntegral_le_lintegral _ _

end DifferentialGeometry.HarmonicRadius
