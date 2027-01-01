/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarReference
import RicciFlow.CheegerNaber2015.AlmostSplitting.FixedBalls
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.UniformPythagoreanComparison
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingRealErrors

/-!
# Local Pythagorean comparison for an original splitting coordinate

A calibrated edge has distance approximately its scalar displacement.
The other two edges then have nearly identical squared distance after
subtracting squared scalar displacement. All three vertices are prescribed.
-/

noncomputable section

open Bundle Set Manifold MeasureTheory Metric Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal NNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

private def triangleError (r s : ℝ) : ℝ :=
  2 * (Real.sqrt (1 + s) * max 1 (2 * r) * s +
    4 * r * Real.sqrt (4 * r * (9 * s) + 4 * r ^ 2 * s * (1 + s))) + 16 * r * (2 + s) * s

private theorem exists_triangle_step {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ s > 0, s ≤ r / 4 ∧ s ≤ 1 ∧ triangleError r s ≤ ε := by
  have halim : Continuous (triangleError r) := by unfold triangleError; fun_prop
  have h0 : triangleError r 0 = 0 := by norm_num [triangleError]
  obtain ⟨a, ha, hgood⟩ := Metric.eventually_nhds_iff.mp
    (halim.continuousAt.tendsto.eventually (gt_mem_nhds (by rwa [h0] : triangleError r 0 < ε)))
  let s := min (a / 2) (min (r / 4) 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsa : s < a := (min_le_left ..).trans_lt (by linarith)
  refine ⟨s, hs, (min_le_right ..).trans (min_le_left ..),
    (min_le_right ..).trans (min_le_right ..), (hgood (y := s) ?_).le⟩
  rwa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hs]

/-- Uniform Pythagorean comparison from a native splitting on a fixed
finite buffer. For a short scalar-calibrated edge y,z, squared residual
distances to every prescribed local observation point x agree up to ε. -/
theorem exists_pos_calibrated_triangle_tolerance
    (n : ℕ) (hn : 2 ≤ n) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (o : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      ∀ {k : ℕ} {u : Fin k → M → ℝ}, IsComponentSplittingOnBall g u o (10 * r) δ →
      ∀ (j : Fin k) (x y z : M), x ∈ riemannianClosedBallOf g o (r / 2) →
        y ∈ riemannianClosedBallOf g o (r / 2) → z ∈ riemannianClosedBallOf g o (r / 2) →
        let d := fun a b : M => (riemannianEDistOf g a b).toReal
        d y z ≤ |u j z - u j y| + δ →
        |(d x z ^ 2 - (u j z - u j x) ^ 2) - (d x y ^ 2 - (u j y - u j x) ^ 2)| ≤ ε := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  obtain ⟨s, hs, hsr, hs1, herror⟩ := exists_triangle_step hr hε
  let V := hyperbolicRadialVolume 1 (n - 1)
  let J := V (9 * r) / V r * (V (2 * r) / V s)
  let K (t : ℝ) := (2 : ℝ) ^ (n - 1) * Real.exp (1 * ((n - 1 : ℕ) : ℝ) * (2 * t)) * (2 * t)
  let H := 2 * K r * (2 * r + 12 * r * K (3 * r)) * J ^ 3
  let ζ := s / (|H| + 1)
  have hζ : 0 < ζ := div_pos hs (by positivity)
  have hsmall : 2 * K r * (2 * r + 12 * r * K (3 * r)) * ζ * J ^ 3 < s := by
    have he : ζ * (|H| + 1) = s := div_mul_cancel₀ _ (by positivity)
    calc
      _ = H * ζ := by dsimp [H]; ring
      _ ≤ |H| * ζ := mul_le_mul_of_nonneg_right (le_abs_self _) hζ.le
      _ < s := by nlinarith
  obtain ⟨θ, hθ, hrestrict⟩ := exists_pos_fixed_ball_splitting_restriction.{u} (I := 𝓡 n)
    (show 0 < 9 * r by positivity) (show 9 * r ≤ 10 * r by linarith)
    (show 0 < 9 * r * ζ by positivity)
  let δ := min θ (min (s / 3) (s / (r + 1)))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hdθ : δ ≤ θ := min_le_left ..
  have hds : δ ≤ s / 3 := (min_le_right ..).trans (min_le_left ..)
  have hd1 : δ ≤ 1 := by linarith
  have hdr : r * δ ≤ s := by
    have hh := (le_div_iff₀ (by positivity : 0 < r + 1)).mp
      (show δ ≤ s / (r + 1) from (min_le_right ..).trans (min_le_right ..))
    nlinarith
  refine ⟨δ, hd, hd1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o hRic k u hu j x y z hx hy hz
  dsimp only
  intro hcal
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Euc n) (fun x : M => TangentSpace (𝓡 n) x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : CompleteSpace M := hg.complete
  let : MetricSpace M := EMetricSpace.toMetricSpace (fun a b => riemannianEDistOf_ne_top g a b)
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hEnorm : IsMetricNorm g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓡 n) g x v
  have hlocal (S : Set M) : ricciBoundedBelowOn g S
      (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-1)) := by
    apply ricciBoundedBelowOn_of_global
    simpa using hRic
  have hu9 := hrestrict hg (hlocal _) (hu.mono hdθ)
  let f := u j
  have henergy : (∫ w, normSq0S g w 2 (hessTensorAt g f w)
      ∂(riemannianVolumeMeasure (𝓡 n) M g)[|riemannianBallOf g o (9 * r)]) ≤ ζ ^ 2 := by
    apply le_of_mul_le_mul_left (a := (9 * r) ^ 2) _ (by positivity)
    simpa only [mul_pow] using (hu9.real_error_bounds.2 j).2
  have hdxy (a b : M) : (riemannianEDistOf g a b).toReal = dist a b := rfl
  have hball (a b : M) (t : ℝ) : b ∈ riemannianBallOf g a t ↔ dist a b < t := by
    change edist a b < ENNReal.ofReal t ↔ _
    rw [edist_lt_ofReal]
  have hclosed (a : M) (ha : a ∈ riemannianClosedBallOf g o (r / 2)) : dist o a ≤ r / 2 := by
    change edist o a ≤ ENNReal.ofReal (r / 2) at ha
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at ha
  have hsub (a : M) (ha : a ∈ riemannianClosedBallOf g o (r / 2)) :
      ball a s ⊆ riemannianBallOf g o r := by
    intro w hw
    apply (hball _ _ _).mpr
    linarith [dist_triangle_right o w a, mem_ball.mp hw, hclosed a ha]
  have hsrBall (a : M) (ha : a ∈ riemannianClosedBallOf g o (r / 2)) :
      a ∈ riemannianBallOf g o r := hsub a ha (mem_ball_self hs)
  have hf := hu.smooth j
  obtain ⟨b, _, hblip, hbclose⟩ := exists_lipschitz_reference_of_ball_gradient_bound g hg o hr
    (by linarith : 3 * r < 10 * r) hd.le f (hf.of_le (by simp)) (hu.gradient j)
  have hbL : LipschitzOnWith 1 b (riemannianBallOf g o r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha w hw
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, hdxy] using hblip a ha w hw
  have hbnear (a : M) (ha : a ∈ riemannianBallOf g o r) : |f a - b a| ≤ s :=
    (hbclose a ha).trans hdr
  have hgrad (w : M) (hw : w ∈ riemannianBallOf g o (3 * r)) :
      g.inner w (gradFun g f w) (gradFun g f w) ≤ 1 + s := by
    have hh := hu.gradient j w (riemannianBallOf_mono g o (by linarith : 3 * r ≤ 10 * r) hw)
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
    have hnG : 0 ≤ g.inner w (gradFun g f w) (gradFun g f w) := normGradSqFun_nonneg g f w
    change Real.sqrt (g.inner w (gradFun g f w) (gradFun g f w)) ^ 2 ≤ (1 + δ) ^ 2 at he
    rw [Real.sq_sqrt hnG] at he
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hopen : IsOpen (riemannianBallOf g o (10 * r)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hinc : riemannianClosedBallOf g o (9 * r) ⊆ riemannianBallOf g o (10 * r) := fun _ hw =>
    hw.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have herr0 : 0 ≤ triangleError r s := by dsimp [triangleError]; positivity
  let D (a b : M) := dist a b ^ 2 - (f b - f a) ^ 2
  have hcomp (p z : M) (hp : p ∈ riemannianClosedBallOf g o (r / 2))
      (hz : z ∈ riemannianClosedBallOf g o (r / 2)) (h : dist p z - (b z - b p) ≤ 3 * s) :
      |D x z - D x p| ≤ triangleError r s := by
    have he := enorm_pythagorean_discrepancy_le_of_normalized_hessian_energy g hEnorm
      (by simpa using hn) o zero_le_one hr hs (by linarith : s ≤ 2 * r) x p z
      (hsub x hx) (hsub p hp) (hsub z hz) (by simpa only [one_pow] using hlocal _)
      hopen (hg.closedEBall_isCompact o (9 * r)) hinc
      (fun z ht => (show riemannianEDist (𝓡 n) o z < ENNReal.ofReal (9 * r) from ht).le) hf
      hs.le hs.le (by positivity : 0 ≤ 3 * s) hζ.le hgrad hbL hbnear h henergy
      (by simpa [J, K, V] using hsmall)
    dsimp only at he
    rw [Real.enorm_eq_ofReal_abs] at he
    apply (ENNReal.ofReal_le_ofReal_iff herr0).mp
    apply he.trans_eq
    dsimp only [triangleError]
    rw [show 9 * s = 3 * s + 4 * s + 2 * s by ring]
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
      ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hby := abs_le.mp (hbnear y (hsrBall y hy))
  have hbz := abs_le.mp (hbnear z (hsrBall z hz))
  change dist y z ≤ |f z - f y| + δ at hcal
  change |D x z - D x y| ≤ ε
  by_cases hsign : 0 ≤ f z - f y
  · rw [abs_of_nonneg hsign] at hcal
    exact (hcomp y z hy hz (by linarith)).trans herror
  · rw [abs_of_nonpos (not_le.mp hsign).le, dist_comm] at hcal
    rw [abs_sub_comm]
    exact (hcomp z y hz hy (by linarith)).trans herror

end DifferentialGeometry
