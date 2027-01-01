/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Geometry.Flow.RicciFlow.MovingBall
import RicciFlow.Geometry.Metric.BallCollar
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Original-domain spatial and temporal curvature collars

A genuine radius on a terminal closed ball produces a larger terminal ball and
extends the time window in both directions, intersected with the original flow
domain. The spatial margin is explicit and independent of the original ball
radius. Zero original radius and a single center time are permitted.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff ENNReal Topology

namespace DifferentialGeometry.PDE.RicciFlow

/-- The explicit spatial margin from a genuine radius and a closed time slab. -/
def curvatureRadiusCollarWidth (n : ℕ) (r theta b : ℝ) : ℝ :=
  Real.exp (-((n : ℝ) ^ 2 * r⁻¹ ^ 2 * (b - theta))) * (r / 2)

/-- Every positive genuine radius gives a strictly positive collar width. -/
theorem curvatureRadiusCollarWidth_pos (n : ℕ) {r theta b : ℝ} (hr : 0 < r) :
    0 < curvatureRadiusCollarWidth n r theta b :=
  mul_pos (Real.exp_pos _) (half_pos hr)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] {D : RealTimeInterval}

/-- Genuine radii on a terminal closed ball give a strictly enlarged OPEN ball
on a two-sided extended time window, always inside the original carrier.
The original spatial radius may be zero and theta may equal b. -/
theorem curvDerivNorm_zero_le_on_enlarged_ball_of_curvatureRadius
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (O : M) {theta b A r : ℝ} (htb : theta ≤ b) (hA : 0 ≤ A) (hr : 0 < r)
    (hcarrier : Icc theta b ⊆ D.carrier) (hregular : Ioo theta b ⊆ D.regular)
    (hrad : ∀ t ∈ Icc theta b,
      ∀ q ∈ riemannianClosedBallOf (S.base.metric b) O A,
        IsCurvatureRadius S q t r) :
    ∀ v ∈ D.carrier, v ∈ Icc (theta - r ^ 2) (b + r ^ 2) →
      ∀ z ∈ riemannianBallOf (S.base.metric b) O
          (A + curvatureRadiusCollarWidth (Module.finrank ℝ E) r theta b),
        curvDerivNorm 0 (S.base.metric v) z ≤ r⁻¹ ^ 2 := by
  intro v hv hvtime z hz
  let d := curvatureRadiusCollarWidth (Module.finrank ℝ E) r theta b
  have hd : 0 < d := curvatureRadiusCollarWidth_pos _ hr
  change riemannianEDistOf (S.base.metric b) O z < ENNReal.ofReal (A + d) at hz
  obtain ⟨q, hq, hqz⟩ :=
    exists_near_closed_ball_of_mem_enlarged_ball (S.base.metric b) O z hA hd hz
  have hqball : q ∈ riemannianClosedBallOf (S.base.metric b) O A := hq
  have half_lt : ENNReal.ofReal (r / 2) < ENNReal.ofReal r :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr)
  have hRic (t : ℝ) (ht : t ∈ Icc theta b) (y : M)
      (hy : riemannianEDistOf (S.base.metric t) q y ≤ ENNReal.ofReal (r / 2))
      (w : TangentSpace I y) :
      |ricciTensor (S.base.metric t) y w w| ≤
        ((Module.finrank ℝ E : ℝ) ^ 2 * r⁻¹ ^ 2) * (S.base.metric t).inner y w w := by
    have hb := (hrad t ht q hqball).2 t (hcarrier ht)
      (by simpa only [sub_self, abs_zero] using sq_nonneg r) y (hy.trans_lt half_lt)
    exact (ricci_quadratic_form_le_dim_sq_rm S t y w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
        (metric_inner_self_nonneg _ _ _))
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨gamma, hgamma0, hgamma1, hgamma, hlength⟩ :=
    exists_riemannianPathELength_lt (S.base.metric b) q z _ hqz
  have hstay := path_stays_in_moving_ball S hS
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (half_pos hr) q hcarrier hregular
    (continuousOn_edist_of_compact_flow S hS hcarrier hregular q) hRic gamma
    (.of_contMDiffOn hgamma.contMDiffOn) hgamma0 hlength
  have hnear (t : ℝ) (ht : t ∈ Icc theta b) :
      riemannianEDistOf (S.base.metric t) q z < ENNReal.ofReal r := by
    have hh := hstay t ht 1 ⟨zero_le_one, le_rfl⟩
    rw [hgamma1] at hh
    exact hh.trans half_lt
  change Real.sqrt (normSq0S (S.base.metric v) z 4 (S.base.rm04 v z)) ≤ r⁻¹ ^ 2
  by_cases hvtheta : v < theta
  · apply (hrad theta ⟨le_rfl, htb⟩ q hqball).2 v hv _ z
      (hnear theta ⟨le_rfl, htb⟩)
    rw [abs_of_nonpos (sub_nonpos.mpr hvtheta.le)]
    linarith [hvtime.1]
  · by_cases hbv : b < v
    · apply (hrad b ⟨htb, le_rfl⟩ q hqball).2 v hv _ z
        (hnear b ⟨htb, le_rfl⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr hbv.le)]
      linarith [hvtime.2]
    · have ht : v ∈ Icc theta b := ⟨le_of_not_gt hvtheta, le_of_not_gt hbv⟩
      exact (hrad v ht q hqball).2 v hv
        (by simpa only [sub_self, abs_zero] using sq_nonneg r) z (hnear v ht)

/-- A half-width spatial buffer gives a closed-ball collar, including the
actual squared curvature bound used by local flow extraction. -/
theorem curvDerivNorm_zero_le_on_closed_collar_of_curvatureRadius
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (O : M) {theta b A r : ℝ} (htb : theta ≤ b) (hA : 0 ≤ A) (hr : 0 < r)
    (hcarrier : Icc theta b ⊆ D.carrier) (hregular : Ioo theta b ⊆ D.regular)
    (hrad : ∀ t ∈ Icc theta b,
      ∀ q ∈ riemannianClosedBallOf (S.base.metric b) O A,
        IsCurvatureRadius S q t r) :
    ∀ v ∈ D.carrier, v ∈ Icc (theta - r ^ 2) (b + r ^ 2) →
      ∀ z ∈ riemannianClosedBallOf (S.base.metric b) O
          (A + curvatureRadiusCollarWidth (Module.finrank ℝ E) r theta b / 2),
        curvDerivNorm 0 (S.base.metric v) z ≤ r⁻¹ ^ 2 ∧
        curvDerivNormSq 0 (S.base.metric v) z ≤ (r⁻¹ ^ 2) ^ 2 := by
  intro v hv hvt z hz
  have hd := curvatureRadiusCollarWidth_pos (Module.finrank ℝ E) (theta := theta)
    (b := b) hr
  have hsmall : A + curvatureRadiusCollarWidth (Module.finrank ℝ E) r theta b / 2 <
      A + curvatureRadiusCollarWidth (Module.finrank ℝ E) r theta b := by linarith
  have hlarge : 0 < A + curvatureRadiusCollarWidth (Module.finrank ℝ E) r theta b :=
    add_pos_of_nonneg_of_pos hA hd
  have hzopen : z ∈ riemannianBallOf (S.base.metric b) O
      (A + curvatureRadiusCollarWidth (Module.finrank ℝ E) r theta b) :=
    hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hlarge).mpr hsmall)
  have hb := curvDerivNorm_zero_le_on_enlarged_ball_of_curvatureRadius
    S hS O htb hA hr hcarrier hregular hrad v hv hvt z hzopen
  exact ⟨hb, (Real.sqrt_le_iff.mp hb).2⟩

end DifferentialGeometry.PDE.RicciFlow
