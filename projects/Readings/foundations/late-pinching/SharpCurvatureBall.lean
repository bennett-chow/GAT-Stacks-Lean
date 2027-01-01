import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import DifferentialGeometry.Geometry.Curvature.OperatorScaling
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciLowerBound
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Convergence
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import Mathlib.Topology.Algebra.Order.Field
import DifferentialGeometry.Geometry.Metric.Distance.Ball

section
/-!
# Hamilton–Ivey pinching below the square-root-time scale
The logarithmic Hamilton–Ivey inequality gives an explicit threshold on the
rescaled age of a three-dimensional Ricci flow. Its negative curvature then
has an arbitrarily small lower bound in curvature units wherever the rescaled
scalar curvature is bounded above.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.LatePinching

universe u

/-- A sufficient age, in the units of the rescaled metric, for the negative
part of the doubled least eigenvalue to be smaller than ε. -/
def ageThreshold (B ε : ℝ) : ℝ := Real.exp (4+B/ε)/ε

/-- The quantitative logarithmic argument concerns the actual fixed
Hamilton–Ivey region, with the convention that ν is twice the least curvature
operator eigenvalue. Once its rescaled age is large, -ν < ε. -/
theorem negative_eigenvalue_below_of_age {a R ν B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) (hold : ageThreshold B ε ≤ a)
    (hpin : (R, ν) ∈ fixedHamiltonIveyRegion a) (hscalar : R ≤ B) :
    -ν < ε := by
  by_contra! hneg
  have harg := (div_le_iff₀ hε).mp hold
  have ha : 0 < a := (div_pos (Real.exp_pos _) hε).trans_le hold
  have hpos : 0 < -ν := hε.trans_le hneg
  have hlog : 4+B/ε ≤ Real.log (a*(-ν)) :=
    (Real.le_log_iff_exp_le (mul_pos ha hpos)).mpr
      (harg.trans (mul_le_mul_of_nonneg_left hneg ha.le))
  have hbar : (-ν)*(Real.log (a*(-ν))-3) ≤ R := by
    rcases hpin with hn | hbar
    · linarith
    · exact hbar
  have hprod : ε*(1+B/ε) ≤ (-ν)*(Real.log (a*(-ν))-3) :=
    mul_le_mul hneg (by linarith) (by positivity) hpos.le
  have hid : ε*(1+B/ε) = ε+B := by field_simp
  linarith

/-- Metric scaling multiplies the age in the fixed Hamilton–Ivey region by the
same factor and divides both the scalar and the doubled eigenvalue by it. -/
theorem fixed_region_scaled {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) (a Q : ℝ) (hQ : 0 < Q) (h : InFixedHamiltonIveyRegion g a x) :
    InFixedHamiltonIveyRegion (scaleMetric Q hQ g) (Q * a) x := by
  rw [inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion] at h ⊢
  rw [metricScalarAt_scaleMetric,
    DifferentialGeometry.Geometry.Curvature.leastCurvatureOperatorEigenvalueAt_scaleMetric]
  rw [← mul_div_assoc]
  simpa only [div_eq_mul_inv, mul_comm Q⁻¹] using
    (mem_fixedHamiltonIveyRegion_scale_iff hQ a _ _).mpr h

/-- An explicit lower bound on every two-plane, and on the whole curvature
operator, in the normalized metric. The scalar upper bound is measured in that
same metric. This applies to a metric ball point by point with uniform B. -/
theorem scaled_operator_and_sectional_lower {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) {a Q B ε : ℝ} (hQ : 0 < Q) (hB : 0 ≤ B) (hε : 0 < ε)
    (hold : ageThreshold B ε ≤ Q * a) (hpin : InFixedHamiltonIveyRegion g a x)
    (hR : metricScalarAt (scaleMetric Q hQ g) x ≤ B) :
    let G := scaleMetric Q hQ g
    curvatureOperatorLowerBoundAt G x (metricAlgebraicCurvatureTensorAt G x) (ε/2) ∧
      SectionalBoundedBelowAt G x (-(ε/2)) := by
  intro G
  have pin := fixed_region_scaled g x a Q hQ hpin
  have hp := (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion G (Q * a) x).mp pin
  have hneg := negative_eigenvalue_below_of_age hB hε hold hp hR
  obtain ⟨basis,horth⟩ := exists_orthonormalBasisAt G x
    (show Module.finrank ℝ ThreeSpace = 3 by simp)
  have hop : curvatureOperatorLowerBoundAt G x (metricAlgebraicCurvatureTensorAt G x) (ε/2) :=
    (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le basis horth).mpr
      (by linarith only [hneg])
  exact ⟨hop, sectionalBoundedBelowAt_of_curvatureOperatorLowerBoundAt G x hop⟩

/-- If the starting radius divided by √t tends to zero, the dimensionless
pinching age at scale r tends to infinity, even if the physical scale grows to infinity. -/
theorem age_tends_to_infinity_below_time_scale {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (t r : ℕ → ℝ) (ht : ∀ i, 0 < t i) (hr : ∀ i, 0 < r i)
    (hrelative : Tendsto (fun i => r i / Real.sqrt (t i)) atTop (𝓝 0)) :
    Tendsto (fun i => ((r i)^2)⁻¹*(a₀+t i)) atTop atTop := by
  have hsquare : Tendsto (fun i => (r i / Real.sqrt (t i))^2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hrelative.pow 2,
      Eventually.of_forall (fun i => sq_pos_of_pos (div_pos (hr i) (Real.sqrt_pos.mpr (ht i))))⟩
  have h := tendsto_inv_nhdsGT_zero.comp hsquare
  apply tendsto_atTop_mono (fun i => ?_) h
  change ((r i / Real.sqrt (t i))^2)⁻¹ ≤ _
  rw [div_pow,Real.sq_sqrt (ht i).le,inv_div]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha₀) (inv_nonneg.mpr (sq_nonneg _))


/-- The comparison maps may land in different closed surgical stages. The
rescaled age tends to infinity, and the pulled-back metrics converge in C² on
a compact subset of their common domain. Every point of this subset therefore
has nonnegative curvature operator in the limit. C² convergence supplies the
required local scalar bound as well as convergence of the curvature tensors. -/
theorem nonnegative_limit_at_diverging_age
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (P : ℕ → OrientedThreeStage.{u}) (g : ∀ i, (P i).Metric)
    (f : ∀ i, M → (P i).Carrier)
    (hf : ∀ i, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f i))
    (a Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    (hpin : ∀ᶠ i in atTop, ∀ z : M, InFixedHamiltonIveyRegion (g i) (a i) (f i z))
    (hage : Tendsto (fun i => Q i*a i) atTop atTop)
    (gLimit gRef : SmoothRiemannianMetric ThreeModel M) (K : Set M) (hK : IsCompact K)
    (hconv : MetricCPConvergenceOn K 2
      (fun i => localPullMetric (scaleMetric (Q i) (hQ i) (g i)) (f i) (hf i)) gLimit gRef) :
    ∀ x ∈ K, metricAlgebraicCurvatureTensorAt gLimit x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := ThreeModel) := by
  intro x hx
  let G := fun i => localPullMetric (scaleMetric (Q i) (hQ i) (g i)) (f i) (hf i)
  let R := metricScalarAt gLimit x
  let B := |R|+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hR := hconv.tendsto_metricScalarAt_sub_of_eventually_mem hK
    (Eventually.of_forall (fun _ : ℕ => hx))
  have hupper : ∀ᶠ i in atTop, metricScalarAt (G i) x ≤ B := by
    filter_upwards [hR.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with i hi
    change metricScalarAt (G i) x - R < 1 at hi
    linarith only [hi,le_abs_self R]
  let l := fun i => leastCurvatureOperatorEigenvalueAt (G i) x
    (metricAlgebraicCurvatureTensorAt (G i) x)
  let L := leastCurvatureOperatorEigenvalueAt gLimit x (metricAlgebraicCurvatureTensorAt gLimit x)
  have hleast : Tendsto l atTop (𝓝 L) :=
    leastCurvatureOperatorEigenvalueAt_tendsto_of_components (I := ThreeModel)
      (by simp [ThreeSpace]) gLimit x (metricAlgebraicCurvatureTensorAt gLimit x)
      (hconv.tendsto_inner hK hx) (hconv.tendsto_metricRm04StandardAt hK hx)
  apply (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
    gLimit (by change Module.finrank ℝ ThreeSpace = 3; simp)).mp
  change 0 ≤ L
  by_contra! hnegative
  let ε := -L
  have hε : 0 < ε := neg_pos.mpr hnegative
  have hgap : L < -(ε/2) := by dsimp [ε]; linarith
  obtain ⟨i,hagei,hpini,hRi,hLi⟩ :=
    ((hage.eventually (eventually_ge_atTop (ageThreshold B ε))).and
      (hpin.and (hupper.and (hleast.eventually_lt_const hgap)))).exists
  have hsc : metricScalarAt (scaleMetric (Q i) (hQ i) (g i)) (f i x) ≤ B := by
    change metricScalarAt (localPullMetric _ _ _) x ≤ _ at hRi
    simpa only [metricScalarAt_localPull] using hRi
  have hbound := (scaled_operator_and_sectional_lower (g i) (f i x) (hQ i) hB hε
    hagei (hpini x) hsc).1
  have hbound' : curvatureOperatorLowerBoundAt (G i) x
      (metricAlgebraicCurvatureTensorAt (G i) x) (ε/2) :=
    (curvatureOperatorLowerBoundAt_localPullMetric_iff _ (f i) (hf i) x _).mpr hbound
  obtain ⟨basis,horth⟩ := exists_orthonormalBasisAt (G i) x (by
    change Module.finrank ℝ ThreeSpace = 3; simp)
  have he := (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
    basis horth).mp hbound'
  change -l i ≤ ε/2 at he
  linarith only [hLi,he]


/-- In the expanding hyperbolic solution, measure lengths using any positive
physical radius r. This identifies the exact sectional curvature by clearing
the Gram denominator, including on linearly dependent vectors. -/
theorem expanding_hyperbolic_sectional_in_radius_units
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] (h : SmoothRiemannianMetric ThreeModel M) (x : M)
    (hsec : ∀ v w : TangentSpace ThreeModel x, metricRm04StandardAt h x v w w v =
      -(h.inner x v v*h.inner x w w - (h.inner x v w)^2))
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    let G := scaleMetric (r^2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr))
      (scaleMetric (1+4*t) (by positivity) h)
    ∀ v w : TangentSpace ThreeModel x, metricRm04StandardAt G x v w w v =
      (-(r^2)/(1+4*t))*(G.inner x v v*G.inner x w w - (G.inner x v w)^2) := by
  intro G v w
  dsimp only [G]
  rw [metricRmStandard_scale,metricRmStandard_scale,hsec]
  simp only [scaleMetric_inner]
  field_simp [hr.ne',show 1+4*t ≠ 0 by positivity]

/-- Write t=s². In the expanding hyperbolic flow the physical radii √t
and t^(1/4) give the respective normalized sectional curvatures below.
As s tends to infinity their limits are −1/4 and zero. -/
theorem expanding_hyperbolic_two_scale_limits :
    Tendsto (fun s : ℝ => -(s^2)/(1+4*s^2)) atTop (𝓝 (-(1/4:ℝ))) ∧
    Tendsto (fun s : ℝ => -s/(1+4*s^2)) atTop (𝓝 0) := by
  have hi : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  constructor
  · apply Tendsto.congr' (f₁ := fun s : ℝ => (-1)/((s⁻¹)^2+4))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      field_simp [hs.ne',show 1+4*s^2 ≠ 0 by positivity]
    · have hc : ContinuousAt (fun y : ℝ => (-1)/(y^2+4)) 0 := by fun_prop (disch := norm_num)
      convert hc.tendsto.comp hi using 1 <;> norm_num [Function.comp_def]
  · apply Tendsto.congr' (f₁ := fun s : ℝ => (-s⁻¹)/((s⁻¹)^2+4))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      field_simp [hs.ne',show 1+4*s^2 ≠ 0 by positivity]
    · have hc : ContinuousAt (fun y : ℝ => -y/(y^2+4)) 0 := by fun_prop (disch := norm_num)
      convert hc.tendsto.comp hi using 1 <;> norm_num [Function.comp_def]

end RicciFlow.Book.LatePinching
end

section
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # A negatively curved plane at the lower curvature radius

Kleiner–Lott 89.2 rescales a finite lower curvature radius to one.
The infimum of all actual sectional curvatures on that open unit ball is
then minus one, although a minimizing plane can be on its boundary.
Hamilton–Ivey forces large scalar curvature at an interior witness if the
radius is little-o of the square root of the time.
-/

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open RicciFlow.Book.LatePinching
open scoped Manifold ContDiff Topology

noncomputable section
namespace RicciFlow.Geometrization.SharpCurvatureBall

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

/-- In these metric units the infimum of sectional curvature on the open
unit ball is exactly minus one. This uses the curvature of every tangent
two-plane on that ball. -/
def sharpUnitBall (g : SmoothRiemannianMetric ThreeModel M) (p : M) : Prop :=
  IsGreatest {k : ℝ | ∀ y ∈ riemannianBallOf g p 1, SectionalBoundedBelowAt g y k} (-1)

/-- An interior point witnesses failure of the weaker bound minus one half,
even when the infimum itself is reached only on the boundary. -/
theorem exists_negative_plane_on_sharp_ball
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) (hsharp : sharpUnitBall g p) :
    ∃ y ∈ riemannianBallOf g p 1, ¬ SectionalBoundedBelowAt g y (-(1 / 2)) := by
  by_contra! hall
  have himpossible : -(1 / 2 : ℝ) ≤ -1 := hsharp.2 hall
  norm_num at himpossible
-- End of exists_negative_plane_on_sharp_ball

private theorem unit_ball_after_rescaling (g : SmoothRiemannianMetric ThreeModel M)
    (p : M) {r : ℝ} (hr : 0 < r) :
    riemannianBallOf (scaleMetric (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) g) p 1 =
      riemannianBallOf g p r := by
  convert riemannianBallOf_scaleMetric ((r ^ 2)⁻¹) (inv_pos.mpr (sq_pos_of_pos hr)) g p r using 2
  rw [Real.sqrt_inv, Real.sqrt_sq hr.le, inv_mul_cancel₀ hr.ne']

variable [T2Space M]

/-- A uniform bound on the scalar curvature in radius units gives an
explicit lower radius from the physical Hamilton–Ivey age. -/
theorem age_lt_of_bounded_scalar_on_sharp_ball
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) {r a B : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B)
    (hsharp : sharpUnitBall (scaleMetric (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) g) p)
    (hpin : ∀ y ∈ riemannianBallOf g p r, InFixedHamiltonIveyRegion g a y)
    (hscalar : ∀ y ∈ riemannianBallOf g p r, r ^ 2 * metricScalarAt g y ≤ B) :
    a < Real.exp (4 + B) * r ^ 2 := by
  obtain ⟨y, hy, hnegative⟩ := exists_negative_plane_on_sharp_ball _ p hsharp
  rw [unit_ball_after_rescaling g p hr] at hy
  by_contra! hlarge
  have hold : ageThreshold B 1 ≤ (r ^ 2)⁻¹ * a := by
    rw [ageThreshold, div_one, div_one, ← div_eq_inv_mul]
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr hlarge
  have hR : metricScalarAt (scaleMetric (r ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) g) y ≤ B := by
    simpa only [metricScalarAt_scaleMetric, inv_inv] using hscalar y hy
  exact hnegative (scaled_operator_and_sectional_lower g y (inv_pos.mpr (sq_pos_of_pos hr))
    hB zero_lt_one hold (hpin y hy) hR).2
-- End of age_lt_of_bounded_scalar_on_sharp_ball

/-- One interior witness in each actual ball works for every scalar threshold.
The radii and time slices can vary, and no smooth convergence is assumed. -/
theorem exists_interior_scalar_tending_to_infinity
    (P : ℕ → OrientedThreeStage) (g : ∀ i, (P i).Metric) (p : ∀ i, (P i).Carrier)
    (r t : ℕ → ℝ) (hr : ∀ i, 0 < r i) (ht : ∀ i, 0 < t i) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hrel : Tendsto (fun i => r i / Real.sqrt (t i)) atTop (𝓝 0))
    (hsharp : ∀ i, sharpUnitBall
      (scaleMetric ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) (g i)) (p i))
    (hpin : ∀ i, ∀ y ∈ riemannianBallOf (g i) (p i) (r i),
      InFixedHamiltonIveyRegion (g i) (a₀ + t i) y) :
    ∃ y : ∀ i, (P i).Carrier, (∀ i, y i ∈ riemannianBallOf (g i) (p i) (r i)) ∧
      (∀ i, ¬ SectionalBoundedBelowAt
        (scaleMetric ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) (g i)) (y i) (-(1 / 2))) ∧
      Tendsto (fun i => (r i) ^ 2 * metricScalarAt (g i) (y i)) atTop atTop := by
  choose y hunit hnegative using fun i =>
    exists_negative_plane_on_sharp_ball _ (p i) (hsharp i)
  have hball (i) := (unit_ball_after_rescaling (g i) (p i) (hr i)) ▸ hunit i
  refine ⟨y, hball, hnegative, tendsto_atTop.mpr ?_⟩
  intro c
  let B := max 0 c
  have hB : 0 ≤ B := le_max_left _ _
  have hage := age_tends_to_infinity_below_time_scale ha₀ t r ht hr hrel
  filter_upwards [hage.eventually (eventually_ge_atTop (ageThreshold B 1))] with i hi
  by_contra! hsmall
  have hR : metricScalarAt
      (scaleMetric ((r i) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i))) (g i)) (y i) ≤ B := by
    simpa only [metricScalarAt_scaleMetric, inv_inv] using hsmall.le.trans (le_max_right 0 c)
  exact hnegative i (scaled_operator_and_sectional_lower (g i) (y i)
    (inv_pos.mpr (sq_pos_of_pos (hr i))) hB zero_lt_one hi (hpin i (y i) (hball i)) hR).2
-- End of exists_interior_scalar_tending_to_infinity

end RicciFlow.Geometrization.SharpCurvatureBall
end

#print axioms RicciFlow.Geometrization.SharpCurvatureBall.exists_negative_plane_on_sharp_ball
#print axioms RicciFlow.Geometrization.SharpCurvatureBall.age_lt_of_bounded_scalar_on_sharp_ball
#print axioms RicciFlow.Geometrization.SharpCurvatureBall.exists_interior_scalar_tending_to_infinity
