import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ConeTerminalExclusion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import DifferentialGeometry.Geometry.Curvature.OperatorScaling
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciLowerBound
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Convergence
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullbackScaling
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import Mathlib.Topology.Algebra.Order.Field
import DifferentialGeometry.Geometry.Neck.ScalarDistanceBarrier
import DifferentialGeometry.Geometry.Metric.Segment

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


/-- On an actual forward surgery slice, inspect a ball at a physical radius r.
If r²R ≤ B there and the normalized Hamilton–Ivey age has reached the stated
threshold, every sectional curvature of the r⁻²-normalized metric is ≥ −ε/2. -/
theorem post_slice_sectional_lower
    {P : OrientedThreeStage.{u}} {g₀ : P.Metric} {F : GC.Interface.RawSurgery P g₀} {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile F δ) {t r B ε : ℝ} (ht : 0 ≤ t)
    (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε)
    (hold : ageThreshold B ε ≤ (Hp.pinchingShift+t)/r^2)
    (x : (GC.LongTime.postStage F.observation t).Carrier)
    (hR : r^2*metricScalarAt (GC.LongTime.postMetric F.observation t) x ≤ B) :
    let G := scaleMetric (r^2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr)) (GC.LongTime.postMetric F.observation t)
    curvatureOperatorLowerBoundAt G x (metricAlgebraicCurvatureTensorAt G x) (ε/2) ∧
      SectionalBoundedBelowAt G x (-(ε/2)) := by
  intro G
  apply scaled_operator_and_sectional_lower _ x (inv_pos.mpr (sq_pos_of_pos hr)) hB hε
    (a := Hp.pinchingShift+t)
  · simpa only [div_eq_inv_mul] using hold
  · exact Hp.pinching t ht x
  · simpa only [metricScalarAt_scaleMetric, inv_inv] using hR

/-- At arbitrary observation times, the physical radii may even tend to
infinity. If r/√t tends to zero, all sectional curvatures of any C² comparison
limit are nonnegative. Hamilton–Ivey pinching on the source is furnished by
the surgery profile. No scalar bound or lower curvature bound is an input on
the comparison region. -/
theorem nonnegative_limit_of_surgery_slices
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {P : OrientedThreeStage.{u}} {g₀ : P.Metric} {F : GC.Interface.RawSurgery P g₀} {δ : ℝ → ℝ}
    (Hp : GC.LongTime.AnalyticSurgeryProfile F δ) (t r : ℕ → ℝ)
    (ht : ∀ i, 0 < t i) (hr : ∀ i, 0 < r i)
    (hrelative : Tendsto (fun i => r i/Real.sqrt (t i)) atTop (𝓝 0))
    (f : ∀ i, M → (GC.LongTime.postStage F.observation (t i)).Carrier)
    (hf : ∀ i, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f i))
    (gLimit gRef : SmoothRiemannianMetric ThreeModel M) (K : Set M) (hK : IsCompact K)
    (hconv : MetricCPConvergenceOn K 2 (fun i => localPullMetric
      (scaleMetric ((r i)^2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i)))
        (GC.LongTime.postMetric F.observation (t i))) (f i) (hf i)) gLimit gRef) :
    ∀ x ∈ K, metricAlgebraicCurvatureTensorAt gLimit x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := ThreeModel) ∧
        SectionalBoundedBelowAt gLimit x 0 := by
  have bound := nonnegative_limit_at_diverging_age
    (fun i => GC.LongTime.postStage F.observation (t i))
    (fun i => GC.LongTime.postMetric F.observation (t i)) f hf
    (fun i => Hp.pinchingShift+t i) (fun i => ((r i)^2)⁻¹)
    (fun i => inv_pos.mpr (sq_pos_of_pos (hr i)))
    (Eventually.of_forall (fun i z => Hp.pinching (t i) (ht i).le (f i z)))
    (age_tends_to_infinity_below_time_scale Hp.pinchingShift_pos.le t r ht hr hrelative)
    gLimit gRef K hK hconv
  intro x hx
  have hn := (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
    gLimit (x := x) (by change Module.finrank ℝ ThreeSpace = 3; simp)).mpr (bound x hx)
  obtain ⟨basis,horth⟩ := exists_orthonormalBasisAt gLimit x (by
    change Module.finrank ℝ ThreeSpace = 3; simp)
  have hop := (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
    basis horth).mpr (neg_nonpos.mpr hn)
  exact ⟨bound x hx, by simpa only [neg_zero] using sectionalBoundedBelowAt_of_curvatureOperatorLowerBoundAt gLimit x hop⟩


namespace ConeEndpoint

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe v

/-- Match a normalized time v to a physical surgery time. At the terminal
time b this is precisely the original observation time T. -/
def observedTime (T r : ℕ → ℝ) (b v : ℝ) (i : ℕ) : ℝ :=
  T i + (v-b)*(r i)^2

/-- At a fixed time in the normalized backward interval the source time is
eventually positive. Its scaled pinching age differs from the terminal age
by the fixed time translation v−b. -/
theorem shifted_observation_age (T r : ℕ → ℝ) (hT : ∀ i, 0 < T i) (hr : ∀ i, 0 < r i)
    (hrelative : Tendsto (fun i => r i / Real.sqrt (T i)) atTop (𝓝 0))
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (b v : ℝ) :
    (∀ᶠ i in atTop, 0 < observedTime T r b v i) ∧
      Tendsto (fun i => ((r i)^2)⁻¹*(a₀+observedTime T r b v i)) atTop atTop := by
  constructor
  · have ages := age_tends_to_infinity_below_time_scale (a₀ := 0) le_rfl T r hT hr hrelative
    filter_upwards [ages.eventually (eventually_ge_atTop (b-v+1))] with i hi
    have hpart : b-v+1 ≤ T i/(r i)^2 := by simpa only [zero_add,div_eq_inv_mul] using hi
    have := (le_div_iff₀ (sq_pos_of_pos (hr i))).mp hpart
    dsimp only [observedTime]
    nlinarith [sq_pos_of_pos (hr i)]
  · have ages := age_tends_to_infinity_below_time_scale ha₀ T r hT hr hrelative
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [ages.eventually (eventually_ge_atTop (c+b-v))] with i hi
    have heq : ((r i)^2)⁻¹*(a₀+observedTime T r b v i) =
        ((r i)^2)⁻¹*(a₀+T i)+(v-b) := by
      dsimp only [observedTime]
      field_simp [(hr i).ne']
      ring
    rw [heq]
    linarith

/-- In a smooth limit flow of sub-square-root-time observations, a terminal
cone chart has zero curvature tensor. A cone on the time slice, a smooth local
flow on a preceding interval and the actual local C² comparison maps are
inputs. Sectional nonnegativity of the limiting space-time patch is derived
from Hamilton–Ivey on the surgery histories. -/
theorem terminal_cone_is_flat_of_slice_limits
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {P : OrientedThreeStage.{u}} {g₀ : P.Metric} {F : GC.Interface.RawSurgery P g₀}
    {δ : ℝ → ℝ} (Hp : GC.LongTime.AnalyticSurgeryProfile F δ)
    (T r : ℕ → ℝ) (hT : ∀ i, 0 < T i) (hr : ∀ i, 0 < r i)
    (hrelative : Tendsto (fun i => r i / Real.sqrt (T i)) atTop (𝓝 0))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (U : Set M) (cone : DifferentialGeometry.Geometry.Riemannian.ConeChart.{u,0,0,v}
      2 (S.base.metric b) U)
    (f : ∀ v i, M → (GC.LongTime.postStage F.observation (observedTime T r b v i)).Carrier)
    (hf : ∀ v i, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f v i))
    (gRef : SmoothRiemannianMetric ThreeModel M)
    (hconv : ∀ v ∈ Icc a b, ∀ x ∈ U, ∃ K : Set M, IsCompact K ∧ x ∈ K ∧
      MetricCPConvergenceOn K 2 (fun i => localPullMetric
        (scaleMetric ((r i)^2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i)))
          (GC.LongTime.postMetric F.observation (observedTime T r b v i))) (f v i) (hf v i))
        (S.base.metric v) gRef) :
    ∀ x ∈ U, metricScalarAt (S.base.metric b) x = 0 ∧ metricRm04At (S.base.metric b) x = 0 := by
  have operators (v : ℝ) (hv : v ∈ Icc a b) (x : M) (hx : x ∈ U) :
      curvatureOperatorLowerBoundAt (S.base.metric v) x
        (metricAlgebraicCurvatureTensorAt (S.base.metric v) x) 0 := by
    obtain ⟨K,hK,hxK,conv⟩ := hconv v hv x hx
    obtain ⟨positive,ages⟩ := shifted_observation_age T r hT hr hrelative Hp.pinchingShift_pos.le b v
    have bounds := nonnegative_limit_at_diverging_age
      (fun i => GC.LongTime.postStage F.observation (observedTime T r b v i))
      (fun i => GC.LongTime.postMetric F.observation (observedTime T r b v i)) (f v) (hf v)
      (fun i => Hp.pinchingShift+observedTime T r b v i) (fun i => ((r i)^2)⁻¹)
      (fun i => inv_pos.mpr (sq_pos_of_pos (hr i)))
      (positive.mono (fun i hi z => Hp.pinching _ hi.le (f v i z)))
      ages (S.base.metric v) gRef K hK conv
    have hn := (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
      (S.base.metric v) (x := x) (by change Module.finrank ℝ ThreeSpace = 3; simp)).mpr (bounds x hxK)
    obtain ⟨basis,horth⟩ := exists_orthonormalBasisAt (S.base.metric v) x
      (by change Module.finrank ℝ ThreeSpace = 3; simp)
    exact (curvatureOperatorLowerBoundAt_iff_neg_leastCurvatureOperatorEigenvalueAt_le
      basis horth).mpr (neg_nonpos.mpr hn)
  have sectionals (v : ℝ) (hv : v ∈ Icc a b) : SecLower (S.base.metric v) 0 U := by
    intro x hx X Y
    have hsec := sectionalBoundedBelowAt_of_curvatureOperatorLowerBoundAt (S.base.metric v) x
      (operators v hv x hx)
    have hslots : (fun i : Fin 4 => ![X,Y,Y,X] i) = vec4 X Y Y X := by
      funext i
      fin_cases i <;> rfl
    simpa only [neg_zero, hslots, metricRm04StandardAt_apply] using hsec X Y
  intro x hx
  have hzero : metricScalarAt (S.base.metric b) x = 0 := by
    by_contra hnonzero
    exact solution_cone_terminal_exclusion S hS hab hslab hreg U cone sectionals ⟨x,hx,hnonzero⟩
  refine ⟨hzero, ?_⟩
  have hop := operators b ⟨hab.le,le_rfl⟩ x hx
  have estimate := Perelman.CanonicalNeighborhood.sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
    S (show Module.finrank ℝ ThreeSpace = 3 by simp) b x hop
  change Real.sqrt (normSq0S (S.base.metric b) x 4 (S.base.rm04 b x)) ≤
    Real.sqrt 3 * metricScalarAt (S.base.metric b) x at estimate
  rw [hzero,mul_zero,show S.base.rm04 b x = metricRm04At (S.base.metric b) x
    from metricRm04_apply (S.base.metric b) x] at estimate
  exact (normSq0S_eq_zero_iff _ _ _ _).mp
    (le_antisymm (Real.sqrt_eq_zero'.mp (le_antisymm estimate (Real.sqrt_nonneg _)))
      (normSq0S_nonneg _ _ _ _))

end ConeEndpoint

end RicciFlow.Book.LatePinching

/-!
# The radial Ricci derivative on a regular terminal cone
At a smooth cone point, the cone Euler vector gives a single fixed tangent
vector with Ricci value zero at the terminal time and left time derivative
twice the scalar curvature. A positive scalar therefore forces negative
Ricci in this direction for every sufficiently near preceding time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Bundle TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.ConeRadialRicci

universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The tangent vector lives in the original manifold at the fixed point x.
No curvature sign assumption is needed for the value or for the derivative. -/
theorem radial_ricci_value_and_left_derivative
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {U : Set M} (cone : DifferentialGeometry.Geometry.Riemannian.ConeChart.{u, 0, 0, v} 2
      (S.base.metric b) U) {x : M} (hx : x ∈ U) :
    ∃ V : TangentSpace I3 x, S.ricci b x (vec2 V V) = 0 ∧
      HasDerivWithinAt (fun s => S.ricci s x (vec2 V V))
        (2 * metricScalarAt (S.base.metric b) x) (Iic b) b := by
  let : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) (by decide)
  have : NeZero (Module.finrank ℝ ThreeSpace) := by
    change NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    rw [finrank_euclideanSpace_fin]
    infer_instance
  obtain ⟨W, hxW, _, Z, hZ⟩ := cone.exists_concurrent_field hx
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 W.isOpen)
  let : IsManifold I3 1 W := IsManifold.of_le (I := I3) (M := W) (n := ∞) (by decide)
  let y : W := ⟨x, hxW⟩
  let SW := solutionOnRestrictOpen S W
  let V := mfderiv I3 I3 (Subtype.val : W → M) y (Z y)
  have hrestrict : ∀ s, SW.ricci s y (vec2 (Z y) (Z y)) = S.ricci s x (vec2 V V) := by
    intro s
    change metricRicciAt ((S.base.metric s).restrictOpen W) y _ = metricRicciAt _ x _
    rw [← metricRicci_apply, metricRicci_restrictOpen_eval, metricRicci_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hconcurrent : ∀ᶠ z in 𝓝 y, ∀ w : TangentSpace I3 z, metricCov (SW.base.metric b) Z z w = w :=
    Eventually.of_forall hZ
  have hSW := isSolutionOn_restrictOpen S hS W
  have hd := ricciPair_hasDerivWithinAt_terminal_of_rhsContinuous
    SW hSW hab hslab hreg y (Z y) (Z y)
    (solution_ricciPairRHS_continuousWithinAt_terminal SW hSW hab hslab hreg y (Z y) (Z y))
  rw [ricciPairRHS_concurrent SW b Z hconcurrent] at hd
  change HasDerivWithinAt _ (2 * metricScalarAt ((S.base.metric b).restrictOpen W) y) _ _ at hd
  rw [metricScalarAt_restrictOpen] at hd
  refine ⟨V, (hrestrict b).symm.trans ?_, ?_⟩
  · exact metricRicci_concurrent_eq_zero (SW.base.metric b) Z hconcurrent (Z y)
  · simpa only [hrestrict] using hd

/-- At a positive-scalar cone point, the same fixed vector has negative Ricci
curvature at all sufficiently close earlier times. -/
theorem negative_radial_ricci_before_positive_cone
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {U : Set M} (cone : DifferentialGeometry.Geometry.Riemannian.ConeChart.{u, 0, 0, v} 2
      (S.base.metric b) U) {x : M} (hx : x ∈ U)
    (hpos : 0 < metricScalarAt (S.base.metric b) x) :
    ∃ V : TangentSpace I3 x, S.ricci b x (vec2 V V) = 0 ∧
      ∀ᶠ s in 𝓝[<] b, S.ricci s x (vec2 V V) < 0 := by
  obtain ⟨V, hzero, hd⟩ := radial_ricci_value_and_left_derivative S hS hab hslab hreg cone hx
  refine ⟨V, hzero, ?_⟩
  let F := fun s => S.ricci s x (vec2 V V)
  have hslope : Tendsto (slope F b) (𝓝[<] b) (𝓝 (2 * metricScalarAt (S.base.metric b) x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : b ∉ Iio b)).mp (hd.mono Iio_subset_Iic_self)
  have hderiv : 0 < 2 * metricScalarAt (S.base.metric b) x := by positivity
  filter_upwards [hslope.eventually_const_lt hderiv, self_mem_nhdsWithin] with s hquot hs
  change s < b at hs
  rw [slope_def_field, show F b = 0 from hzero, sub_zero] at hquot
  have hdenom : ¬ 0 < s - b := not_lt_of_ge (sub_nonpos.mpr hs.le)
  exact ((div_pos_iff.mp hquot).resolve_left (fun h => hdenom h.2)).1

end RicciFlow.Book.ConeRadialRicci

/-!
# Curvature at the distance scale of a finite escape ray

A genuine ε-neck is defined on an axial interval of half-length ε⁻¹ in
scalar-curvature units. A point of much larger scalar curvature must lie
outside all strictly shorter slabs. The full length yields a quantitative
lower bound along every neck center on an isometric ray with scalar escape.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.EscapeRay

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

/-- The full normalized half-length of a neck bounds the distance to every
point whose scalar exceeds the chart's scalar upper bound. -/
theorem distance_to_higher_scalar (g : SmoothRiemannianMetric ThreeModel M)
    {eps : ℝ} {x y : M} (N : SpatialNeck g eps x)
    (hh : (1 + 4323 * eps) * metricScalarAt g x < metricScalarAt g y) :
    ENNReal.ofReal (eps⁻¹ * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)) ≤
      riemannianEDistOf g x y := by
  let k := Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)
  have hk : 0 < k := div_pos (Real.sqrt_pos.mpr (by linarith [N.eps_small]))
    (Real.sqrt_pos.mpr N.Q_pos)
  have hk' : eps⁻¹ * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x) = eps⁻¹ * k := by
    dsimp [k]; ring
  rw [hk']
  by_contra! hshort
  let d := (riemannianEDistOf g x y).toReal
  have hfinite := ne_top_of_lt hshort
  have hupper : d < eps⁻¹ * k := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hshort
    rwa [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr N.eps_pos.le) hk.le)] at h
  obtain ⟨r,hdr,hr⟩ := exists_between ((div_lt_iff₀ hk).mpr hupper)
  have hrp : 0 < r := (div_nonneg ENNReal.toReal_nonneg hk.le).trans_lt hdr
  have hx : y ∈ riemannianBallOf g x
      (r * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x)) := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal _
    rw [show r * Real.sqrt (1 - eps) / Real.sqrt (metricScalarAt g x) = r * k by dsimp [k]; ring,
      ← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hrp hk)).mpr ((div_lt_iff₀ hk).mp hdr)
  have hslab := N.ball_subset_image_slab hrp hr hx
  have inNeck : y ∈ N.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
    apply image_mono _ hslab
    intro z hz
    exact ⟨hz.1, by constructor <;> linarith [hz.2.1,hz.2.2]⟩
  exact (not_lt_of_ge (N.scalar_bounds_on_image_window inNeck).2) hh

/-- A unit-speed isometric ray ending at a finite parameter. -/
def UnitRay (g : SmoothRiemannianMetric ThreeModel M) (γ : ℝ → M) (b : ℝ) : Prop :=
  ∀ s ∈ Ico (0 : ℝ) b, ∀ t ∈ Ico (0 : ℝ) b,
    riemannianEDistOf g (γ s) (γ t) = ENNReal.ofReal |s - t|

/-- At any ε-neck on a finite ray with unbounded terminal scalar, the
remaining length is strictly larger than the neck half-length measured
in the unscaled metric. In particular the scaled scalar exceeds
(1−ε)/ε² at every such center. -/
theorem scalar_times_remaining_distance_sq (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b eps s : ℝ} (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    (hs : s ∈ Ico (0 : ℝ) b) (N : SpatialNeck g eps (γ s)) :
    (1 - eps) / eps ^ 2 < metricScalarAt g (γ s) * (b - s) ^ 2 := by
  have hsafter : ∀ᶠ t in 𝓝[<] b, s < t :=
    (eventually_gt_nhds hs.2).filter_mono nhdsWithin_le_nhds
  have hbefore : ∀ᶠ t in 𝓝[<] b, t < b := self_mem_nhdsWithin
  have hhigh := hblow.eventually (eventually_gt_atTop ((1 + 4323 * eps) * metricScalarAt g (γ s)))
  obtain ⟨t,⟨hst,htb⟩,hR⟩ := ((hsafter.and hbefore).and hhigh).exists
  have hit := distance_to_higher_scalar g N hR
  rw [hray s hs t ⟨hs.1.trans hst.le,htb⟩, abs_of_nonpos (sub_nonpos.mpr hst.le),
    neg_sub] at hit
  have hdist := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hst.le)).mp hit
  have hk := Real.sqrt_pos.mpr N.Q_pos
  have hlen := (div_lt_iff₀ hk).mp (hdist.trans_lt (sub_lt_sub_right htb s))
  have he : 0 < eps := N.eps_pos
  have hunit : 0 < 1 - eps := by linarith [N.eps_small]
  have hleft : 0 ≤ eps⁻¹ * Real.sqrt (1 - eps) := by positivity
  have hsq := pow_lt_pow_left₀ hlen hleft (by norm_num : 2 ≠ 0)
  rw [mul_pow, mul_pow, Real.sq_sqrt hunit.le, Real.sq_sqrt N.Q_pos.le] at hsq
  calc (1 - eps) / eps ^ 2 = eps⁻¹ ^ 2 * (1 - eps) := by rw [inv_pow]; ring
    _ < metricScalarAt g (γ s) * (b - s) ^ 2 := by linarith only [hsq]

/-- The mark in the metric divided by its squared remaining distance has
positive scalar with a bound determined by the actual neck accuracy. -/
theorem scalar_in_endpoint_units (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b eps s : ℝ} (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    (hs : s ∈ Ico (0 : ℝ) b) (N : SpatialNeck g eps (γ s)) :
    (1 - eps) / eps ^ 2 < metricScalarAt
      (scaleMetric ((b - s) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hs.2))) g) (γ s) := by
  rw [metricScalarAt_scaleMetric, inv_inv]
  simpa only [mul_comm] using scalar_times_remaining_distance_sq g γ hray hblow hs N

/-- The remaining unit-speed length really is the distance to a single point
of the metric completion. Scalar escape excludes every smooth point of the
original manifold as this endpoint. Each neck on the original ray yields
the quantitative bound using distance in the completion itself. -/
theorem missing_endpoint_and_scalar_bound
    {X : Type*} [MetricSpace X] [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X]
    (g : SmoothRiemannianMetric ThreeModel X)
    (hmetric : ∀ x y : X, edist x y = riemannianEDistOf g x y)
    (γ : ℝ → X) {b : ℝ} (hb : 0 < b) (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop) :
    ∃ q : UniformSpace.Completion X,
      q ∉ range (fun x : X => (x : UniformSpace.Completion X)) ∧
      Tendsto (fun t : Ico (0 : ℝ) b => (γ t : UniformSpace.Completion X))
        (comap (Subtype.val : Ico (0 : ℝ) b → ℝ) (𝓝 b)) (𝓝 q) ∧
      ∀ s : Ico (0 : ℝ) b, dist (γ s : UniformSpace.Completion X) q = b - s ∧
        ∀ eps : ℝ, SpatialNeck g eps (γ s) →
          (1 - eps) / eps ^ 2 < metricScalarAt g (γ s) *
            dist (γ s : UniformSpace.Completion X) q ^ 2 := by
  have iso : Isometry (fun s : Ico (0 : ℝ) b => γ s) := by
    apply Isometry.of_dist_eq
    intro s t
    have e := hray s s.2 t t.2
    rw [← hmetric] at e
    rw [dist_edist, e, Subtype.dist_eq, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
  let L := comap (Subtype.val : Ico (0 : ℝ) b → ℝ) (𝓝 b)
  have hmap : NeBot (map (Subtype.val : Ico (0 : ℝ) b → ℝ) L) := by
    dsimp [L]
    rw [map_comap_setCoe_val]
    exact right_nhdsWithin_Ico_neBot hb
  let _ : NeBot L := hmap.of_map
  have val : Tendsto (Subtype.val : Ico (0 : ℝ) b → ℝ) L (𝓝[<] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, Eventually.of_forall fun s => s.2.2⟩
  obtain ⟨q, hq, hdist⟩ := Geometry.exists_completion_endpoint_of_isometry hb iso
  refine ⟨q, ?_, hq, ?_⟩
  · rintro ⟨z, hz⟩
    exact (UniformSpace.Completion.ne_coe_of_tendsto_atTop (f := metricScalarAt g)
      hq (hblow.comp val) z (metricScalar_smooth g).continuous.continuousAt) hz.symm
  · intro s
    rw [dist_comm, hdist s]
    exact ⟨rfl, fun _ N => scalar_times_remaining_distance_sq g γ hray hblow s.2 N⟩

end RicciFlow.Book.EscapeRay

/-!
# A nonflat mark on the distance-rescaled limit of a neck ray

The scalar on the distance-normalized ray is bounded below before any limit
is taken. Two spatial metric derivatives on a comparison chart carry that
bound to the limit. If the terminal chart is conical, the Ricci flow equation
then forces a negative Ricci direction just before its terminal time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.EscapeRay

universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
variable {V : Type v} [TopologicalSpace V] [ChartedSpace ThreeSpace V]
  [IsManifold ThreeModel ∞ V] [T2Space V] [SigmaCompactSpace V]

/-- The distance-rescaled metric on the original ray manifold at parameter s. -/
def endpointMetric (g : SmoothRiemannianMetric ThreeModel M) {b : ℝ}
    (s : Ico (0 : ℝ) b) : SmoothRiemannianMetric ThreeModel M :=
  scaleMetric ((b - s) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr s.2.2))) g

/-- Scalar convergence on a compact comparison set. Each source chart
point represents the indicated moving mark on the escape ray. -/
theorem endpoint_scalar_converges (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b : ℝ} (s : ℕ → Ico (0 : ℝ) b)
    (f : ℕ → V → M) (hf : ∀ i, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f i))
    (p : V) (hmark : ∀ᶠ i in atTop, f i p = γ (s i))
    (gLim gRef : SmoothRiemannianMetric ThreeModel V) (K : Set V) (hK : IsCompact K)
    (hp : p ∈ K) (conv : MetricCPConvergenceOn K 2
      (fun i => localPullMetric (endpointMetric g (s i)) (f i) (hf i)) gLim gRef) :
    Tendsto (fun i => metricScalarAt g (γ (s i)) * (b - s i) ^ 2) atTop
      (𝓝 (metricScalarAt gLim p)) := by
  have h := conv.tendsto_metricScalarAt_sub_of_eventually_mem hK
    (Eventually.of_forall (fun _ : ℕ => hp))
  have h' := h.add (tendsto_const_nhds (x := metricScalarAt gLim p))
  simp only [sub_add_cancel, zero_add] at h'
  apply h'.congr'
  filter_upwards [hmark] with i hi
  rw [metricScalarAt_localPull, hi, endpointMetric, metricScalarAt_scaleMetric, inv_inv, mul_comm]

/-- A fixed neck accuracy on the ray tail supplies a strictly positive
scalar at the comparison mark in every smooth distance-rescaled limit. -/
theorem positive_scalar_at_limit_mark (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b eps : ℝ} (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    (s : ℕ → Ico (0 : ℝ) b)
    (hn : ∀ᶠ i in atTop, Nonempty (SpatialNeck g eps (γ (s i))))
    (f : ℕ → V → M) (hf : ∀ i, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f i))
    (p : V) (hmark : ∀ᶠ i in atTop, f i p = γ (s i))
    (gLim gRef : SmoothRiemannianMetric ThreeModel V) (K : Set V) (hK : IsCompact K)
    (hp : p ∈ K) (conv : MetricCPConvergenceOn K 2
      (fun i => localPullMetric (endpointMetric g (s i)) (f i) (hf i)) gLim gRef) :
    0 < (1 - eps) / eps ^ 2 ∧ (1 - eps) / eps ^ 2 ≤ metricScalarAt gLim p := by
  obtain ⟨i, ⟨N⟩⟩ := hn.exists
  have he := N.eps_pos
  have hs := N.eps_small
  refine ⟨div_pos (by linarith) (sq_pos_of_pos he),
    ge_of_tendsto (endpoint_scalar_converges g γ s f hf p hmark gLim gRef K hK hp conv) ?_⟩
  filter_upwards [hn] with i hi
  exact (scalar_times_remaining_distance_sq g γ hray hblow (s i).2 hi.some).le

/-- Increasingly accurate genuine necks on the same escape ray force scalar
curvature to diverge in distance-to-end units. -/
theorem scaled_scalar_diverges_of_improving_necks (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b : ℝ} (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    (s : ℕ → Ico (0 : ℝ) b) (eps : ℕ → ℝ) (heps : Tendsto eps atTop (𝓝 0))
    (hnecks : ∀ᶠ i in atTop, Nonempty (SpatialNeck g (eps i) (γ (s i)))) :
    Tendsto (fun i => metricScalarAt g (γ (s i)) * (b - s i) ^ 2) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have hsmall : ∀ᶠ i in atTop, B * (eps i) ^ 2 < 1 / 2 := by
    have h := (tendsto_const_nhds (x := B)).mul (heps.pow 2)
    have hz : B * (0 : ℝ) ^ 2 < 1 / 2 := by norm_num
    exact h.eventually (eventually_lt_nhds hz)
  filter_upwards [hsmall,hnecks] with i hi hn
  let N := hn.some
  have hN := scalar_times_remaining_distance_sq g γ hray hblow (s i).2 N
  have hh : B ≤ (1 - eps i) / (eps i) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos N.eps_pos)).mpr
    linarith only [hi,N.eps_small]
  exact hh.trans hN.le

/-- No smooth distance-rescaled comparison chart can have arbitrarily
accurate cylindrical necks at these same marked points. -/
theorem no_improving_necks_in_smooth_limit (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b : ℝ} (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    (s : ℕ → Ico (0 : ℝ) b) (f : ℕ → V → M)
    (hf : ∀ i, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f i))
    (p : V) (hmark : ∀ᶠ i in atTop, f i p = γ (s i))
    (gLim gRef : SmoothRiemannianMetric ThreeModel V) (K : Set V) (hK : IsCompact K)
    (hp : p ∈ K) (conv : MetricCPConvergenceOn K 2
      (fun i => localPullMetric (endpointMetric g (s i)) (f i) (hf i)) gLim gRef)
    (eps : ℕ → ℝ) (heps : Tendsto eps atTop (𝓝 0)) :
    ¬(∀ᶠ i in atTop, Nonempty (SpatialNeck g (eps i) (γ (s i)))) := by
  intro hneck
  let R := metricScalarAt gLim p
  have hhi := (scaled_scalar_diverges_of_improving_necks g γ hray hblow s eps heps hneck).eventually
    (eventually_gt_atTop (R + 1))
  have hlo := (endpoint_scalar_converges g γ s f hf p hmark gLim gRef K hK hp conv).eventually
    (eventually_lt_nhds (show R < R + 1 by linarith))
  obtain ⟨_,lo,hi⟩ := (hlo.and hhi).exists
  exact (not_lt_of_ge lo.le) hi

/-- On a genuinely conical terminal patch, the positive scalar inherited
from the ray gives a tangent vector with negative Ricci curvature throughout
a left neighborhood of the terminal time. -/
theorem terminal_cone_has_negative_radial_past (g : SmoothRiemannianMetric ThreeModel M)
    (γ : ℝ → M) {b eps : ℝ} (hray : UnitRay g γ b)
    (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] b) atTop)
    (s : ℕ → Ico (0 : ℝ) b)
    (hnecks : ∀ᶠ i in atTop, Nonempty (SpatialNeck g eps (γ (s i))))
    (f : ℕ → V → M) (hf : ∀ i, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f i))
    (p : V) (hmark : ∀ᶠ i in atTop, f i p = γ (s i))
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := V) D) (hS : IsSolutionOn S)
    {a T : ℝ} (haT : a < T) (hcarrier : Icc a T ⊆ D.carrier) (hregular : Ioo a T ⊆ D.regular)
    {U : Set V} (cone : Geometry.Riemannian.ConeChart.{v, 0, 0, w} 2 (S.base.metric T) U)
    (hpU : p ∈ U) (gRef : SmoothRiemannianMetric ThreeModel V) (K : Set V) (hK : IsCompact K)
    (hp : p ∈ K) (conv : MetricCPConvergenceOn K 2
      (fun i => localPullMetric (endpointMetric g (s i)) (f i) (hf i)) (S.base.metric T) gRef) :
    ∃ Z : TangentSpace I3 p, S.ricci T p (vec2 Z Z) = 0 ∧
      ∀ᶠ v in 𝓝[<] T, S.ricci v p (vec2 Z Z) < 0 := by
  have hpos := positive_scalar_at_limit_mark g γ hray hblow s hnecks f hf p hmark
    (S.base.metric T) gRef K hK hp conv
  exact RicciFlow.Book.ConeRadialRicci.negative_radial_ricci_before_positive_cone S hS
    haT hcarrier hregular cone hpU (hpos.1.trans_le hpos.2)

end RicciFlow.Book.EscapeRay
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open RicciFlow.Book.LatePinching.ConeEndpoint
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Book.EscapeRay

universe u v w

/-- The same terminal metric cannot be both the smooth distance-rescaled limit
at a marked escape neck and the conical terminal metric of a smooth flow
obtained from physical surgery slices below their square-root time scale.
The slice comparison maps of the two limiting procedures are distinct. -/
theorem escape_mark_excludes_late_terminal_cone
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {P : OrientedThreeStage.{u}} {g₀ : P.Metric} {F : GC.Interface.RawSurgery P g₀}
    {δ : ℝ → ℝ} (Hp : GC.LongTime.AnalyticSurgeryProfile F δ)
    (T r : ℕ → ℝ) (hT : ∀ i, 0 < T i) (hr : ∀ i, 0 < r i)
    (hrelative : Tendsto (fun i => r i / Real.sqrt (T i)) atTop (𝓝 0))
    {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (U : Set M) (cone : DifferentialGeometry.Geometry.Riemannian.ConeChart.{u,0,0,v}
      2 (S.base.metric b) U)
    (f : ∀ v i, M → (GC.LongTime.postStage F.observation (observedTime T r b v i)).Carrier)
    (hf : ∀ v i, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f v i))
    (gRef : SmoothRiemannianMetric ThreeModel M)
    (hconv : ∀ v ∈ Icc a b, ∀ x ∈ U, ∃ K : Set M, IsCompact K ∧ x ∈ K ∧
      MetricCPConvergenceOn K 2 (fun i => localPullMetric
        (scaleMetric ((r i)^2)⁻¹ (inv_pos.mpr (sq_pos_of_pos (hr i)))
          (GC.LongTime.postMetric F.observation (observedTime T r b v i))) (f v i) (hf v i))
        (S.base.metric v) gRef)
    {X : Type w} [TopologicalSpace X] [ChartedSpace ThreeSpace X] [IsManifold ThreeModel ∞ X]
    [T2Space X] (g : SmoothRiemannianMetric ThreeModel X) (γ : ℝ → X) {ℓ eps : ℝ}
    (hray : UnitRay g γ ℓ) (hblow : Tendsto (fun t => metricScalarAt g (γ t)) (𝓝[<] ℓ) atTop)
    (s : ℕ → Ico (0 : ℝ) ℓ) (hnecks : ∀ᶠ i in atTop, Nonempty (SpatialNeck g eps (γ (s i))))
    (j : ℕ → M → X) (hj : ∀ i, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (j i))
    (p : M) (hpU : p ∈ U) (hmark : ∀ᶠ i in atTop, j i p = γ (s i))
    (K : Set M) (hK : IsCompact K) (hpK : p ∈ K)
    (hfinal : MetricCPConvergenceOn K 2
      (fun i => localPullMetric (endpointMetric g (s i)) (j i) (hj i))
      (S.base.metric b) gRef) : False := by
  have positive := positive_scalar_at_limit_mark g γ hray hblow s hnecks j hj p hmark
    (S.base.metric b) gRef K hK hpK hfinal
  have flat := terminal_cone_is_flat_of_slice_limits Hp T r hT hr hrelative S hS hab
    hslab hreg U cone f hf gRef hconv p hpU
  exact (ne_of_gt (positive.1.trans_le positive.2)) flat.1

end RicciFlow.Book.EscapeRay
