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
