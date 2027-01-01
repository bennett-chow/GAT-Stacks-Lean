import IndexTheory.Index.SpinorDiracH1Bound4
import IndexTheory.Index.SpinorConnectionEnergy4
import IndexTheory.Index.SpinCBundleSquareTransport4

/-!
# Original H1 norm controlled by actual connection energy

For both chiral bundles, one geometry and partition constant controls the
original smooth finite-chart H1 norm by the original L2 norm plus the square
root of the actual unaveraged covariant-energy integral. Genuine inverse-frame
coefficients, compact coefficient bounds, exact chart derivative transport,
and actual Riemannian density comparison produce every estimate.

No norm equivalence, Peetre estimate, weak regularity, orientation conclusion,
or curvature bound is assumed. The converse energy bound is separate work.
-/

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256

noncomputable section
namespace IndexTheory.Index.Spin4.ConnectionH1Comparison4
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

section EnergyNorm
open MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The genuine L2 seminorm is the square root of the integral of the squared
norm. The L2 hypothesis ensures that this squared norm is integrable. -/
theorem toReal_eLpNorm_two_eq_sqrt_integral_norm_sq
    {F : Type*} [NormedAddCommGroup F] {h : X → F} (hh : MemLp h 2 μ) :
    (eLpNorm h 2 μ).toReal = Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hh]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- For real-valued functions the squared norm is the ordinary square;
nonnegativity of the function is not required. -/
theorem toReal_eLpNorm_two_eq_sqrt_integral_sq
    {h : X → ℝ} (hh : MemLp h 2 μ) :
    (eLpNorm h 2 μ).toReal = Real.sqrt (∫ x, h x ^ 2 ∂μ) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hh

/-- For an a.e. nonnegative energy density, integrability is exactly
the L2 condition on its square root, without any measure-finiteness premise. -/
theorem memLp_sqrt_iff_integrable {energy : X → ℝ}
    (henergy : ∀ᵐ x ∂μ, 0 ≤ energy x) :
    MemLp (fun x => Real.sqrt (energy x)) 2 μ ↔ Integrable energy μ := by
  have heq : (fun x => Real.sqrt (energy x) ^ 2) =ᵐ[μ] energy :=
    henergy.mono fun x hx => Real.sq_sqrt hx
  constructor
  · intro hh
    exact (integrable_congr heq).mp hh.integrable_sq
  · intro he
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable he.aestronglyMeasurable)).mpr
    exact (integrable_congr heq).mpr he

/-- The square root of the integral of a nonnegative energy density agrees
with the genuine L2 norm of its square root. -/
theorem toReal_eLpNorm_sqrt_eq_sqrt_integral {energy : X → ℝ}
    (henergy : ∀ᵐ x ∂μ, 0 ≤ energy x) (he : Integrable energy μ) :
    (eLpNorm (fun x => Real.sqrt (energy x)) 2 μ).toReal =
      Real.sqrt (∫ x, energy x ∂μ) := by
  rw [toReal_eLpNorm_two_eq_sqrt_integral_sq ((memLp_sqrt_iff_integrable henergy).mpr he)]
  congr 1
  exact integral_congr_ae (henergy.mono fun x hx => Real.sq_sqrt hx)

end EnergyNorm

section ChartLift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual tangent vector represented by a fixed Euclidean chart direction.
The tangent trivialization supplies its zero value outside the chart. -/
def chartTangentLift (a : M) (v : EuStd) (x : M) : TangentSpace I x :=
  (trivializationAt E (TangentSpace I) a).symmL ℝ x (toEuclidean.symm v)

theorem contMDiffAt_chartTangentLift (a : M) (v : EuStd) {x : M}
    (hx : x ∈ (chartAt H a).source) :
    ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, chartTangentLift (I := I) a v y⟩ : TangentBundle I M)) x := by
  have hb : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have hv : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, toEuclidean.symm v⟩ : TotalSpace E (Bundle.Trivial M E))) x := by
    apply (contMDiffAt_section (F := E) (E := Bundle.Trivial M E) x).mpr
    change ContMDiffAt I 𝓘(ℝ, E) ∞ (fun _ : M => (toEuclidean.symm v : E)) x
    exact contMDiffAt_const
  exact ((trivializationAt E (TangentSpace I) a).contMDiffAt_symmL
    (IB := I) (n := ∞) hb).clm_bundle_apply hv

theorem chartESectionRepr_chartTangentLift (a : M) (v : EuStd) {x : M}
    (hx : x ∈ (chartAt H a).source) :
    chartESectionRepr (I := I) a (chartTangentLift a v) x = toEuclidean.symm v := by
  have hb : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  exact (trivializationAt E (TangentSpace I) a).continuousLinearMapAt_symmL hb _

end ChartLift

section ChartDerivative
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The exact selected-chart partial derivative, expressed back on the manifold. -/
def chartDerivative (a : M) (v : EuStd) (u : M → F) (x : M) : F :=
  mvfderiv I u x (chartTangentLift a v x)

omit [I.Boundaryless] in
theorem chartDerivative_tsupport (a : M) (v : EuStd) (u : M → F) :
    tsupport (chartDerivative (I := I) a v u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  change mvfderiv I u x (chartTangentLift a v x) = 0
  have he : u =ᶠ[𝓝 x] (fun _ => (0 : F)) := notMem_tsupport_iff_eventuallyEq.mp hn
  unfold mvfderiv
  rw [he.mfderiv_eq, mfderiv_const]
  simp only [ContinuousLinearMap.comp_zero, zero_apply]

omit [I.Boundaryless] in
theorem contMDiff_chartDerivative (a : M) (v : EuStd) {u : M → F}
    (hu : ContMDiff I 𝓘(ℝ, F) ∞ u)
    (hs : tsupport u ⊆ (chartAt H a).source) :
    ContMDiff I 𝓘(ℝ, F) ∞ (chartDerivative (I := I) a v u) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hY := contMDiffAt_chartTangentLift (I := I) a v (hs (chartDerivative_tsupport (I := I) a v u hx))
  have hd := (BundleConnectionSmooth4.contMDiffAt_mvfderiv_hom hu.contMDiffAt).clm_bundle_apply hY
  exact (contMDiffAt_section (IB := I) (F := F) (E := Bundle.Trivial M F) x).mp hd

theorem pushed_chartDerivative (a : M) (v : EuStd) {u : M → F}
    {K : Set M} (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source)
    (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) (huK : tsupport u ⊆ K) :
    pushed I a (chartDerivative (I := I) a v u) = fun y => fderiv ℝ (pushed I a u) y v := by
  funext y
  by_cases hy : y ∈ chartTargetEuclid (I := I) a
  · obtain ⟨z,hz,rfl⟩ := hy
    have hx : (extChartAt I a).symm z ∈ (chartAt H a).source := by
      simpa only [extChartAt_source] using (extChartAt I a).map_target hz
    rw [pushed_apply_of_mem I a _ ⟨z,hz,rfl⟩, ContinuousLinearEquiv.symm_apply_apply]
    rw [chartDerivative, DiracChartEstimate4.mvfderiv_eq_fderiv_pushed a hx
      (hu.mdifferentiable (by simp) _), chartESectionRepr_chartTangentLift a v hx,
      ContinuousLinearEquiv.apply_symm_apply, (extChartAt I a).right_inv hz]
  · rw [pushed_apply_of_notMem I a _ hy]
    have hn : y ∉ tsupport (pushed I a u) := by
      intro hs
      obtain ⟨x,hx,rfl⟩ := pushed_tsupport_subset I a hK hKa huK hs
      exact hy ⟨extChartAt I a x, (extChartAt I a).map_source
        (by simpa only [extChartAt_source] using hKa hx), rfl⟩
    rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]

end ChartDerivative

section InverseFrame
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (q : ∀ y : M, MetricTangentCoframe g y)

/-- Coefficients of a genuine tangent direction in the prescribed metric frame.
This uses the metric inner product, rather than an ambient tangent norm. -/
def inverseFrameCoefficient (Y : ∀ y : M, TangentSpace I y) (r : Fin 4) (x : M) : ℝ :=
  g.inner x (((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)) (Y x)

theorem sum_inverseFrameCoefficient (Y : ∀ y : M, TangentSpace I y) (x : M) :
    (∑ r : Fin 4, inverseFrameCoefficient g q Y r x •
      ((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)) = Y x := by
  have h := congrArg ((q x).toContinuousLinearEquiv g).symm
    ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr ((q x).toContinuousLinearEquiv g (Y x)))
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearEquiv.symm_apply_apply,
    inverseFrameCoefficient, MetricTangentCoframe.inner_symm_left,
    EuclideanSpace.inner_single_left, map_one, one_mul] using h

theorem contMDiffAt_inverseFrameCoefficient (Y : ∀ y : M, TangentSpace I y)
    {x : M} (r : Fin 4)
    (hq : ContMDiffAt I I.tangent ∞ (fun y =>
      (⟨y, ((q y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)⟩ :
        TangentBundle I M)) x)
    (hY : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => inverseFrameCoefficient g q Y r y) x := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  exact hq.inner_bundle hY

/-- A genuine fiber-linear covector is smooth on any smooth direction once its
values on the local metric-frame axes are smooth. -/
theorem contMDiffAt_apply_of_metricFrame
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ∀ y : M, TangentSpace I y →L[ℝ] F)
    (Y : ∀ y : M, TangentSpace I y) {x : M}
    (hq : ∀ r : Fin 4, ContMDiffAt I I.tangent ∞ (fun y =>
      (⟨y, ((q y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)⟩ :
        TangentBundle I M)) x)
    (hL : ∀ r : Fin 4, ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y =>
      L y (((q y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) x)
    (hY : ContMDiffAt I I.tangent ∞
      (fun y => (⟨y,Y y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y => L y (Y y)) x := by
  have heq (y : M) : L y (Y y) = ∑ r : Fin 4,
      inverseFrameCoefficient g q Y r y •
        L y (((q y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)) := by
    conv_lhs => rw [← sum_inverseFrameCoefficient g q Y y]
    simp only [map_sum, map_smul]
  simp_rw [heq]
  apply ContMDiffAt.sum
  intro r _
  exact (contMDiffAt_inverseFrameCoefficient g q Y r (hq r) hY).smul (hL r)

/-- A fixed compact set controls the true inverse-frame coefficients uniformly.
The constant is chosen before any section to which the directions are applied. -/
theorem exists_inverseFrameCoefficientBound (a : M)
    {K : Set M} (hK : IsCompact K) (ha : K ⊆ (chartAt H a).source)
    (hq : ∀ r : Fin 4, ∀ x ∈ K, ContMDiffAt I I.tangent ∞ (fun y =>
      (⟨y, ((q y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)⟩ :
        TangentBundle I M)) x)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K,
      (∑ r : Fin 4, ‖inverseFrameCoefficient g q (chartTangentLift a v) r x‖) ≤ B := by
  have hc : ContinuousOn (fun x => ∑ r : Fin 4,
      ‖inverseFrameCoefficient g q (chartTangentLift a v) r x‖) K := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply tendsto_finsetSum
    intro r _
    exact ((contMDiffAt_inverseFrameCoefficient g q _ r (hq r x hx)
      (contMDiffAt_chartTangentLift a v (ha hx))).continuousAt).norm
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc
  exact ⟨max B 0, le_max_right _ _, fun x hx =>
    (hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

end InverseFrame

section ActualEnergy
open MeasureTheory DifferentialGeometry.Integral.Measure ConnectionEnergy4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, NormedSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  (D : CovariantDerivative I F V) (g : SmoothRiemannianMetric I M)

/-- The actual positive metric contraction, with its intrinsic square root. -/
def connectionGradientNorm (s : ∀ y, V y) (x : M) : ℝ :=
  Real.sqrt (covariantEnergy D g s s x).re

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
theorem connectionGradientNorm_nonneg (s : ∀ y, V y) (x : M) :
    0 ≤ connectionGradientNorm D g s x := Real.sqrt_nonneg _

theorem connectionGradientNorm_coframe (s : ∀ y, V y) (x : M)
    (q : MetricTangentCoframe g x) :
    connectionGradientNorm D g s x = Real.sqrt (∑ r : Fin 4,
      ‖D s x ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖ ^ 2) := by
  rw [connectionGradientNorm, covariantEnergy_self D g s x q, Complex.ofReal_re]

theorem covariantEnergy_self_re_nonneg (s : ∀ y, V y) (x : M) :
    0 ≤ (covariantEnergy D g s s x).re := by
  rw [covariantEnergy_self D g s x (defaultMetricTangentCoframe g x), Complex.ofReal_re]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem norm_covariant_frame_le_connectionGradientNorm
    (s : ∀ y, V y) (x : M) (q : MetricTangentCoframe g x) (r : Fin 4) :
    ‖D s x ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖ ≤
      connectionGradientNorm D g s x := by
  rw [connectionGradientNorm_coframe D g s x q]
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun k : Fin 4 =>
    ‖D s x ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single k 1))‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ r)

theorem norm_covariant_chartTangentLift_le
    (q : ∀ y, MetricTangentCoframe g y) (a : M)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) (s : ∀ y, V y) (x : M) :
    ‖D s x (chartTangentLift a v x)‖ ≤
      (∑ r : Fin 4, ‖inverseFrameCoefficient g q (chartTangentLift a v) r x‖) *
        connectionGradientNorm D g s x := by
  rw [← sum_inverseFrameCoefficient g q (chartTangentLift a v) x, map_sum]
  calc
    _ ≤ ∑ r : Fin 4, ‖D s x
        (inverseFrameCoefficient g q (chartTangentLift a v) r x •
          ((q x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin 4, ‖inverseFrameCoefficient g q (chartTangentLift a v) r x‖ *
        connectionGradientNorm D g s x := by
      apply Finset.sum_le_sum
      intro r _
      rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left
        (norm_covariant_frame_le_connectionGradientNorm D g s x (q x) r) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

variable [InnerProductSpace ℂ F]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [HermitianSectionL2.UnitaryAtlas F V]
  (hD : D.ContMDiffCovariantDerivative ∞)
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  (q : ι → ∀ y, MetricTangentCoframe g y)
  (hframe : ∀ i, ∀ r : Fin 4, ContMDiffOn I I.tangent ∞ (fun y =>
    (⟨y, ((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)⟩ :
      TangentBundle I M)) (C.baseSet i))

include hD hframe in
theorem continuous_connectionGradientNorm (s : ContMDiffSection I F ∞ V) :
    Continuous (connectionGradientNorm D g s) :=
  Real.continuous_sqrt.comp
    (Complex.continuous_re.comp (contMDiff_covariantEnergy D g hD C q hframe s s).continuous)

section Compact
variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The real energy seminorm uses the existing unaveraged covariant contraction. -/
def connectionEnergyNorm (s : ∀ y, V y) : ℝ :=
  Real.sqrt (∫ x, (covariantEnergy D g s s x).re ∂riemannianVolumeMeasure I M g)

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [InnerProductSpace ℂ F]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [HermitianSectionL2.UnitaryAtlas F V] in
/-- The energy wrapper is nonnegative on the original section carrier. -/
theorem connectionEnergyNorm_nonneg (s : ∀ y, V y) :
    0 ≤ connectionEnergyNorm D g s := Real.sqrt_nonneg _

omit [InnerProductSpace ℂ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [HermitianSectionL2.UnitaryAtlas F V] in
/-- Squaring the genuine energy wrapper recovers the actual unaveraged integral. -/
theorem connectionEnergyNorm_sq (s : ∀ y, V y) :
    connectionEnergyNorm D g s ^ 2 =
      ∫ x, (covariantEnergy D g s s x).re ∂riemannianVolumeMeasure I M g := by
  exact Real.sq_sqrt (integral_nonneg (covariantEnergy_self_re_nonneg D g s))

include hD hframe in
theorem connectionGradientNorm_memLp (s : ContMDiffSection I F ∞ V) :
    MemLp (connectionGradientNorm D g s) 2 (riemannianVolumeMeasure I M g) :=
  (continuous_connectionGradientNorm D g hD C q hframe s).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hD hframe in
theorem connectionEnergyNorm_eq_L2 (s : ContMDiffSection I F ∞ V) :
    connectionEnergyNorm D g s =
      (eLpNorm (connectionGradientNorm D g s) 2 (riemannianVolumeMeasure I M g)).toReal := by
  have he : Integrable (fun x => (covariantEnergy D g s s x).re)
      (riemannianVolumeMeasure I M g) :=
    (Complex.continuous_re.comp (contMDiff_covariantEnergy D g hD C q hframe s s).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (toReal_eLpNorm_sqrt_eq_sqrt_integral
    (Filter.Eventually.of_forall (covariantEnergy_self_re_nonneg D g s)) he).symm

end Compact
end ActualEnergy

section CutoffConnection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (D : CovariantDerivative I F V)

omit [IsManifold I ∞ M] in
set_option backward.isDefEq.respectTransparency false in
theorem covariantDerivative_cutoff_apply (ρ : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I F ∞ V) (x : M) (X : TangentSpace I x) :
    D (ρ • s : ContMDiffSection I F ∞ V) x X =
      mvfderiv I ρ x X • s x + ρ x • D s x X := by
  have h := congrArg (fun L => L X) (D.isCovariantDerivativeOnUniv.leibniz
    (σ := s) (g := ρ) s.mdifferentiableAt ρ.mdifferentiableAt)
  change D (fun y => ρ y • s y) x X = _ at h
  simpa only [Pi.smul_apply, ContMDiffSection.coe_smulContMDiffMap,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, add_comm] using h

end CutoffConnection

section FiniteH1Assembly
open Bundle MeasureTheory
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [UnitaryAtlas F V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

/-- The same original smooth section and partition give a finite upper bound
for the actual H1 graph norm, with no assumed comparison constant. -/
private theorem norm_smoothEmbeddingH1_le_norm_add_sum_chart
    (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤ ‖s‖ +
      ∑ j, (‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
        ∑ k : Fin (Module.finrank ℝ E),
          ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
            (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖) := by
  classical
  have hsquare := smoothEmbeddingH1_norm_sq I g ρ a b ha hb s
  have hsum : 0 ≤ ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsumsquare : (∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ ^ 2) ≤
      (∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  have hproduct : 0 ≤ ‖s‖ * ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ :=
    mul_nonneg (norm_nonneg s) hsum
  calc
    _ ≤ ‖s‖ + ∑ j, ‖(graphMap I g ρ a b ha hb s).snd j‖ := by
      nlinarith [norm_nonneg (smoothEmbeddingH1 I g ρ a b ha hb s), norm_nonneg s]
    _ = _ := by
      congr 1
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_option]
      rfl


/-- Assemble fixed actual chart-value and coordinate-derivative estimates into
one bound on the original smooth H1 embedding. All constants precede the
universally quantified smooth section in the conclusion. -/
theorem smoothEmbeddingH1_uniform_bound_of_chart_bounds
    (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)
    (e : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g) → ℝ)
    (he : ∀ s, 0 ≤ e s)
    (Bval : J → ℝ) (Bderiv : J → Fin (Module.finrank ℝ E) → ℝ)
    (hBval : ∀ j, 0 ≤ Bval j) (hBderiv : ∀ j k, 0 ≤ Bderiv j k)
    (hval : ∀ s j,
      ‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ ≤
        Bval j * (‖s‖ + e s))
    (hderiv : ∀ s j k,
      ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
        (EuclideanSpace.single k 1) (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
        Bderiv j k * (‖s‖ + e s)) :
    0 ≤ 1 + ∑ j, (Bval j + ∑ k, Bderiv j k) ∧
      ∀ s, ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
        (1 + ∑ j, (Bval j + ∑ k, Bderiv j k)) * (‖s‖ + e s) := by
  constructor
  · exact add_nonneg zero_le_one (Finset.sum_nonneg fun j _ =>
      add_nonneg (hBval j) (Finset.sum_nonneg fun k _ => hBderiv j k))
  · intro s
    calc
      _ ≤ ‖s‖ + ∑ j,
          (‖smoothChartL2 I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j) s‖ +
            ∑ k : Fin (Module.finrank ℝ E),
              ‖derivativeL2Linear I (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
                (EuclideanSpace.single k 1)
                (toSection I (riemannianVolumeMeasure I M g) s)‖) :=
        norm_smoothEmbeddingH1_le_norm_add_sum_chart I g ρ a b ha hb s
      _ ≤ (‖s‖ + e s) + ∑ j,
          (Bval j * (‖s‖ + e s) + ∑ k, Bderiv j k * (‖s‖ + e s)) := by
        apply add_le_add (le_add_of_nonneg_right (he s))
        exact Finset.sum_le_sum fun j _ =>
          add_le_add (hval s j) (Finset.sum_le_sum fun k _ => hderiv s j k)
      _ = _ := by simp only [Finset.sum_mul, add_mul, one_mul]

end FiniteH1Assembly

section ChiralLocalLower
open DiracChartEstimate4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ y, MetricTangentCoframe g y)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance : ∀ x, IsScalarTower ℝ ℂ (C.negativeCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ negativeSpinors)

def positiveCutoffDerivativeBound (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) (x : M) : ℝ :=
  ‖chartDerivative (I := I) a v ρ x‖ + ‖ρ x‖ *
    ((∑ r : Fin 4, ‖inverseFrameCoefficient g (q (C.indexAt b)) (chartTangentLift (I := I) a v) r x‖) +
      ‖A.positiveForm (C.indexAt b) x (chartTangentLift (I := I) a v x)‖)

set_option backward.isDefEq.respectTransparency false in
theorem norm_positive_chartDerivative_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hxb : x ∈ C.baseSet (C.indexAt b)) :
    ‖chartDerivative (I := I) a v (cutoffCoordinates I b ρ s) x‖ ≤
      positiveCutoffDerivativeBound A g q a b ρ v x *
        (‖s x‖ + connectionGradientNorm A.positiveCovariantDerivative g s x) := by
  let Y := chartTangentLift (I := I) a v x
  let t : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber := ρ • s
  have he := positiveCoordinates_cutoff_eventuallyEq C b ρ s hxb
  have hd : mvfderiv I (coreChartCoordinates C.positiveRealCore (C.indexAt b) t) x =
      mvfderiv I (cutoffCoordinates I b ρ s) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq, he.self_of_nhds]
    rfl
  have hc := A.positiveCovariantDerivative_localFormula t.mdifferentiableAt
    (C.indexAt b) hxb Y
  rw [hd, he.self_of_nhds] at hc
  have hcoord : chartDerivative (I := I) a v (cutoffCoordinates I b ρ s) x =
      (C.positiveCore.localTriv (C.indexAt b) ⟨x,A.positiveCovariantDerivative t x Y⟩).2 -
        A.positiveForm (C.indexAt b) x Y (cutoffCoordinates I b ρ s x) := by
    exact eq_sub_of_add_eq hc.symm
  have hncoord : ‖(C.positiveCore.localTriv (C.indexAt b)
      ⟨x,A.positiveCovariantDerivative t x Y⟩).2‖ = ‖A.positiveCovariantDerivative t x Y‖ :=
    HermitianSectionLocalL2.norm_trivializationAt (F := positiveSpinors) b x hxb _
  have hvalue : ‖cutoffCoordinates I b ρ s x‖ = ‖ρ x‖ * ‖s x‖ := by
    rw [cutoffCoordinates,
      (trivializationAt positiveSpinors C.positiveCore.Fiber b).coe_linearMapAt_of_mem
        (R := ℂ) hxb, norm_smul,
      HermitianSectionLocalL2.norm_trivializationAt (F := positiveSpinors) b x hxb]
  have hlocal : ‖chartDerivative (I := I) a v (cutoffCoordinates I b ρ s) x‖ ≤
      ‖A.positiveCovariantDerivative t x Y‖ + ‖A.positiveForm (C.indexAt b) x Y‖ *
        (‖ρ x‖ * ‖s x‖) := by
    rw [hcoord]
    exact (norm_sub_le _ _).trans (add_le_add (le_of_eq hncoord)
      (((A.positiveForm (C.indexAt b) x Y).le_opNorm _).trans_eq (by rw [hvalue])))
  have hcov : ‖A.positiveCovariantDerivative t x Y‖ ≤
      ‖chartDerivative (I := I) a v ρ x‖ * ‖s x‖ + ‖ρ x‖ *
        ((∑ r : Fin 4, ‖inverseFrameCoefficient g (q (C.indexAt b))
          (chartTangentLift (I := I) a v) r x‖) * connectionGradientNorm A.positiveCovariantDerivative g s x) := by
    rw [show A.positiveCovariantDerivative t x Y =
      mvfderiv I ρ x Y • s x + ρ x • A.positiveCovariantDerivative s x Y from
        covariantDerivative_cutoff_apply A.positiveCovariantDerivative ρ s x Y]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (norm_covariant_chartTangentLift_le A.positiveCovariantDerivative g (q (C.indexAt b)) a v s x)
      (norm_nonneg _))
  have hG := connectionGradientNorm_nonneg A.positiveCovariantDerivative g s x
  have hJ : 0 ≤ ∑ r : Fin 4, ‖inverseFrameCoefficient g (q (C.indexAt b))
      (chartTangentLift (I := I) a v) r x‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hcross1 := mul_nonneg (norm_nonneg (chartDerivative (I := I) a v ρ x)) hG
  have hcross2 := mul_nonneg (mul_nonneg (norm_nonneg (ρ x)) hJ) (norm_nonneg (s x))
  have hcross3 := mul_nonneg (mul_nonneg (norm_nonneg (ρ x))
    (norm_nonneg (A.positiveForm (C.indexAt b) x Y))) hG
  dsimp only [positiveCutoffDerivativeBound, Y] at hlocal hcov hcross3 ⊢
  nlinarith only [hlocal,hcov,hcross1,hcross2,hcross3]

omit [I.Boundaryless] in
theorem continuousOn_positiveCutoffDerivativeBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) :
    ContinuousOn (positiveCutoffDerivativeBound A g q a b ρ v) (tsupport (ρ : M → ℝ)) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hn := (C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx)
  have hY := contMDiffAt_chartTangentLift (I := I) a v (ha hx)
  have hq (r : Fin 4) := (R.frame_smooth (C.indexAt b) r).contMDiffAt hn
  have hL := contMDiffAt_apply_of_metricFrame g (q (C.indexAt b))
    (A.positiveForm (C.indexAt b)) (chartTangentLift a v) hq
    (fun r => (R.positiveForm_smooth (C.indexAt b) r).contMDiffAt hn) hY
  apply ContinuousAt.add
  · exact ((contMDiff_chartDerivative a v ρ.contMDiff ha).continuous.continuousAt).norm
  · apply ρ.contMDiff.continuous.continuousAt.norm.mul
    apply ContinuousAt.add
    · apply tendsto_finsetSum
      intro r _
      exact ((contMDiffAt_inverseFrameCoefficient g (q (C.indexAt b))
        (chartTangentLift a v) r (hq r) hY).continuousAt).norm
    · exact hL.continuousAt.norm

theorem exists_positive_chartDerivative_cutoff_bound [CompactSpace M]
    (R : SpinCFrameRegularity4 A g q) (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber,
      ∀ x, ‖chartDerivative (I := I) a v (cutoffCoordinates I b ρ s) x‖ ≤
        B * (‖s x‖ + connectionGradientNorm A.positiveCovariantDerivative g s x) := by
  obtain ⟨B,hB⟩ := (isClosed_tsupport (ρ : M → ℝ)).isCompact.bddAbove_image
    (continuousOn_positiveCutoffDerivativeBound A g q R a b ρ ha hb v)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro s x
  by_cases hx : x ∈ tsupport (ρ : M → ℝ)
  · exact (norm_positive_chartDerivative_cutoff_le A g q a b ρ v s (hb hx)).trans
      (mul_le_mul_of_nonneg_right
        ((hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _))
        (add_nonneg (norm_nonneg _) (connectionGradientNorm_nonneg _ _ _ _)))
  · have hz : chartDerivative (I := I) a v (cutoffCoordinates I b ρ s) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx
        (cutoffCoordinates_tsupport I b ρ s (chartDerivative_tsupport a v _ h)))
    rw [hz,norm_zero]
    exact mul_nonneg (le_max_right _ _) (add_nonneg (norm_nonneg _)
      (connectionGradientNorm_nonneg _ _ _ _))

def negativeCutoffDerivativeBound (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) (x : M) : ℝ :=
  ‖chartDerivative (I := I) a v ρ x‖ + ‖ρ x‖ *
    ((∑ r : Fin 4, ‖inverseFrameCoefficient g (q (C.indexAt b)) (chartTangentLift (I := I) a v) r x‖) +
      ‖A.negativeForm (C.indexAt b) x (chartTangentLift (I := I) a v x)‖)

set_option backward.isDefEq.respectTransparency false in
theorem norm_negative_chartDerivative_cutoff_le (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4)))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hxb : x ∈ C.baseSet (C.indexAt b)) :
    ‖chartDerivative (I := I) a v (cutoffCoordinates I b ρ s) x‖ ≤
      negativeCutoffDerivativeBound A g q a b ρ v x *
        (‖s x‖ + connectionGradientNorm A.negativeCovariantDerivative g s x) := by
  let Y := chartTangentLift (I := I) a v x
  let t : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber := ρ • s
  have he := negativeCoordinates_cutoff_eventuallyEq C b ρ s hxb
  have hd : mvfderiv I (coreChartCoordinates C.negativeRealCore (C.indexAt b) t) x =
      mvfderiv I (cutoffCoordinates I b ρ s) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq, he.self_of_nhds]
    rfl
  have hc := A.negativeCovariantDerivative_localFormula t.mdifferentiableAt
    (C.indexAt b) hxb Y
  rw [hd, he.self_of_nhds] at hc
  have hcoord : chartDerivative (I := I) a v (cutoffCoordinates I b ρ s) x =
      (C.negativeCore.localTriv (C.indexAt b) ⟨x,A.negativeCovariantDerivative t x Y⟩).2 -
        A.negativeForm (C.indexAt b) x Y (cutoffCoordinates I b ρ s x) := by
    exact eq_sub_of_add_eq hc.symm
  have hncoord : ‖(C.negativeCore.localTriv (C.indexAt b)
      ⟨x,A.negativeCovariantDerivative t x Y⟩).2‖ = ‖A.negativeCovariantDerivative t x Y‖ :=
    HermitianSectionLocalL2.norm_trivializationAt (F := negativeSpinors) b x hxb _
  have hvalue : ‖cutoffCoordinates I b ρ s x‖ = ‖ρ x‖ * ‖s x‖ := by
    rw [cutoffCoordinates,
      (trivializationAt negativeSpinors C.negativeCore.Fiber b).coe_linearMapAt_of_mem
        (R := ℂ) hxb, norm_smul,
      HermitianSectionLocalL2.norm_trivializationAt (F := negativeSpinors) b x hxb]
  have hlocal : ‖chartDerivative (I := I) a v (cutoffCoordinates I b ρ s) x‖ ≤
      ‖A.negativeCovariantDerivative t x Y‖ + ‖A.negativeForm (C.indexAt b) x Y‖ *
        (‖ρ x‖ * ‖s x‖) := by
    rw [hcoord]
    exact (norm_sub_le _ _).trans (add_le_add (le_of_eq hncoord)
      (((A.negativeForm (C.indexAt b) x Y).le_opNorm _).trans_eq (by rw [hvalue])))
  have hcov : ‖A.negativeCovariantDerivative t x Y‖ ≤
      ‖chartDerivative (I := I) a v ρ x‖ * ‖s x‖ + ‖ρ x‖ *
        ((∑ r : Fin 4, ‖inverseFrameCoefficient g (q (C.indexAt b))
          (chartTangentLift (I := I) a v) r x‖) * connectionGradientNorm A.negativeCovariantDerivative g s x) := by
    rw [show A.negativeCovariantDerivative t x Y =
      mvfderiv I ρ x Y • s x + ρ x • A.negativeCovariantDerivative s x Y from
        covariantDerivative_cutoff_apply A.negativeCovariantDerivative ρ s x Y]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (norm_covariant_chartTangentLift_le A.negativeCovariantDerivative g (q (C.indexAt b)) a v s x)
      (norm_nonneg _))
  have hG := connectionGradientNorm_nonneg A.negativeCovariantDerivative g s x
  have hJ : 0 ≤ ∑ r : Fin 4, ‖inverseFrameCoefficient g (q (C.indexAt b))
      (chartTangentLift (I := I) a v) r x‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hcross1 := mul_nonneg (norm_nonneg (chartDerivative (I := I) a v ρ x)) hG
  have hcross2 := mul_nonneg (mul_nonneg (norm_nonneg (ρ x)) hJ) (norm_nonneg (s x))
  have hcross3 := mul_nonneg (mul_nonneg (norm_nonneg (ρ x))
    (norm_nonneg (A.negativeForm (C.indexAt b) x Y))) hG
  dsimp only [negativeCutoffDerivativeBound, Y] at hlocal hcov hcross3 ⊢
  nlinarith only [hlocal,hcov,hcross1,hcross2,hcross3]

omit [I.Boundaryless] in
theorem continuousOn_negativeCutoffDerivativeBound (R : SpinCFrameRegularity4 A g q)
    (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) :
    ContinuousOn (negativeCutoffDerivativeBound A g q a b ρ v) (tsupport (ρ : M → ℝ)) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hn := (C.isOpen_baseSet (C.indexAt b)).mem_nhds (hb hx)
  have hY := contMDiffAt_chartTangentLift (I := I) a v (ha hx)
  have hq (r : Fin 4) := (R.frame_smooth (C.indexAt b) r).contMDiffAt hn
  have hL := contMDiffAt_apply_of_metricFrame g (q (C.indexAt b))
    (A.negativeForm (C.indexAt b)) (chartTangentLift a v) hq
    (fun r => (R.negativeForm_smooth (C.indexAt b) r).contMDiffAt hn) hY
  apply ContinuousAt.add
  · exact ((contMDiff_chartDerivative a v ρ.contMDiff ha).continuous.continuousAt).norm
  · apply ρ.contMDiff.continuous.continuousAt.norm.mul
    apply ContinuousAt.add
    · apply tendsto_finsetSum
      intro r _
      exact ((contMDiffAt_inverseFrameCoefficient g (q (C.indexAt b))
        (chartTangentLift a v) r (hq r) hY).continuousAt).norm
    · exact hL.continuousAt.norm

theorem exists_negative_chartDerivative_cutoff_bound [CompactSpace M]
    (R : SpinCFrameRegularity4 A g q) (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber,
      ∀ x, ‖chartDerivative (I := I) a v (cutoffCoordinates I b ρ s) x‖ ≤
        B * (‖s x‖ + connectionGradientNorm A.negativeCovariantDerivative g s x) := by
  obtain ⟨B,hB⟩ := (isClosed_tsupport (ρ : M → ℝ)).isCompact.bddAbove_image
    (continuousOn_negativeCutoffDerivativeBound A g q R a b ρ ha hb v)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro s x
  by_cases hx : x ∈ tsupport (ρ : M → ℝ)
  · exact (norm_negative_chartDerivative_cutoff_le A g q a b ρ v s (hb hx)).trans
      (mul_le_mul_of_nonneg_right
        ((hB (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _))
        (add_nonneg (norm_nonneg _) (connectionGradientNorm_nonneg _ _ _ _)))
  · have hz : chartDerivative (I := I) a v (cutoffCoordinates I b ρ s) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx
        (cutoffCoordinates_tsupport I b ρ s (chartDerivative_tsupport a v _ h)))
    rw [hz,norm_zero]
    exact mul_nonneg (le_max_right _ _) (add_nonneg (norm_nonneg _)
      (connectionGradientNorm_nonneg _ _ _ _))

section IntegratedLower
open MeasureTheory HermitianSectionL2 DifferentialGeometry.Integral.Measure
variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

set_option backward.isDefEq.respectTransparency false in
theorem exists_positive_derivativeL2_le_energy
    (R : SpinCFrameRegularity4 A g q) (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖derivativeL2Linear I a b ρ.contMDiff ha hb v
        (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
      B * (‖s‖ + connectionEnergyNorm A.positiveCovariantDerivative g
        (toSection I (riemannianVolumeMeasure I M g) s)) := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨B,hB,hpoint⟩ := exists_positive_chartDerivative_cutoff_bound A g q R a b ρ ha hb v
  obtain ⟨D,hD,hpush⟩ := exists_pushed_eLpNorm_le (F := positiveSpinors) I g a hK ha
  refine ⟨D * B, mul_nonneg hD.le hB, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let s₀ := toSection I μ s
  let u := chartDerivative (I := I) a v (cutoffCoordinates I b ρ s₀)
  have hcut := contMDiff_cutoffCoordinates I b ρ.contMDiff hb s₀
  have hcutK := cutoffCoordinates_tsupport I b ρ s₀
  have hu : ContMDiff I 𝓘(ℝ, positiveSpinors) ∞ u :=
    contMDiff_chartDerivative a v hcut (hcutK.trans ha)
  have huK : tsupport u ⊆ tsupport (ρ : M → ℝ) :=
    (chartDerivative_tsupport a v _).trans hcutK
  have hum : MemLp u 2 μ := hu.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hsm : MemLp (fun x => ‖s₀ x‖) 2 μ :=
    (HermitianSectionLocalL2.continuous_norm_section s₀.contMDiff.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hDsm := BundleConnectionSmooth4.positiveCovariantDerivative_contMDiff A g q R
  have hgm := connectionGradientNorm_memLp A.positiveCovariantDerivative g hDsm C q R.frame_smooth s₀
  have hlocal := DiracChartEstimate4.toReal_eLpNorm_le_of_norm_le_add_sum
    (w := fun (_ : Unit) => connectionGradientNorm A.positiveCovariantDerivative g s₀)
    hB hu.continuous.aestronglyMeasurable hsm (fun _ => hgm)
    (fun x => by simpa only [norm_norm, Fintype.sum_unique, Real.norm_eq_abs,
      abs_of_nonneg (connectionGradientNorm_nonneg _ _ _ _), abs_norm, u] using hpoint s₀ x)
  have hpushReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) hum.ne) (hpush u hu huK)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le] at hpushReal
  have hglobal := hpushReal.trans (mul_le_mul_of_nonneg_left hlocal hD.le)
  have heq := pushed_chartDerivative a v hK ha hcut hcutK
  rw [heq] at hglobal
  rw [connectionEnergyNorm_eq_L2 A.positiveCovariantDerivative g hDsm C q R.frame_smooth s₀,
    smoothL2_norm_eq_eLpNorm_norm I μ s]
  simpa only [derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
    Fintype.sum_unique, chartCoordinatesLinear, mul_assoc, u, s₀, μ] using hglobal

set_option backward.isDefEq.respectTransparency false in
theorem exists_negative_derivativeL2_le_energy
    (R : SpinCFrameRegularity4 A g q) (a b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (ha : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖derivativeL2Linear I a b ρ.contMDiff ha hb v
        (toSection I (riemannianVolumeMeasure I M g) s)‖ ≤
      B * (‖s‖ + connectionEnergyNorm A.negativeCovariantDerivative g
        (toSection I (riemannianVolumeMeasure I M g) s)) := by
  have hK : IsCompact (tsupport (ρ : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨B,hB,hpoint⟩ := exists_negative_chartDerivative_cutoff_bound A g q R a b ρ ha hb v
  obtain ⟨D,hD,hpush⟩ := exists_pushed_eLpNorm_le (F := negativeSpinors) I g a hK ha
  refine ⟨D * B, mul_nonneg hD.le hB, ?_⟩
  intro s
  let μ := riemannianVolumeMeasure I M g
  let s₀ := toSection I μ s
  let u := chartDerivative (I := I) a v (cutoffCoordinates I b ρ s₀)
  have hcut := contMDiff_cutoffCoordinates I b ρ.contMDiff hb s₀
  have hcutK := cutoffCoordinates_tsupport I b ρ s₀
  have hu : ContMDiff I 𝓘(ℝ, negativeSpinors) ∞ u :=
    contMDiff_chartDerivative a v hcut (hcutK.trans ha)
  have huK : tsupport u ⊆ tsupport (ρ : M → ℝ) :=
    (chartDerivative_tsupport a v _).trans hcutK
  have hum : MemLp u 2 μ := hu.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hsm : MemLp (fun x => ‖s₀ x‖) 2 μ :=
    (HermitianSectionLocalL2.continuous_norm_section s₀.contMDiff.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hDsm := BundleConnectionSmooth4.negativeCovariantDerivative_contMDiff A g q R
  have hgm := connectionGradientNorm_memLp A.negativeCovariantDerivative g hDsm C q R.frame_smooth s₀
  have hlocal := DiracChartEstimate4.toReal_eLpNorm_le_of_norm_le_add_sum
    (w := fun (_ : Unit) => connectionGradientNorm A.negativeCovariantDerivative g s₀)
    hB hu.continuous.aestronglyMeasurable hsm (fun _ => hgm)
    (fun x => by simpa only [norm_norm, Fintype.sum_unique, Real.norm_eq_abs,
      abs_of_nonneg (connectionGradientNorm_nonneg _ _ _ _), abs_norm, u] using hpoint s₀ x)
  have hpushReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) hum.ne) (hpush u hu huK)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le] at hpushReal
  have hglobal := hpushReal.trans (mul_le_mul_of_nonneg_left hlocal hD.le)
  have heq := pushed_chartDerivative a v hK ha hcut hcutK
  rw [heq] at hglobal
  rw [connectionEnergyNorm_eq_L2 A.negativeCovariantDerivative g hDsm C q R.frame_smooth s₀,
    smoothL2_norm_eq_eLpNorm_norm I μ s]
  simpa only [derivativeL2Linear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
    Fintype.sum_unique, chartCoordinatesLinear, mul_assoc, u, s₀, μ] using hglobal

set_option backward.isDefEq.respectTransparency false in
/-- A fixed geometry and partition constant bounds the original positive H1 norm
by the original L2 norm and the actual connection energy. -/
theorem exists_positive_H1_le_energy
    (R : SpinCFrameRegularity4 A g q) {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : PositiveSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
        B * (‖s‖ + connectionEnergyNorm A.positiveCovariantDerivative g
          (toSection I (riemannianVolumeMeasure I M g) s)) := by
  classical
  choose Bv hBv hv using fun j =>
    exists_chartCoordinates_norm_le (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
  choose Bd hBd hd using fun j k =>
    exists_positive_derivativeL2_le_energy A g q R (a j) (b j) (ρ j) (ha j) (hb j)
      (EuclideanSpace.single k 1)
  have h := smoothEmbeddingH1_uniform_bound_of_chart_bounds I g ρ a b ha hb
    (fun s : PositiveSmoothL2 C g => connectionEnergyNorm A.positiveCovariantDerivative g
      (toSection I (riemannianVolumeMeasure I M g) s))
    (fun _ => Real.sqrt_nonneg _) Bv Bd (fun j => (hBv j).le) hBd
    (fun s j => (hv j s).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (hBv j).le))
    (fun s j k => hd j k s)
  exact ⟨_,h.1,h.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- A fixed geometry and partition constant bounds the original negative H1 norm
by the original L2 norm and the actual connection energy. -/
theorem exists_negative_H1_le_energy
    (R : SpinCFrameRegularity4 A g q) {J : Type*} [Fintype J]
    (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : NegativeSmoothL2 C g,
      ‖smoothEmbeddingH1 I g ρ a b ha hb s‖ ≤
        B * (‖s‖ + connectionEnergyNorm A.negativeCovariantDerivative g
          (toSection I (riemannianVolumeMeasure I M g) s)) := by
  classical
  choose Bv hBv hv using fun j =>
    exists_chartCoordinates_norm_le (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g (a j) (b j) (ρ j).contMDiff (ha j) (hb j)
  choose Bd hBd hd using fun j k =>
    exists_negative_derivativeL2_le_energy A g q R (a j) (b j) (ρ j) (ha j) (hb j)
      (EuclideanSpace.single k 1)
  have h := smoothEmbeddingH1_uniform_bound_of_chart_bounds I g ρ a b ha hb
    (fun s : NegativeSmoothL2 C g => connectionEnergyNorm A.negativeCovariantDerivative g
      (toSection I (riemannianVolumeMeasure I M g) s))
    (fun _ => Real.sqrt_nonneg _) Bv Bd (fun j => (hBv j).le) hBd
    (fun s j => (hv j s).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (hBv j).le))
    (fun s j k => hd j k s)
  exact ⟨_,h.1,h.2⟩

end IntegratedLower



end ChiralLocalLower
end IndexTheory.Index.Spin4.ConnectionH1Comparison4
