/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
import DifferentialGeometry.Geometry.Curvature.RicciUniformPerturbation
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Background
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import DifferentialGeometry.Geometry.Curvature.OpenEmbeddingPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeGrowth
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ObservationTower
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.InitialScalarBarrier
import Mathlib.Topology.Order.MonotoneConvergence
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricConvergence
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
import DifferentialGeometry.Geometry.Operator.CutoffSupport
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Curvature.SectionalRicciBound
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Convergence.ScalingLimit

section

/-! # The expanding Einstein defect and its directional evaluations -/

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.LateBall

open Geometry.Curvature Geometry.Connection Geometry.Riemannian Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- The Hilbert–Schmidt norm of the tensor 2t Ric + g. -/
def einsteinDefectNorm (g : SmoothRiemannianMetric I M) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S g x 2 ((2 * t) • metricRicciAt g x + metricTensorField g x))

/-- Hilbert–Schmidt control bounds the value on every diagonal, with the
square of the actual length of the tangent vector. -/
theorem abs_einstein_defect_diagonal_le (g : SmoothRiemannianMetric I M) (t : ℝ)
    (x : M) (v : TangentSpace I x) :
    |2 * t * metricRicciAt g x (vec2 v v) + g.inner x v v| ≤
      einsteinDefectNorm g t x * g.inner x v v := by
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  have hp := abs_apply_le_sqrt_normSq0S g x 2 e he
    ((2 * t) • metricRicciAt g x + metricTensorField g x) (vec2 v v)
  have hv : vec2 v v = fun _ : Fin 2 => v := by funext j; fin_cases j <;> rfl
  change |2 * t * metricRicciAt g x (vec2 v v) + metricTensorField g x (vec2 v v)| ≤
    einsteinDefectNorm g t x * _ at hp
  rw [metricTensorField_apply, hv] at hp
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.sq_sqrt (metric_inner_self_nonneg g x v)] at hp
  simpa only [hv] using hp

variable [T2Space M] [I.Boundaryless]

/-- A three-frame converts the same tensor defect into a quantitative
sectional-curvature estimate on its first two directions. -/
theorem sectional_curvature_of_einstein_defect
    (g : SmoothRiemannianMetric I M) (x : M) (t : ℝ)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    |4 * t * sectionalCurvature g x (e 0) (e 1) + 1| ≤ 3 * einsteinDefectNorm g t x := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by
    simpa using Module.finrank_eq_card_basis e
  have hsc := metricScalarAt_eq_orthonormal_trace g x e he
  rw [Fin.sum_univ_three] at hsc
  have hR : metricRm04StandardAt g x (e 0) (e 1) (e 1) (e 0) =
      ricciTensor g x (e 1) (e 1) + ricciTensor g x (e 0) (e 0) - metricScalarAt g x / 2 := by
    rw [metricRm04StdAt_eq_ricci3 g x hdim]
    simp [he, metricRicciAt_apply_eq_ricciTensor, sub_eq_add_neg]
  have hsect : sectionalCurvature g x (e 0) (e 1) =
      metricRm04StandardAt g x (e 0) (e 1) (e 1) (e 0) := by
    rw [sectionalCurvature_eq_metricRm04StandardAt_div]
    simp [he]
  have heval (i : Fin 3) :
      |2 * t * ricciTensor g x (e i) (e i) + 1| ≤ einsteinDefectNorm g t x := by
    simpa only [metricRicciAt_apply_eq_ricciTensor, he, ite_true, mul_one]
      using abs_einstein_defect_diagonal_le g t x (e i)
  rw [hsect, hR, hsc]
  obtain ⟨h₀, h₀'⟩ := abs_le.mp (heval 0)
  obtain ⟨h₁, h₁'⟩ := abs_le.mp (heval 1)
  obtain ⟨h₂, h₂'⟩ := abs_le.mp (heval 2)
  rw [abs_le]
  constructor <;> linarith

end DifferentialGeometry.PDE.RicciFlow.LateBall

end

end

section

/-! # The expanding Einstein defect on the approximating metrics

The comparison map identifies the tensors on one chart. An explicit quadratic
estimate converts closeness through two metric derivatives into smallness of
the Hilbert--Schmidt norm of 2t Ric + g in the approximating metric itself.
-/

noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.ThickBackward

open Geometry.Curvature Geometry.Operator Tensor0SBundle Tensor.Coordinates LateBall
open Surgery.Topology CheegerGromovCompactness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

private local instance : IsManifold ThreeModel 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- On a three-dimensional comparison chart, an expanding Einstein metric g
and a nearby metric f have explicitly close Einstein defects. Only the value
and the first two derivatives of f-g in the reference metric g are used. -/
theorem einstein_defect_bound_of_two_metric_derivatives
    (f g : SmoothRiemannianMetric ThreeModel M) (x : M) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hjet : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k f g g x ≤ ε)
    (hEin : metricRicciAt g x = (-1 / (2 * t)) • metricTensor0S g x) :
    einsteinDefectNorm f t x ≤ 6 * (1440 * t + 1) * ε := by
  obtain ⟨e, he⟩ := exists_orthonormalBasisAt f x (by
    change Module.finrank ℝ ThreeSpace = 3
    simp [ThreeSpace])
  have he' : ∀ i j, f.inner x (e i) (e j) = if i = j then 1 else 0 := he
  have hmetric (v w : TangentSpace ThreeModel x) :
      |f.inner x v w - g.inner x v w| ≤
        ε * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) :=
    (metricDifference_abs_le f g g x v w).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hjet 0 (by decide)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))
  have hunit (i : Fin 3) : g.inner x (e i) (e i) ≤ 2 := by
    have h := hmetric (e i) (e i)
    rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)] at h
    simp only [he', ite_true] at h
    linarith [(abs_le.mp h).1,
      mul_le_mul_of_nonneg_right hhalf (metric_inner_self_nonneg g x (e i))]
  have hp (i j : Fin 3) :
      Real.sqrt (g.inner x (e i) (e i)) * Real.sqrt (g.inner x (e j) (e j)) ≤ 2 := by
    have h := mul_le_mul (Real.sqrt_le_sqrt (hunit i)) (Real.sqrt_le_sqrt (hunit j))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  have heval (v w : TangentSpace ThreeModel x) :
      2 * t * ricciTensor g x v w + g.inner x v w = 0 := by
    have h := congrArg (fun A : Tensor0SSpace 2 ThreeModel x => A (vec2 v w)) hEin
    change metricRicciAt g x (vec2 v w) = (-1 / (2 * t)) * metricTensor0S g x (vec2 v w) at h
    rw [metricRicciAt_apply_eq_ricciTensor, metricTensor0S_apply] at h
    change ricciTensor g x v w = (-1 / (2 * t)) * g.inner x v w at h
    rw [h]
    field_simp
    ring
  let A := (2 * t) • metricRicciAt f x + metricTensorField f x
  have hbound (slots : Fin 2 → Fin 3) :
      |component0S e A slots| ≤ 2 * (1440 * t + 1) * ε := by
    let v := e (slots 0)
    let w := e (slots 1)
    have h := abs_ricci_difference_bound_of_small_metric_derivatives f g x ε hhalf hjet v w
    rw [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace]] at h
    norm_num only [Nat.cast_ofNat, show (240:ℝ) * 3 = 720 by norm_num] at h
    have hm := hmetric v w
    have hc : Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) ≤ 2 := hp _ _
    rw [mul_assoc (720 * ε)] at h
    rw [mul_assoc ε] at hm
    have hr := h.trans (mul_le_mul_of_nonneg_left hc (by positivity))
    have hg := hm.trans (mul_le_mul_of_nonneg_left hc hε)
    have hslots : (fun j => e (slots j)) = vec2 v w := by funext j; fin_cases j <;> rfl
    rw [component0S_apply, hslots]
    change |2 * t * metricRicciAt f x (vec2 v w) + metricTensorField f x (vec2 v w)| ≤ _
    rw [metricRicciAt_apply_eq_ricciTensor, metricTensorField_apply]
    change |2 * t * ricciTensor f x v w + f.inner x v w| ≤ _
    calc
      _ = |2 * t * (ricciTensor f x v w - ricciTensor g x v w) +
          (f.inner x v w - g.inner x v w)| := by congr 1; linarith [heval v w]
      _ ≤ |2 * t * (ricciTensor f x v w - ricciTensor g x v w)| +
          |f.inner x v w - g.inner x v w| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * t)]
                  nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * t)]
  have hnorm := sqrt_normSq0S_le_card_of_component_bound f x 2 e
    (metricInverseInBasis_of_orthonormal f e he) A _ (by positivity) hbound
  norm_num [Fintype.card_fun] at hnorm
  change Real.sqrt (normSq0S f x 2 A) ≤ _
  rw [normSq0S_eq_inner]
  linarith only [hnorm]

/-- On any compact subset of a rescaled comparison chart carrying an expanding
Einstein metric, the approximating defects tend uniformly to zero. The
compacts may contain their marked center at the terminal time. -/
theorem eventually_einstein_defect_lt_on_compact_of_C2
    {F : ℕ → SmoothRiemannianMetric ThreeModel M}
    (g R : SmoothRiemannianMetric ThreeModel M) {K : Set M} (hK : IsCompact K)
    (hconv : MetricCPConvergenceOn K 2 F g R) {t ξ : ℝ} (ht : 0 < t) (hξ : 0 < ξ)
    (hEin : ∀ x ∈ K, metricRicciAt g x = (-1 / (2 * t)) • metricTensor0S g x) :
    ∀ᶠ i in atTop, ∀ x ∈ K, einsteinDefectNorm (F i) t x < ξ := by
  let C := 6 * (1440 * t + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  let ε := min (1 / 2 : ℝ) (ξ / (2 * C))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := (hconv.change_reference hK g) ε hε
  filter_upwards [eventually_ge_atTop N] with i hi x hx
  have hjet (k) (hk : k ≤ 2) := (derivNorm_le_sup hK hk (F i) g g hx).trans (hN i hi).le
  have hb := einstein_defect_bound_of_two_metric_derivatives (F i) g x ht hε.le
    (min_le_left _ _) hjet (hEin x hx)
  have hu := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp (min_le_right (1 / 2) (ξ / (2 * C)))
  change ε * (2 * C) ≤ ξ at hu
  change einsteinDefectNorm (F i) t x ≤ C * ε at hb
  linarith

end DifferentialGeometry.PDE.RicciFlow.ThickBackward

end

end

section

/-! # Reading the Einstein defect back on the physical marked slice

Rescaling a metric and time by the same factor preserves the norm of
2t Ric + g. A local comparison map preserves the same norm at its image.
The source manifold and its physical observation time may vary with the index.
-/

noncomputable section

open Set Filter Manifold Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.ThickBackward

open Geometry.Curvature Geometry.Operator Geometry.Riemannian Geometry.Tensor Tensor0SBundle
open Surgery.Topology CheegerGromovCompactness LateBall

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

private local instance : IsManifold ThreeModel 1 M := IsManifold.of_le (n := ∞) (by decide)

omit [T2Space M] in
/-- The physical and parabolically rescaled Einstein defects have exactly the
same Hilbert--Schmidt norm. -/
theorem einstein_defect_under_parabolic_scaling (g : SmoothRiemannianMetric ThreeModel M)
    (x : M) (t c : ℝ) (hc : 0 < c) :
    einsteinDefectNorm (scaleMetric c hc g) (c * t) x = einsteinDefectNorm g t x := by
  have hgt : metricTensorField (scaleMetric c hc g) x = c • metricTensorField g x := by
    ext v
    simp [metricTensorField_apply, scaleMetric_inner, smul_eq_mul]
  unfold einsteinDefectNorm
  rw [metricRicciAt_scaleMetric, hgt, show 2 * (c * t) = c * (2 * t) by ring,
    ← smul_smul, ← smul_add, normSq0S_scale, normSq0S_smul]
  congr 1
  field_simp

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N]

/-- A local comparison diffeomorphism preserves the full tensor norm. The map
only needs to be defined on the comparison patch. -/
theorem einstein_defect_under_comparison_map (g : SmoothRiemannianMetric ThreeModel N)
    (φ : M → N) (hφ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ φ) (t : ℝ) (x : M) :
    einsteinDefectNorm (localPullMetric g φ hφ) t x = einsteinDefectNorm g t (φ x) := by
  let U := localPullMetric g φ hφ
  let A := (2 * t) • metricRicci U + metricTensorField U
  let B := (2 * t) • metricRicci g + metricTensorField g
  have hp (y : M) (v : Fin 2 → TangentSpace ThreeModel y) :
      A y v = B (φ y) (fun j => mfderiv ThreeModel ThreeModel φ y (v j)) := by
    change (2 * t) * metricRicciAt (localPullMetric g φ hφ) y v +
      metricTensorField (localPullMetric g φ hφ) y v =
      (2 * t) * metricRicciAt g (φ y) _ + metricTensorField g (φ y) _
    rw [metricRicciAt_localPullMetric g φ hφ, metricTensorField_apply, metricTensorField_apply,
      localPullMetric_inner]
  exact congrArg Real.sqrt (normSq0S_iterCov_localPullMetric g φ hφ A B hp 0 x)

/-- When the normalized comparison metrics converge through two derivatives
to an expanding Einstein metric, the small-defect estimate holds on the
images of a whole compact set in the physical time slices Qᵢt. -/
theorem eventually_physical_defect_lt_on_chart_images
    {P : ℕ → OrientedThreeStage} (g : ∀ i, (P i).Metric)
    (φ : ∀ i, M → (P i).Carrier) (hφ : ∀ i, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (φ i))
    {Q : ℕ → ℝ} (hQ : ∀ i, 0 < Q i) (h R : SmoothRiemannianMetric ThreeModel M)
    {K : Set M} (hK : IsCompact K)
    (hconv : MetricCPConvergenceOn K 2
      (fun i => localPullMetric (scaleMetric (Q i)⁻¹ (inv_pos.mpr (hQ i)) (g i)) (φ i) (hφ i))
      h R) {t ξ : ℝ} (ht : 0 < t) (hξ : 0 < ξ)
    (hEin : ∀ x ∈ K, metricRicciAt h x = (-1 / (2 * t)) • metricTensor0S h x) :
    ∀ᶠ i in atTop, ∀ x ∈ K, einsteinDefectNorm (g i) (Q i * t) (φ i x) < ξ := by
  filter_upwards [eventually_einstein_defect_lt_on_compact_of_C2 h R hK hconv ht hξ hEin]
    with i hi x hx
  have h₁ := hi x hx
  rw [einstein_defect_under_comparison_map] at h₁
  have h₂ := einstein_defect_under_parabolic_scaling (g i) (φ i x) (Q i * t) (Q i)⁻¹
    (inv_pos.mpr (hQ i))
  rw [inv_mul_cancel_left₀ (hQ i).ne'] at h₂
  rwa [h₂] at h₁

end DifferentialGeometry.PDE.RicciFlow.ThickBackward

end

end

section

/-! # Normalized volume loss on smooth slabs and through surgery

At positive age `u = t + c`, the normalized volume of a closed Ricci flow has
derivative minus the weighted integral of `R + n / (2 * u)`. Under the
parabolic change of variables `t = Q * s`, the metric and the age are both
divided by `Q`, so this instantaneous integral acquires exactly the time
Jacobian `Q`.

On a finite three-dimensional surgery history, assume a scalar lower bound at
time zero and a compact terminal volume comparison for each controlled cap.
The integral of the defect over selected regions of the smooth stages, from
any observation time through the final slice, is bounded by the drop of the
normalized volume. The conclusion includes integrability up to surgery times.
-/

noncomputable section

open Set Filter MeasureTheory DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The normalized Riemannian volume of a metric at age `u`. -/
def normalizedVolume [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (u : ℝ) : ℝ :=
  u ^ (-(Module.finrank ℝ E : ℝ) / 2) * (riemannianVolumeMeasure I M g univ).toReal

/-- Integral on a spatial set of the scalar curvature above the expanding lower
barrier, with the same age weight as the normalized volume. -/
def normalizedScalarDefectIntegral [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (u : ℝ) (A : Set M) : ℝ :=
  u ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    ∫ x in A, (metricScalarAt g x + (Module.finrank ℝ E : ℝ) / (2 * u))
      ∂riemannianVolumeMeasure I M g

/-- Dividing the metric and its age by the physical time scale multiplies the
weighted curvature integral by exactly the Jacobian of the time substitution. -/
theorem normalizedScalarDefectIntegral_rescale [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (A : Set M) {Q u : ℝ} (hQ : 0 < Q) (hu : 0 < u) :
    normalizedScalarDefectIntegral (scaleMetric Q⁻¹ (inv_pos.mpr hQ) g) (u / Q) A =
      Q * normalizedScalarDefectIntegral g u A := by
  let n := Module.finrank ℝ E
  let p : ℝ := -(n : ℝ) / 2
  have hvolume : (Real.sqrt Q⁻¹) ^ n = Q ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt _ (inv_nonneg.mpr hQ.le),
      ← Real.rpow_neg_eq_inv_rpow]
    congr 1
    dsimp [p]
    ring
  have hscalar (x : M) : metricScalarAt (scaleMetric Q⁻¹ (inv_pos.mpr hQ) g) x +
      (n : ℝ) / (2 * (u / Q)) = Q * (metricScalarAt g x + (n : ℝ) / (2 * u)) := by
    rw [metricScalarAt_scaleMetric, inv_inv]
    field_simp
  unfold normalizedScalarDefectIntegral
  change (u / Q) ^ p * (∫ x in A, _ + (n : ℝ) / (2 * (u / Q)) ∂_) = _
  simp_rw [hscalar]
  rw [volume_scaleMetric, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hvolume,
    integral_const_mul, Real.div_rpow hu.le hQ.le]
  let m := ∫ x in A, (metricScalarAt g x + (n : ℝ) / (2 * u)) ∂riemannianVolumeMeasure I M g
  change u ^ p / Q ^ p * (Q ^ p * (Q * m)) = Q * (u ^ p * m)
  rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hQ p).ne']
  ring

/-- The integral on a (possibly moving) family of subsets is unchanged by the
parabolic rescaling once time is integrated. The same physical sets are
tested at time `Q * s` on both sides. -/
theorem intervalIntegral_normalizedScalarDefectIntegral_rescale [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (A : ℝ → Set M) {Q a b c : ℝ} (hQ : 0 < Q)
    (hu : ∀ s ∈ uIcc a b, 0 < Q * s + c) :
    (∫ s in a..b, normalizedScalarDefectIntegral
      (scaleMetric Q⁻¹ (inv_pos.mpr hQ) (g (Q * s))) (s + c / Q) (A (Q * s))) =
      ∫ t in Q * a..Q * b, normalizedScalarDefectIntegral (g t) (t + c) (A t) := by
  calc
    _ = ∫ s in a..b, Q * normalizedScalarDefectIntegral
        (g (Q * s)) (Q * s + c) (A (Q * s)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have heq : s + c / Q = (Q * s + c) / Q := by field_simp
      dsimp only
      rw [heq, normalizedScalarDefectIntegral_rescale _ _ hQ (hu s hs)]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      exact intervalIntegral.smul_integral_comp_mul_left
        (fun t => normalizedScalarDefectIntegral (g t) (t + c) (A t)) Q

section Compact

variable [CompactSpace M] {D : RealTimeInterval}

private theorem normalizedScalarDefectIntegral_univ
    (g : SmoothRiemannianMetric I M) (u : ℝ) :
    normalizedScalarDefectIntegral g u univ =
      u ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ((∫ x, metricScalarAt g x ∂riemannianVolumeMeasure I M g) +
          (riemannianVolumeMeasure I M g univ).toReal *
            ((Module.finrank ℝ E : ℝ) / (2 * u))) := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hR := (metricScalar_smooth g).continuous.integrable_of_hasCompactSupport
    (μ := riemannianVolumeMeasure I M g) (HasCompactSupport.of_compactSpace _)
  simp only [normalizedScalarDefectIntegral, Measure.restrict_univ,
    integral_add hR (integrable_const _),
    integral_const, Measure.real_def, smul_eq_mul]

/-- The derivative of the normalized volume is minus the actual scalar defect
integral on the entire compact slice. -/
theorem SolutionOn.hasDerivAt_normalizedVolume
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t c : ℝ} (ht : t ∈ D.regular) (hu : 0 < t + c) :
    HasDerivAt (fun s => normalizedVolume (S.family.metric s) (s + c))
      (-normalizedScalarDefectIntegral (S.family.metric t) (t + c) univ) t := by
  let p : ℝ := -(Module.finrank ℝ E : ℝ) / 2
  have hw : HasDerivAt (fun s : ℝ => (s + c) ^ p) (p * (t + c) ^ (p - 1)) t := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id t).add_const c).rpow_const (p := p) (Or.inl hu.ne'))
  apply (hw.mul (S.hasDerivAt_volume hS ht)).congr_deriv
  rw [normalizedScalarDefectIntegral_univ, Real.rpow_sub_one hu.ne']
  change _ + (t + c) ^ p * (-(∫ x, metricScalarAt (S.family.metric t) x
    ∂riemannianVolumeMeasure I M (S.family.metric t))) = _
  dsimp [p]
  rw [div_mul_eq_div_div]
  ring

/-- For a fixed measurable subset of a compact slice, its normalized scalar
defect integral depends continuously on time, including endpoints in the flow
carrier. -/
theorem SolutionOn.continuousOn_normalizedScalarDefectIntegral
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {J : Set ℝ} (hJ : J ⊆ D.carrier) {c : ℝ} (hu : ∀ t ∈ J, 0 < t + c)
    {A : Set M} (hA : MeasurableSet A) :
    ContinuousOn (fun t => normalizedScalarDefectIntegral (S.family.metric t) (t + c) A) J := by
  let g := S.family.metric
  let q := g 0
  let μ := riemannianVolumeMeasure I M q
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  let n : ℝ := Module.finrank ℝ E
  let F (t : ℝ) (x : M) := S.scalar t x + n / (2 * (t + c))
  have hρ := riemannianVolumeDensity_family_continuousOn q g
    hS.smoothMetric.metricTensor_cont.continuousOn_chartGram
  have hF : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (J ×ˢ univ) := by
    apply (hS.scalarCont.mono (prod_mono hJ Subset.rfl)).add
    exact continuousOn_const.div (continuousOn_const.mul (continuousOn_fst.add continuousOn_const))
      (fun p hp => mul_ne_zero (by norm_num) (hu p.1 hp.1).ne')
  have hprod := (hρ.mono (prod_mono hJ Subset.rfl)).mul hF
  have hc := _root_.continuousOn_integral_of_compact_support (μ := μ.restrict A)
    (f := fun t x => riemannianVolumeDensity q (g t) x * F t x)
    (s := J) isCompact_univ hprod (fun _ x _ hx => (hx (mem_univ x)).elim)
  apply ((continuousOn_id.add continuousOn_const).rpow_const
    (p := -(Module.finrank ℝ E : ℝ) / 2) (fun t ht => Or.inl (hu t ht).ne')).mul
  apply hc.congr
  intro t _
  change (∫ x in A, F t x ∂riemannianVolumeMeasure I M (g t)) =
    ∫ x in A, riemannianVolumeDensity q (g t) x * F t x ∂μ
  rw [← integral_indicator hA, integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q,
    ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A <;> simp [hx, smul_eq_mul]

/-- On a smooth slab (possibly closed only at its two time endpoints), the
integrated defect equals the difference of its normalized endpoint volumes. -/
theorem SolutionOn.intervalIntegral_normalizedScalarDefectIntegral
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b c : ℝ} (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (ha : 0 < a + c) :
    (∫ t in a..b, normalizedScalarDefectIntegral (S.family.metric t) (t + c) univ) =
      normalizedVolume (S.family.metric a) (a + c) -
        normalizedVolume (S.family.metric b) (b + c) := by
  have hu (t : ℝ) (ht : t ∈ Icc a b) : 0 < t + c := ha.trans_le (add_le_add_left ht.1 c)
  have hcont : ContinuousOn (fun t => -normalizedVolume (S.family.metric t) (t + c)) (Icc a b) :=
    (((continuousOn_id.add continuousOn_const).rpow_const
      (fun t ht => Or.inl (hu t ht).ne')).mul ((S.continuousOn_volume hS).mono hslab)).neg
  have hc := S.continuousOn_normalizedScalarDefectIntegral hS hslab hu MeasurableSet.univ
  have hint : IntervalIntegrable (fun t => normalizedScalarDefectIntegral (S.family.metric t)
      (t + c) univ) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hab]
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun t ht => by simpa only [neg_neg, Pi.neg_def] using
      (S.hasDerivAt_normalizedVolume hS (hreg ht) (hu t ⟨ht.1.le, ht.2.le⟩)).neg) hint
  simpa only [neg_sub_neg] using heq

/-- Under the scalar lower barrier, the defect in any fixed measurable subset
of a smooth slab is bounded by the normalized volume drop of the whole flow. -/
theorem SolutionOn.set_defectIntegral_le_normalizedVolume_drop
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b c : ℝ} (hab : a ≤ b) (hslab : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (ha : 0 < a + c)
    (hscalar : ∀ t ∈ Icc a b, ∀ x,
      -(Module.finrank ℝ E : ℝ) / (2 * (t + c)) ≤ S.scalar t x)
    {A : Set M} (hA : MeasurableSet A) :
    (∫ t in a..b, normalizedScalarDefectIntegral (S.family.metric t) (t + c) A) ≤
      normalizedVolume (S.family.metric a) (a + c) -
        normalizedVolume (S.family.metric b) (b + c) := by
  rw [← S.intervalIntegral_normalizedScalarDefectIntegral hS hab hslab hreg ha]
  have hu (t : ℝ) (ht : t ∈ Icc a b) : 0 < t + c := ha.trans_le (add_le_add_left ht.1 c)
  have hint {B : Set M} (hB : MeasurableSet B) :
      IntervalIntegrable (fun t => normalizedScalarDefectIntegral (S.family.metric t) (t + c) B)
        volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact S.continuousOn_normalizedScalarDefectIntegral hS hslab hu hB
  apply intervalIntegral.integral_mono_on hab (hint hA) (hint MeasurableSet.univ)
  intro t ht
  let g := S.family.metric t
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  unfold normalizedScalarDefectIntegral
  rw [Measure.restrict_univ]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hu t ht).le _)
  apply setIntegral_le_integral
  · exact ((metricScalar_smooth g).continuous.add continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · filter_upwards with x
    have hb := hscalar t ht x
    change -(Module.finrank ℝ E : ℝ) / (2 * (t + c)) ≤ metricScalarAt g x at hb
    rw [neg_div] at hb
    change 0 ≤ metricScalarAt g x + _
    linarith only [hb]

end Compact

namespace Surgery.Topology

universe u

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (G : P.IncomingSlab a s) : SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

/-- A controlled surgery cannot increase the normalized volume past its value
at any earlier time in the incoming slab. The input comparison is between the
actual post-surgery volume and a compact part of the terminal regular metric.
The scalar lower barrier follows from its value at the initial time. -/
theorem MetricCutCapEvent.normalizedVolume_output_le
    (E : MetricCutCapEvent P Q a s) {c b : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hb : b ∈ Ico a s)
    (hinit : ∀ x, -3 / (2 * (a + c)) ≤ metricScalarAt (E.incoming.flow.base.metric a) x)
    {F : Set E.incoming.terminalRegularOpen} (hF : IsCompact F)
    (hcap : riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F) :
    normalizedVolume E.outputMetric (s + c) ≤
      normalizedVolume (E.incoming.flow.base.metric b) (b + c) := by
  let g := E.incoming.flow.base.metric
  let Wb := normalizedVolume (g b) (b + c)
  let w (t : ℝ) := (t + c) ^ (-3 / 2 : ℝ)
  have hws : 0 < w s := Real.rpow_pos_of_pos (by linarith [hb.1,hb.2]) _
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace E.outputMetric
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g b)
  have hWb : 0 ≤ Wb := mul_nonneg (Real.rpow_nonneg (by linarith [hb.1]) _) ENNReal.toReal_nonneg
  have hpre : ∀ᶠ t in 𝓝[<] s, riemannianVolumeMeasure ThreeModel P.Carrier (g t) univ ≤
      ENNReal.ofReal (Wb / w s) := by
    filter_upwards [Ioo_mem_nhdsLT hb.2] with t ht
    have hslab : Icc b t ⊆ (RealTimeInterval.closedOpen a s E.incoming.lt).carrier :=
      fun _ hy => ⟨hb.1.trans hy.1, hy.2.trans_lt ht.2⟩
    have hreg : Ioo b t ⊆ (RealTimeInterval.closedOpen a s E.incoming.lt).regular :=
      fun _ hy => ⟨hb.1.trans_lt hy.1, hy.2.trans ht.2⟩
    have hbar (v : ℝ) (hv : v ∈ Icc b t) (x : P.Carrier) :
        -(Module.finrank ℝ ThreeSpace : ℝ) / (2 * (v + c)) ≤ E.incoming.flow.scalar v x := by
      change -(Module.finrank ℝ ThreeSpace : ℝ) / (2 * (v + c)) ≤
        metricScalarAt (E.incoming.flow.base.metric v) x
      simpa only [ThreeSpace, finrank_euclideanSpace_fin, Nat.cast_ofNat] using
        incomingSlab_scalarLowerBarrier_le ha hc E.incoming hinit (hslab hv) x
    have h := E.incoming.flow.set_defectIntegral_le_normalizedVolume_drop
      E.incoming.equation ht.1.le hslab hreg (by linarith [hb.1]) hbar MeasurableSet.empty
    have hmono : normalizedVolume (g t) (t + c) ≤ Wb := by
      simpa only [normalizedScalarDefectIntegral, setIntegral_empty, mul_zero,
        intervalIntegral.integral_zero, sub_nonneg, g, Wb, SolutionOn.family_metric] using h
    have hwt : w s ≤ w t := Real.rpow_le_rpow_of_nonpos (by linarith [hb.1,ht.1])
      (by linarith [ht.2]) (by norm_num)
    let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hws).2
    calc
      _ = w s * (riemannianVolumeMeasure ThreeModel P.Carrier (g t) univ).toReal := mul_comm _ _
      _ ≤ w t * _ := mul_le_mul_of_nonneg_right hwt ENNReal.toReal_nonneg
      _ ≤ Wb := by simpa only [normalizedVolume, ThreeSpace, finrank_euclideanSpace_fin,
        Nat.cast_ofNat, w] using hmono
  have hend := hcap.trans (E.terminal.volume_compact_le_of_eventually_volume_le hF hpre)
  have hre := ENNReal.toReal_mono ENNReal.ofReal_ne_top hend
  rw [ENNReal.toReal_ofReal (div_nonneg hWb hws.le)] at hre
  have hfinal := (le_div_iff₀ hws).1 hre
  simpa only [normalizedVolume, ThreeSpace, finrank_euclideanSpace_fin, Nat.cast_ofNat,
    mul_comm _ (w s), w, Wb] using hfinal

private theorem integral_le_at_right_endpoint {f : ℝ → ℝ} {a s C : ℝ} (has : a < s)
    (hcont : ∀ b ∈ Ioo a s, ContinuousOn f (Icc a b))
    (hnn : ∀ t ∈ Ico a s, 0 ≤ f t)
    (hbound : ∀ b ∈ Ioo a s, (∫ t in a..b, f t) ≤ C) :
    IntervalIntegrable f volume a s ∧ (∫ t in a..s, f t) ≤ C := by
  obtain ⟨b, _, hb, hlim⟩ := exists_seq_strictMono_tendsto' has
  have hint : IntegrableOn f (Ioc a s) volume := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := C) (b := b) ?_ hlim ?_
    · intro i
      exact ((hcont (b i) (hb i)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    · apply Eventually.of_forall
      intro i
      rw [← intervalIntegral.integral_of_le (hb i).1.le]
      refine (le_of_eq (intervalIntegral.integral_congr ?_)).trans (hbound (b i) (hb i))
      intro t ht
      rw [uIcc_of_le (hb i).1.le] at ht
      exact Real.norm_of_nonneg (hnn t ⟨ht.1, ht.2.trans_lt (hb i).2⟩)
  have hi : IntervalIntegrable f volume a s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le has.le).2 hint
  have hwithin : Tendsto b atTop (𝓝[uIcc a s] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun i =>
      (uIcc_of_le has.le).symm ▸ ⟨(hb i).1.le, (hb i).2.le⟩⟩
  have hconv := ((intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc) s
    right_mem_uIcc).tendsto.comp hwithin
  exact ⟨hi, le_of_tendsto hconv (Eventually.of_forall fun i => hbound (b i) (hb i))⟩

/-- The space-time scalar defect of a fixed measurable part of the incoming
slice is integrable all the way to a surgery. Its integral is bounded by the
difference between the initial and post-surgery normalized volumes. -/
theorem MetricCutCapEvent.integrable_and_defectIntegral_le_normalizedVolume_drop
    (E : MetricCutCapEvent P Q a s) {c r : ℝ} (hr : r ∈ Ico a s) (ha : 0 ≤ a) (hc : 0 < c)
    (hinit : ∀ x, -3 / (2 * (a + c)) ≤ metricScalarAt (E.incoming.flow.base.metric a) x)
    {F : Set E.incoming.terminalRegularOpen} (hF : IsCompact F)
    (hcap : riemannianVolumeMeasure ThreeModel Q.Carrier E.outputMetric univ ≤
      riemannianVolumeMeasure ThreeModel E.incoming.terminalRegularOpen E.terminal.metric F)
    {A : Set P.Carrier} (hA : MeasurableSet A) :
    IntervalIntegrable (fun t => normalizedScalarDefectIntegral (E.incoming.flow.base.metric t)
      (t + c) A) volume r s ∧
    (∫ t in r..s, normalizedScalarDefectIntegral (E.incoming.flow.base.metric t) (t + c) A) ≤
      normalizedVolume (E.incoming.flow.base.metric r) (r + c) -
        normalizedVolume E.outputMetric (s + c) := by
  have hbar (t : ℝ) (ht : t ∈ Ico a s) (x : P.Carrier) :
      -(Module.finrank ℝ ThreeSpace : ℝ) / (2 * (t + c)) ≤
        metricScalarAt (E.incoming.flow.base.metric t) x := by
    simpa only [ThreeSpace, finrank_euclideanSpace_fin, Nat.cast_ofNat] using
      incomingSlab_scalarLowerBarrier_le ha hc E.incoming hinit ht x
  apply integral_le_at_right_endpoint hr.2
  · intro b hb
    apply E.incoming.flow.continuousOn_normalizedScalarDefectIntegral E.incoming.equation
      (fun _ ht => ⟨hr.1.trans ht.1, ht.2.trans_lt hb.2⟩) _ hA
    intro t ht
    linarith [ht.1, hr.1]
  · intro t ht
    apply mul_nonneg (Real.rpow_nonneg (by linarith [ht.1, hr.1]) _) (integral_nonneg _)
    intro x
    have hb := hbar t ⟨hr.1.trans ht.1, ht.2⟩ x
    rw [neg_div] at hb
    change 0 ≤ metricScalarAt (E.incoming.flow.base.metric t) x + _
    linarith only [hb]
  · intro b hb
    have hprefix := E.incoming.flow.set_defectIntegral_le_normalizedVolume_drop
      E.incoming.equation hb.1.le (fun _ ht => ⟨hr.1.trans ht.1, ht.2.trans_lt hb.2⟩)
      (fun _ ht => ⟨hr.1.trans_lt ht.1, ht.2.trans hb.2⟩)
      (add_pos_of_nonneg_of_pos (ha.trans hr.1) hc)
      (fun t ht x => hbar t ⟨hr.1.trans ht.1, ht.2.trans_lt hb.2⟩ x) hA
    exact hprefix.trans (sub_le_sub_left
      (E.normalizedVolume_output_le ha hc ⟨hr.1.trans hb.1.le, hb.2⟩ hinit hF hcap) _)

private theorem ObservedHistory.integrable_stages_and_sum_le
    (H : ObservedHistory.{u}) {c : ℝ} (hc : 0 < c) {params : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i params)
    (h0 : ∀ x, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧ riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier
        (H.event i).outputMetric univ ≤ riemannianVolumeMeasure ThreeModel
          (H.event i).incoming.terminalRegularOpen (H.event i).terminal.metric F)
    (r : Icc (0 : ℝ) H.horizon) (A : (j : Fin (H.eventCount + 1)) → Set (H.stage j).Carrier)
    (hA : ∀ j, MeasurableSet (A j)) :
    (∀ i : Fin H.eventCount, IntervalIntegrable (fun t => normalizedScalarDefectIntegral
      (H.stageMetric i.castSucc t) (t + c) (A i.castSucc)) volume
        (max r.1 (H.time i.castSucc)) (max r.1 (H.time i.succ))) ∧
    IntervalIntegrable (fun t => normalizedScalarDefectIntegral
      (H.stageMetric (Fin.last H.eventCount) t) (t + c) (A (Fin.last H.eventCount))) volume
        (max r.1 (H.time (Fin.last H.eventCount))) H.horizon ∧
    (∑ i : Fin H.eventCount, ∫ t in max r.1 (H.time i.castSucc)..max r.1 (H.time i.succ),
        normalizedScalarDefectIntegral (H.stageMetric i.castSucc t) (t + c) (A i.castSucc)) +
      (∫ t in max r.1 (H.time (Fin.last H.eventCount))..H.horizon,
        normalizedScalarDefectIntegral (H.stageMetric (Fin.last H.eventCount) t)
          (t + c) (A (Fin.last H.eventCount))) ≤
      normalizedVolume (H.stageMetric (H.activeStage r) r.1) (r.1 + c) -
        normalizedVolume (H.stageMetric (Fin.last H.eventCount) H.horizon) (H.horizon + c) := by
  let Wr := normalizedVolume (H.stageMetric (H.activeStage r) r.1) (r.1 + c)
  let z (j : Fin (H.eventCount + 1)) :=
    if H.time j ≤ r.1 then Wr else normalizedVolume (H.initialMetric j) (H.time j + c)
  have hstage := stageInitial_scalarLowerBound_of_history cutoff hc
    (by simpa [H.time_zero] using h0)
  have hstep (i : Fin H.eventCount) :
      IntervalIntegrable (fun t => normalizedScalarDefectIntegral
        (H.stageMetric i.castSucc t) (t + c) (A i.castSucc)) volume
          (max r.1 (H.time i.castSucc)) (max r.1 (H.time i.succ)) ∧
      (∫ t in max r.1 (H.time i.castSucc)..max r.1 (H.time i.succ),
        normalizedScalarDefectIntegral (H.stageMetric i.castSucc t) (t + c) (A i.castSucc)) ≤
        z i.castSucc - z i.succ := by
    by_cases hbefore : H.time i.succ ≤ r.1
    · have hstart := (H.time_strictMono.monotone (Fin.castSucc_lt_succ (i := i)).le).trans hbefore
      simp only [z, ite_eq_left hbefore, ite_eq_left hstart, max_eq_left hbefore,
        max_eq_left hstart, intervalIntegral.integral_same, sub_self, le_refl,
        IntervalIntegrable.refl, and_self]
    · have hevent := lt_of_not_ge hbefore
      have htimes := H.time_strictMono (Fin.castSucc_lt_succ (i := i))
      have hr : max r.1 (H.time i.castSucc) ∈ Ico (H.time i.castSucc) (H.time i.succ) :=
        ⟨le_max_right _ _, max_lt hevent htimes⟩
      have hz : normalizedVolume
          ((H.event i).incoming.flow.base.metric (max r.1 (H.time i.castSucc)))
          (max r.1 (H.time i.castSucc) + c) = z i.castSucc := by
        by_cases hstart : H.time i.castSucc ≤ r.1
        · have hi : H.activeStage r = i.castSucc := by
            apply H.activeStage_eq_of_maximal r _ hstart
            intro k hk
            by_contra h
            have hsk : i.succ ≤ k := by
              rw [Fin.le_iff_val_le_val] at h ⊢
              simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
              omega
            exact hbefore ((H.time_strictMono.monotone hsk).trans hk)
          simp only [z, ite_eq_left hstart, max_eq_left hstart, Wr]
          have h := congrArg (fun j : Fin (H.eventCount + 1) =>
            normalizedVolume (H.stageMetric j r.1) (r.1 + c)) hi.symm
          simpa only [stageMetric, Fin.lastCases_castSucc] using h
        · simp only [z, ite_eq_right hstart, max_eq_right (not_le.mp hstart).le, H.event_initial]
      obtain ⟨F, hF, hpost⟩ := hcap i
      have h := ((H.event i).integrable_and_defectIntegral_le_normalizedVolume_drop hr
        (H.time_nonneg i.castSucc) hc (by rw [H.event_initial]; exact hstage i.castSucc)
        hF hpost (hA i.castSucc))
      rw [hz, H.event_output] at h
      simpa only [stageMetric, Fin.lastCases_castSucc, max_eq_right hevent.le,
        z, ite_eq_right hbefore] using h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hstep i).2)
  have htel : (∑ i : Fin H.eventCount, (z i.castSucc - z i.succ)) =
      z 0 - z (Fin.last H.eventCount) := by
    have h1 := Fin.sum_univ_castSucc z
    have h2 := Fin.sum_univ_succ z
    rw [Finset.sum_sub_distrib]
    linarith only [h1, h2]
  rw [htel] at hsum
  let j := Fin.last H.eventCount
  let b := max r.1 (H.time j)
  have hb : b ∈ Icc (H.time j) H.horizon := ⟨le_max_right _ _, max_le r.2.2 H.time_le_horizon⟩
  have hz : normalizedVolume (H.stageMetric j b) (b + c) = z j := by
    by_cases ht : H.time j ≤ r.1
    · have hj : H.activeStage r = j := le_antisymm (Fin.le_last _) (H.le_activeStage r j ht)
      simp only [Wr, z, ite_eq_left ht, b, max_eq_left ht]
      have h := congrArg (fun i : Fin (H.eventCount + 1) =>
        normalizedVolume (H.stageMetric i r.1) (r.1 + c)) hj.symm
      exact h
    · simp only [z, ite_eq_right ht, b, max_eq_right (not_le.mp ht).le, H.stageMetric_initial]
  have hlast : IntervalIntegrable (fun t => normalizedScalarDefectIntegral
        (H.stageMetric j t) (t + c) (A j)) volume b H.horizon ∧
      (∫ t in b..H.horizon, normalizedScalarDefectIntegral
        (H.stageMetric j t) (t + c) (A j)) ≤
      z j - normalizedVolume (H.stageMetric j H.horizon) (H.horizon + c) := by
    rw [← hz]
    by_cases hfin : H.time j < H.horizon
    · let G := H.finalSlab hfin
      have hbar (t : ℝ) (ht : t ∈ Icc b H.horizon) (x : (H.stage j).Carrier) :
          -(Module.finrank ℝ ThreeSpace : ℝ) / (2 * (t + c)) ≤ G.flow.scalar t x := by
        change -(Module.finrank ℝ ThreeSpace : ℝ) / (2 * (t + c)) ≤ metricScalarAt _ x
        simpa only [ThreeSpace, finrank_euclideanSpace_fin, Nat.cast_ofNat] using
          closedSlab_scalarLowerBarrier_le hfin (H.time_nonneg j) hc G
            (by dsimp [G]; rw [H.final_initial]; exact hstage j) ⟨hb.1.trans ht.1, ht.2⟩ x
      have h := G.flow.set_defectIntegral_le_normalizedVolume_drop G.equation hb.2
        (fun _ ht => ⟨hb.1.trans ht.1, ht.2⟩) (fun _ ht => ⟨hb.1.trans_lt ht.1, ht.2⟩)
        (add_pos_of_nonneg_of_pos ((H.time_nonneg j).trans hb.1) hc) hbar (hA j)
      have hint : IntervalIntegrable (fun t => normalizedScalarDefectIntegral
          (G.flow.family.metric t) (t + c) (A j)) volume b H.horizon := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hb.2]
        exact G.flow.continuousOn_normalizedScalarDefectIntegral G.equation
          (fun _ ht => ⟨hb.1.trans ht.1, ht.2⟩)
          (fun _ ht => add_pos_of_nonneg_of_pos ((H.time_nonneg j).trans (hb.1.trans ht.1)) hc)
          (hA j)
      change H.time (Fin.last H.eventCount) < H.horizon at hfin
      simpa only [stageMetric, j, G, Fin.lastCases_last, dite_eq_left hfin,
        SolutionOn.family_metric] using And.intro hint h
    · have heq : b = H.horizon := le_antisymm hb.2 ((not_lt.mp hfin).trans hb.1)
      simp only [heq, intervalIntegral.integral_same, sub_self, le_refl, IntervalIntegrable.refl,
        and_self]
  have hz0 : z 0 = Wr := by simp only [z, H.time_zero, ite_eq_left r.2.1]
  rw [hz0] at hsum
  refine ⟨fun i => (hstep i).1, hlast.1, ?_⟩
  exact (add_le_add hsum hlast.2).trans_eq (by dsimp only [j, Wr]; ring)

/-- On a finite observed history the summed scalar defect of selected spatial
sets is bounded by the normalized volume drop from any starting time to the
observation horizon. A stage ending before the starting time contributes a
zero-length interval. Each event uses the compact-core volume comparison of
the controlled cap construction, and the initial scalar bound propagates
through its actual geometric cutoff records. -/
theorem ObservedHistory.sum_defectIntegral_le_normalizedVolume_drop
    (H : ObservedHistory.{u}) {c : ℝ} (hc : 0 < c) {params : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i params)
    (h0 : ∀ x, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧ riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier
        (H.event i).outputMetric univ ≤ riemannianVolumeMeasure ThreeModel
          (H.event i).incoming.terminalRegularOpen (H.event i).terminal.metric F)
    (r : Icc (0 : ℝ) H.horizon) (A : (j : Fin (H.eventCount + 1)) → Set (H.stage j).Carrier)
    (hA : ∀ j, MeasurableSet (A j)) :
    (∑ i : Fin H.eventCount, ∫ t in max r.1 (H.time i.castSucc)..max r.1 (H.time i.succ),
        normalizedScalarDefectIntegral (H.stageMetric i.castSucc t) (t + c) (A i.castSucc)) +
      (∫ t in max r.1 (H.time (Fin.last H.eventCount))..H.horizon,
        normalizedScalarDefectIntegral (H.stageMetric (Fin.last H.eventCount) t)
          (t + c) (A (Fin.last H.eventCount))) ≤
      normalizedVolume (H.stageMetric (H.activeStage r) r.1) (r.1 + c) -
        normalizedVolume (H.stageMetric (Fin.last H.eventCount) H.horizon) (H.horizon + c) := by
  exact (H.integrable_stages_and_sum_le hc cutoff h0 hcap r A hA).2.2

/-- Integrate a real-valued observation on a finite surgery history, starting at
any time. On the interior of each stage after the starting time, the observation
is the intrinsic scalar defect integral on a specified measurable spatial set.
Values at the finitely many surgery times and at either endpoint are arbitrary. -/
theorem ObservedHistory.integrable_and_integral_le_normalizedVolume_drop_of_stage_eq
    (H : ObservedHistory.{u}) {c : ℝ} (hc : 0 < c) {params : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i params)
    (h0 : ∀ x, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧ riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier
        (H.event i).outputMetric univ ≤ riemannianVolumeMeasure ThreeModel
          (H.event i).incoming.terminalRegularOpen (H.event i).terminal.metric F)
    (r : Icc (0 : ℝ) H.horizon) (A : (j : Fin (H.eventCount + 1)) → Set (H.stage j).Carrier)
    (hA : ∀ j, MeasurableSet (A j)) {d : ℝ → ℝ}
    (hd : ∀ j, ∀ t ∈ interior (H.stageDomain j), r.1 < t →
      d t = normalizedScalarDefectIntegral (H.stageMetric j t) (t + c) (A j)) :
    IntervalIntegrable d volume r.1 H.horizon ∧
    (∫ t in r.1..H.horizon, d t) ≤
      normalizedVolume (H.stageMetric (H.activeStage r) r.1) (r.1 + c) -
        normalizedVolume (H.stageMetric (Fin.last H.eventCount) H.horizon) (H.horizon + c) := by
  obtain ⟨hpre, hlast, hbound⟩ := H.integrable_stages_and_sum_le hc cutoff h0 hcap r A hA
  let cuts (j : Fin (H.eventCount + 1)) := max r.1 (H.time j)
  let K (j : Fin (H.eventCount + 1)) (t : ℝ) :=
    normalizedScalarDefectIntegral (H.stageMetric j t) (t + c) (A j)
  let j := Fin.last H.eventCount
  have hcuts : Monotone cuts := fun _ _ h => max_le_max_left _ (H.time_strictMono.monotone h)
  have heq (i : Fin H.eventCount) :
      EqOn d (K i.castSucc) (uIoo (cuts i.castSucc) (cuts i.succ)) := by
    rw [uIoo_of_le (hcuts (Fin.castSucc_lt_succ (i := i)).le)]
    intro t ht
    have hrt := (le_max_left _ _).trans_lt ht.1
    apply hd i.castSucc t _ hrt
    have hlo := (le_max_right _ _).trans_lt ht.1
    have hhi := (lt_max_iff.mp ht.2).resolve_left (not_lt.mpr hrt.le)
    simpa only [stageDomain, Fin.lastCases_castSucc, interior_Ico, mem_Ioo] using And.intro hlo hhi
  have hlast_eq : EqOn d (K j) (uIoo (cuts j) H.horizon) := by
    rw [uIoo_of_le (max_le r.2.2 H.time_le_horizon)]
    intro t ht
    apply hd j t _ ((le_max_left _ _).trans_lt ht.1)
    simpa only [j, stageDomain, Fin.lastCases_last, interior_Icc, mem_Ioo]
      using And.intro ((le_max_right _ _).trans_lt ht.1) ht.2
  have hi (i : Fin H.eventCount) : IntervalIntegrable d volume (cuts i.castSucc) (cuts i.succ) :=
    (hpre i).congr_uIoo (heq i).symm
  have hend : IntervalIntegrable d volume (cuts j) H.horizon := hlast.congr_uIoo hlast_eq.symm
  have hp (k : Fin (H.eventCount + 1)) : IntervalIntegrable d volume (cuts 0) (cuts k) :=
    Fin.induction (IntervalIntegrable.refl) (fun i ih => ih.trans (hi i)) k
  have hzero : cuts 0 = r.1 := by simp only [cuts, H.time_zero, max_eq_left r.2.1]
  refine ⟨hzero ▸ (hp j).trans hend, ?_⟩
  let P (k : Fin (H.eventCount + 1)) := ∫ t in cuts 0..cuts k, d t
  have hpart (i : Fin H.eventCount) :
      (∫ t in cuts i.castSucc..cuts i.succ, K i.castSucc t) = P i.succ - P i.castSucc := by
    rw [← intervalIntegral.integral_congr_uIoo (heq i)]
    have h := intervalIntegral.integral_add_adjacent_intervals (hp i.castSucc) (hi i)
    dsimp only [P]
    linarith only [h]
  have htel : (∑ i : Fin H.eventCount, (P i.succ - P i.castSucc)) = P j := by
    have h1 := Fin.sum_univ_castSucc P
    have h2 := Fin.sum_univ_succ P
    have hP : P 0 = 0 := intervalIntegral.integral_same
    rw [Finset.sum_sub_distrib]
    dsimp only [j]
    linarith only [h1, h2, hP]
  change (∑ i : Fin H.eventCount, ∫ t in cuts i.castSucc..cuts i.succ, K i.castSucc t) +
    (∫ t in cuts j..H.horizon, K j t) ≤ _ at hbound
  simp_rw [hpart] at hbound
  rw [htel, ← intervalIntegral.integral_congr_uIoo hlast_eq] at hbound
  dsimp only [P] at hbound
  rwa [intervalIntegral.integral_add_adjacent_intervals (hp j) hend, hzero] at hbound

end Surgery.Topology

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Transport of the normalized scalar defect into a fixed comparison chart -/

noncomputable section
open Set MeasureTheory Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

open Geometry.Curvature Geometry.Metric Integral.Measure DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The Riemannian measure of a pulled-back metric pushes forward to the
Riemannian measure on the open image of the comparison map. -/
theorem measurePreserving_pullbackMetric_onto_open_image
    (g : SmoothRiemannianMetric I N) (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f)
    (hinj : Injective f) :
    MeasurePreserving f
      (riemannianVolumeMeasure I M (pullbackMetricOfInjectiveLocalDiffeomorph g f hf hinj))
      ((riemannianVolumeMeasure I N g).restrict (range f)) := by
  let e := diffeomorphOntoImage f hf hinj
  let : MeasurableSpace hf.image := borel hf.image
  let : BorelSpace hf.image := ⟨rfl⟩
  let := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I hf.image.isOpen)
  have hd : MeasurePreserving e
      (riemannianVolumeMeasure I M (pullbackMetricOfInjectiveLocalDiffeomorph g f hf hinj))
      (riemannianVolumeMeasure I hf.image (g.restrictOpen hf.image)) := by
    refine ⟨e.continuous.measurable, ?_⟩
    change Measure.map e (riemannianVolumeMeasure I M (Diffeomorph.pullbackMetricCross _ e)) = _
    rw [riemannianVolumeMeasure_pullback_cross,
      Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    have hid : (e : M → hf.image) ∘ e.symm = id := funext e.apply_symm_apply
    rw [hid, Measure.map_id]
  have hval : MeasurePreserving (Subtype.val : hf.image → N)
      (riemannianVolumeMeasure I hf.image (g.restrictOpen hf.image))
      ((riemannianVolumeMeasure I N g).restrict (range f)) :=
    ⟨continuous_subtype_val.measurable, map_riemannianVolumeMeasure_restrictOpen g hf.image⟩
  exact hval.comp hd

variable [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [BoundarylessManifold I N]

/-- The integrated scalar defect in a comparison chart is exactly the
integrated scalar defect of its image, computed in the ambient metric. -/
theorem normalizedScalarDefectIntegral_pullback (g : SmoothRiemannianMetric I N)
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f) (hinj : Injective f) (age : ℝ) (U : Set M) :
    normalizedScalarDefectIntegral (pullbackMetricOfInjectiveLocalDiffeomorph g f hf hinj) age U =
      normalizedScalarDefectIntegral g age (f '' U) := by
  have he : _root_.Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap
  have hm := measurePreserving_pullbackMetric_onto_open_image g f hf hinj
  have heq := hm.setIntegral_image_emb he.measurableEmbedding
    (fun y => metricScalarAt g y + (Module.finrank ℝ E : ℝ) / (2 * age)) U
  rw [Measure.restrict_restrict_of_subset (image_subset_range f U)] at heq
  unfold normalizedScalarDefectIntegral
  rw [heq]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  apply congrArg (fun r : ℝ => r + (Module.finrank ℝ E : ℝ) / (2 * age))
  have h := metricScalarAt_pullbackMetricOfInjectiveLocalDiffeomorph_scale
    g f hf hinj 1 zero_lt_one x
  have hone : scaleMetric 1 zero_lt_one g = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [scaleMetric_inner, one_mul]
  simpa only [hone, div_one] using h

/-- The integral of the defect on a regular comparison cylinder is bounded
by the actual normalized volume loss of its closed ambient flow. -/
theorem SolutionOn.comparison_defectIntegral_le_normalizedVolume_drop [CompactSpace N]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := N) D) (hS : IsSolutionOn S)
    (f : M → N) (hf : IsLocalDiffeomorph I I ∞ f) (hinj : Injective f)
    {U : Set M} (hU : MeasurableSet U) {Q a b c : ℝ} (hQ : 0 < Q) (hab : a ≤ b)
    (hu : 0 < Q * a + c) (hslab : Icc (Q * a) (Q * b) ⊆ D.carrier)
    (hreg : Ioo (Q * a) (Q * b) ⊆ D.regular)
    (hbar : ∀ t ∈ Icc (Q * a) (Q * b), ∀ y,
      -(Module.finrank ℝ E : ℝ) / (2 * (t + c)) ≤ S.scalar t y) :
    (∫ s in a..b, normalizedScalarDefectIntegral
      (pullbackMetricOfInjectiveLocalDiffeomorph
        (scaleMetric Q⁻¹ (inv_pos.mpr hQ) (S.family.metric (Q * s))) f hf hinj)
      (s + c / Q) U) ≤
        normalizedVolume (S.family.metric (Q * a)) (Q * a + c) -
          normalizedVolume (S.family.metric (Q * b)) (Q * b + c) := by
  have he : _root_.Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap
  have hage (s : ℝ) (hs : s ∈ uIcc a b) : 0 < Q * s + c := by
    rw [uIcc_of_le hab] at hs
    exact hu.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left hs.1 hQ.le) _)
  simp_rw [normalizedScalarDefectIntegral_pullback]
  rw [intervalIntegral_normalizedScalarDefectIntegral_rescale S.family.metric
    (fun _ => f '' U) hQ hage]
  exact S.set_defectIntegral_le_normalizedVolume_drop hS
    (mul_le_mul_of_nonneg_left hab hQ.le) hslab hreg hu hbar
    (he.measurableEmbedding.measurableSet_image.mpr hU)

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Normalized volume loss in a comparison chart through an observed history -/

noncomputable section
open Set Filter Function MeasureTheory
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open Geometry.Curvature Geometry.Metric Integral.Measure
universe u

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (P : OrientedThreeStage.{u}) {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen ThreeModel
    G.terminalRegularOpen.isOpen)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A single smooth patch that persists across the regular time intervals in a
finite surgery observation. Its embedding can change when the global stage
changes. Only the intervals after the left end of the comparison are used. -/
structure ObservedHistory.RescaledComparisonChart (H : ObservedHistory.{u})
    (r : Icc (0 : ℝ) H.horizon) {Q : ℝ} (hQ : 0 < Q)
    (g : ℝ → SmoothRiemannianMetric ThreeModel M) where
  map : (j : Fin (H.eventCount + 1)) → (∃ t ∈ interior (H.stageDomain j), r.1 < t) →
    M → (H.stage j).Carrier
  isLocalDiffeomorph : ∀ j hj, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (map j hj)
  injective : ∀ j hj, Injective (map j hj)
  pullback : ∀ j hj, ∀ t ∈ interior (H.stageDomain j), r.1 < t → g (t / Q) =
    pullbackMetricOfInjectiveLocalDiffeomorph
      (scaleMetric Q⁻¹ (inv_pos.mpr hQ) (H.stageMetric j t)) (map j hj)
      (isLocalDiffeomorph j hj) (injective j hj)

/-- The volume charge of a rescaled comparison box is bounded by the global
volume drop even when other regions undergo surgery. On each active open time
interval the chart map is fixed, and no comparison map at a singular time is
required. -/
theorem ObservedHistory.comparison_defectIntegral_le_normalizedVolume_drop
    (H : ObservedHistory.{u}) {c Q : ℝ} (hc : 0 < c) (hQ : 0 < Q)
    {params : CutoffParameters} (cutoff : ∀ i, GeometricCutoffRecord H i params)
    (h0 : ∀ x, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) x)
    (hcap : ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
      IsCompact F ∧ riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier
        (H.event i).outputMetric univ ≤ riemannianVolumeMeasure ThreeModel
          (H.event i).incoming.terminalRegularOpen (H.event i).terminal.metric F)
    (r : Icc (0 : ℝ) H.horizon) (g : ℝ → SmoothRiemannianMetric ThreeModel M)
    {U : Set M} (hU : MeasurableSet U)
    (C : H.RescaledComparisonChart r hQ g) :
    (∫ s in (r.1 / Q)..(H.horizon / Q), normalizedScalarDefectIntegral (g s) (s + c / Q) U) ≤
      normalizedVolume (H.stageMetric (H.activeStage r) r.1) (r.1 + c) -
        normalizedVolume (H.stageMetric (Fin.last H.eventCount) H.horizon) (H.horizon + c) := by
  classical
  let A := fun j : Fin (H.eventCount+1) =>
    if hj : ∃ t ∈ interior (H.stageDomain j), r.1 < t then C.map j hj '' U else ∅
  have hA (j : Fin (H.eventCount+1)) : MeasurableSet (A j) := by
    dsimp only [A]
    split_ifs with hj
    · have he : _root_.Topology.IsOpenEmbedding (C.map j hj) :=
        .of_continuous_injective_isOpenMap (C.isLocalDiffeomorph j hj).contMDiff.continuous
          (C.injective j hj)
          (C.isLocalDiffeomorph j hj).isOpenMap
      exact he.measurableEmbedding.measurableSet_image.mpr hU
    · exact MeasurableSet.empty
  let d := fun t => Q⁻¹ * normalizedScalarDefectIntegral (g (t / Q)) ((t + c) / Q) U
  have hd (j : Fin (H.eventCount+1)) (t : ℝ) (ht : t ∈ interior (H.stageDomain j))
      (hr : r.1 < t) : d t = normalizedScalarDefectIntegral (H.stageMetric j t) (t + c) (A j) := by
    have hj : ∃ z ∈ interior (H.stageDomain j), r.1 < z := ⟨t, ht, hr⟩
    have htpos : 0 < t + c := add_pos (r.2.1.trans_lt hr) hc
    dsimp only [d, A]
    rw [dite_eq_left hj, C.pullback j hj t ht hr, normalizedScalarDefectIntegral_pullback,
      normalizedScalarDefectIntegral_rescale _ _ hQ htpos, inv_mul_cancel_left₀ hQ.ne']
  have h := H.integrable_and_integral_le_normalizedVolume_drop_of_stage_eq
    hc cutoff h0 hcap r A hA hd
  refine le_trans (le_of_eq ?_) h.2
  calc
    _ = ∫ s in (r.1 / Q)..(H.horizon / Q), Q * d (Q * s) := by
      apply intervalIntegral.integral_congr
      intro s _
      change normalizedScalarDefectIntegral (g s) (s + c / Q) U =
        Q * (Q⁻¹ * normalizedScalarDefectIntegral (g (Q * s / Q)) ((Q * s + c) / Q) U)
      have hs : (Q * s + c) / Q = s + c / Q := by field_simp
      rw [mul_inv_cancel_left₀ hQ.ne', mul_div_cancel_left₀ _ hQ.ne', hs]
    _ = ∫ t in r.1..H.horizon, d t := by
      rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_left]
      congr 1 <;> field_simp

/-- Pulling the propagated scalar barrier to the persistent patch only loses
the finitely many stage endpoints. Their rescaled times have measure zero. -/
theorem ObservedHistory.RescaledComparisonChart.ae_scalar_lower_bound
    {H : ObservedHistory.{u}} {c Q : ℝ} (hc : 0 < c) (hQ : 0 < Q)
    {params : CutoffParameters} (cutoff : ∀ i, GeometricCutoffRecord H i params)
    (h0 : ∀ x, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) x)
    {r : Icc (0 : ℝ) H.horizon} {g : ℝ → SmoothRiemannianMetric ThreeModel M}
    (C : H.RescaledComparisonChart r hQ g) :
    ∀ᵐ s ∂volume.restrict (Ioo (r.1/Q) (H.horizon/Q)), ∀ x,
      -3 / (2 * (s + c/Q)) ≤ metricScalarAt (g s) x := by
  let A := range (fun j : Fin (H.eventCount + 1) => H.time j / Q)
  have hz : ∀ᵐ s ∂(volume : MeasureTheory.Measure ℝ), s ∉ A :=
    measure_eq_zero_iff_ae_notMem.mp ((finite_range _).measure_zero _)
  have hb := (historyScalarLowerBound_of_history cutoff hc
    (by simpa only [H.time_zero, zero_add] using h0)).1
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet, ae_restrict_of_ae hz] with s hs hex
  have hrt : r.1 < Q * s := by simpa only [mul_comm s Q] using (div_lt_iff₀ hQ).mp hs.1
  have hth : Q * s < H.horizon := by simpa only [mul_comm s Q] using (lt_div_iff₀ hQ).mp hs.2
  let t : Icc (0 : ℝ) H.horizon := ⟨Q*s, (r.2.1.trans hrt.le), hth.le⟩
  have hne (j : Fin (H.eventCount + 1)) : H.time j ≠ t.1 := by
    intro heq
    exact hex ⟨j, (div_eq_iff hQ.ne').mpr (heq.trans (mul_comm Q s))⟩
  have hdom : t.1 ∈ interior (H.stageDomain (H.activeStage t)) := by
    have mem := H.activeStage_mem t
    generalize H.activeStage t = j at mem ⊢
    cases j using Fin.lastCases with
    | last =>
      simp only [ObservedHistory.stageDomain, Fin.lastCases_last, interior_Icc, mem_Ioo, mem_Icc]
        at mem ⊢
      exact ⟨lt_of_le_of_ne mem.1 (hne _), hth⟩
    | cast i =>
      simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc, interior_Ico, mem_Ico,
        mem_Ioo] at mem ⊢
      exact ⟨lt_of_le_of_ne mem.1 (hne _), mem.2⟩
  let j := H.activeStage t
  have hj : ∃ z ∈ interior (H.stageDomain j), r.1 < z := ⟨t.1, hdom, hrt⟩
  have hreg : t.1 ∉ H.eventTimes := fun ⟨i, hi⟩ => hne i.succ hi
  intro x
  have hsource : -3 / (2 * (t.1+c)) ≤ metricScalarAt (H.stageMetric j t.1) (C.map j hj x) :=
    hb t hreg (C.map j hj x)
  have hp := C.pullback j hj t.1 hdom hrt
  change g (Q * s / Q) = _ at hp
  rw [mul_div_cancel_left₀ _ hQ.ne'] at hp
  rw [hp, metricScalarAt_pullbackMetricOfInjectiveLocalDiffeomorph_scale]
  have hage : 0 < t.1 + c := add_pos_of_nonneg_of_pos t.2.1 hc
  have hratio : -3 / (2 * (s + c / Q)) = (-3 / (2 * (t.1 + c))) / Q⁻¹ := by
    have hshift : s + c/Q = (t.1+c)/Q := by dsimp only [t]; field_simp
    rw [hshift]
    field_simp [hQ.ne', hage.ne']
  rw [hratio]
  exact div_le_div_of_nonneg_right hsource (inv_nonneg.mpr hQ.le)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end

section

/-! # The normalized volume at infinity on a surgery flow

The finite histories in an observation tower give the same Riemannian metric
at a common time. Their normalized volumes therefore define one function. Its
monotonicity follows from the finite-history volume estimate; in particular,
its drop across any two positive multiples of times tending to infinity vanishes.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open Geometry.Curvature Integral.Measure

universe u

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel G.terminalRegularOpen.isOpen)

/-- Each controlled surgery compares its output volume with the volume of a
compact subset of its terminal regular metric. The prepared-cap volume debit
implies this inequality on dropping its nonnegative debit term. -/
def ObservedHistory.HasCompactCapVolumeBound (H : ObservedHistory.{u}) : Prop :=
  ∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
    IsCompact F ∧ riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier
      (H.event i).outputMetric univ ≤ riemannianVolumeMeasure ThreeModel
        (H.event i).incoming.terminalRegularOpen (H.event i).terminal.metric F

private theorem same_stage_normalizedVolume
    {P Q : OrientedThreeStage.{u}} {g : P.Metric} {h : Q.Metric}
    (hs : P = Q) (hg : HEq g h) (age : ℝ) :
    normalizedVolume g age = normalizedVolume h age := by
  subst Q
  rw [eq_of_heq hg]

namespace ObservationTower

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)

/-- The age-normalized volume of the actual slice observed at time `t`. At a
surgery instant the observed slice has the output metric. -/
def normalizedVolumeAt (c t : ℝ) (ht : 0 ≤ t) : ℝ :=
  let H := T.observe t ht
  normalizedVolume (H.stageMetric (Fin.last H.eventCount) t) (t + c)

/-- Taking a later observation gives the same normalized volume at an earlier
time, including a post-surgery slice at that time. -/
theorem normalizedVolumeAt_eq_slice (c : ℝ) {t b : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) :
    let H := T.observe b (ht.trans htb)
    T.normalizedVolumeAt c t ht =
      normalizedVolume (H.stageMetric (H.activeStage ⟨t, ht, htb⟩) t) (t + c) := by
  let x : Icc (0 : ℝ) t := ⟨t, ht, le_rfl⟩
  have hs := T.observe_slice_stage t b ht (ht.trans htb) htb x
  have hm := T.observe_slice_metric t b ht (ht.trans htb) htb x
  have hlast : (T.observe t ht).activeStage x = Fin.last (T.observe t ht).eventCount :=
    (T.observe t ht).activeStage_at_horizon
  change (T.observe t ht).stage ((T.observe t ht).activeStage x) = _ at hs
  rw [hlast] at hs hm
  exact same_stage_normalizedVolume hs hm _

/-- A single initial scalar bound and the controlled events through the later
time suffice to compare the two normalized volumes. -/
theorem normalizedVolumeAt_le {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (h0 : InitialScalarBarrier g c) {params : CutoffParameters}
    (cutoff : ∀ i, GeometricCutoffRecord (T.observe b (ha.trans hab)) i params)
    (hcap : (T.observe b (ha.trans hab)).HasCompactCapVolumeBound) :
    T.normalizedVolumeAt c b (ha.trans hab) ≤ T.normalizedVolumeAt c a ha := by
  let H := T.observe b (ha.trans hab)
  let r : Icc (0 : ℝ) H.horizon := ⟨a, ha, hab⟩
  have hinit := (T.observeInitial b (ha.trans hab)).stageZero_scalarLowerBound h0
  have hinit' : ∀ y, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) y := by
    simpa only [ObservedHistory.time_zero, zero_add, H] using hinit
  have h := H.integrable_and_integral_le_normalizedVolume_drop_of_stage_eq hc cutoff hinit' hcap r
    (fun _ => ∅) (fun _ => MeasurableSet.empty) (d := fun _ => 0)
    (fun _ _ _ _ => by simp only [normalizedScalarDefectIntegral, setIntegral_empty, mul_zero])
  rw [T.normalizedVolumeAt_eq_slice c ha hab]
  simpa only [intervalIntegral.integral_zero, sub_nonneg, H, r, normalizedVolumeAt,
    observe_horizon] using h.2

/-- The same volume function on a real time argument. For negative arguments
it takes its value at time zero. -/
def normalizedVolumeCurve (c t : ℝ) : ℝ :=
  T.normalizedVolumeAt c (max t 0) (le_max_right _ _)

@[simp] theorem normalizedVolumeCurve_of_nonneg (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    T.normalizedVolumeCurve c t = T.normalizedVolumeAt c t ht := by
  unfold normalizedVolumeCurve
  simp only [max_eq_left ht]

theorem normalizedVolumeCurve_nonneg {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ T.normalizedVolumeCurve c t :=
  mul_nonneg (Real.rpow_nonneg ((le_max_right t 0).trans (le_add_of_nonneg_right hc)) _)
    ENNReal.toReal_nonneg

variable {c : ℝ} (hc : 0 < c) (h0 : InitialScalarBarrier g c)
  {params : ℝ → CutoffParameters}
  (cutoff : ∀ b (hb : 0 < b), ∀ i, GeometricCutoffRecord (T.observe b hb.le) i (params b))
  (hcap : ∀ b (hb : 0 < b), (T.observe b hb.le).HasCompactCapVolumeBound)

include hc h0 cutoff hcap

/-- The normalized volumes decrease through every smooth slab and surgery. -/
theorem normalizedVolumeCurve_antitone : Antitone (T.normalizedVolumeCurve c) := by
  intro a b hab
  by_cases hb : 0 < b
  · have hle : max a 0 ≤ b := max_le hab hb.le
    rw [T.normalizedVolumeCurve_of_nonneg c hb.le]
    exact T.normalizedVolumeAt_le (le_max_right a 0) hle hc h0 (cutoff b hb) (hcap b hb)
  · have hb' : b ≤ 0 := le_of_not_gt hb
    simp only [normalizedVolumeCurve, max_eq_right hb', max_eq_right (hab.trans hb'), le_refl]

/-- The normalized volume converges to its nonnegative infimum at infinite
time. This identifies one limit for every sequence of physical times. -/
theorem tendsto_normalizedVolumeCurve :
    Tendsto (T.normalizedVolumeCurve c) atTop (𝓝 (⨅ t : ℝ, T.normalizedVolumeCurve c t)) :=
  tendsto_atTop_ciInf (T.normalizedVolumeCurve_antitone hc h0 cutoff hcap)
    ⟨0, fun _ ⟨t, ht⟩ => ht ▸ T.normalizedVolumeCurve_nonneg hc.le t⟩

/-- On time intervals whose endpoints both escape to infinity, the difference
of the two normalized volumes tends to zero. -/
theorem tendsto_normalizedVolumeCurve_sub {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (ha : Tendsto a l atTop) (hb : Tendsto b l atTop) :
    Tendsto (fun i => T.normalizedVolumeCurve c (a i) - T.normalizedVolumeCurve c (b i))
      l (𝓝 0) := by
  have h := T.tendsto_normalizedVolumeCurve hc h0 cutoff hcap
  simpa only [Function.comp_apply, sub_self] using (h.comp ha).sub (h.comp hb)

/-- Replacing the age `t + c` by `t + d` preserves the asymptotic volume.
Setting `d = 0` gives the limit of the unshifted parabolic normalization
`t ^ (-3 / 2) * Vol(t)` used on the rescaled slices. -/
theorem tendsto_normalizedVolumeCurve_change_shift (d : ℝ) :
    Tendsto (T.normalizedVolumeCurve d) atTop (𝓝 (⨅ t : ℝ, T.normalizedVolumeCurve c t)) := by
  let p : ℝ := -3 / 2
  have hdiv : Tendsto (fun t : ℝ => (d - c) / (t + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ c tendsto_id)
  have hratio : Tendsto (fun t : ℝ => (t + d) / (t + c)) atTop (𝓝 1) := by
    apply (show Tendsto (fun t : ℝ => 1 + (d - c) / (t + c)) atTop (𝓝 1) by
      simpa only [add_zero] using hdiv.const_add 1).congr'
    filter_upwards [eventually_gt_atTop (-c)] with t ht
    field_simp [(by linarith : t + c ≠ 0)]
    ring
  have hp : Tendsto (fun t : ℝ => ((t + d) / (t + c)) ^ p) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hratio.rpow_const (p := p) (Or.inl one_ne_zero)
  apply (show Tendsto (fun t : ℝ => ((t + d) / (t + c)) ^ p * T.normalizedVolumeCurve c t)
      atTop (𝓝 (⨅ t : ℝ, T.normalizedVolumeCurve c t)) by
    simpa only [one_mul] using hp.mul (T.tendsto_normalizedVolumeCurve hc h0 cutoff hcap)).congr'
  filter_upwards [eventually_gt_atTop (max 0 (-d))] with t ht
  have ht0 := (le_max_left 0 (-d)).trans_lt ht
  have htd : 0 < t + d := by linarith [(le_max_right 0 (-d)).trans_lt ht]
  have htc := add_pos ht0 hc
  rw [T.normalizedVolumeCurve_of_nonneg c ht0.le, T.normalizedVolumeCurve_of_nonneg d ht0.le,
    Real.div_rpow htd.le htc.le]
  simp only [normalizedVolumeAt, normalizedVolume, ThreeSpace, finrank_euclideanSpace_fin,
    Nat.cast_ofNat]
  change (t + d) ^ p / (t + c) ^ p * ((t + c) ^ p * _) = (t + d) ^ p * _
  rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos htc p).ne']

end ObservationTower

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end

section

/-! # The squared norm of trace-free Ricci in dimension three

Subtracting one third of the scalar curvature times the metric removes the trace.
The squared norm of the resulting covariant tensor is the scalar quantity controlled
by Hamilton's pinching estimate.
-/

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The orthogonal trace decomposition for the Ricci tensor of a three-dimensional metric. -/
theorem normSq_traceFreeRicci_three (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x 2 (metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x) =
      normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 := by
  rw [normSq0S_sub_smul_metricTensor0S, hdim]
  change _ - 2 * (_ / 3) * metricScalarAt g x + _ = _
  push_cast
  ring

/-- Zero scalar defect forces the trace-free Ricci tensor itself to vanish at the point. -/
theorem traceFreeRicci_eq_zero_of_defect_eq_zero (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (x : M)
    (h : normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 = 0) :
    metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x = 0 :=
  (normSq0S_eq_zero_iff g x 2 _).mp ((normSq_traceFreeRicci_three hdim g x).trans h)

end DifferentialGeometry.Geometry.Curvature

end

section

/-! # Sectional curvature of a three-dimensional Einstein metric

When the trace-free Ricci tensor vanishes at a point, the three-dimensional
curvature identity gives the numerator of sectional curvature as the scalar
curvature divided by six times the Gram determinant of the spanning pair.
Linear independence makes this determinant positive, so it can be canceled.
-/

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In dimension three, a point with zero trace-free Ricci tensor has sectional
curvature `R/6` on every two-plane through it. -/
theorem sectionalCurvature_eq_scalar_div_six_of_traceFreeRicci_zero
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) (x : M)
    (hRic : metricRicci g x - (metricScalarAt g x / 3) • metricTensor0S g x = 0)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvature g x v w = metricScalarAt g x / 6 := by
  have hEin (u z : TangentSpace I x) :
      metricRicciAt g x (vec2 (I := I) u z) = (metricScalarAt g x / 3) * g.inner x u z := by
    have h := congrArg (fun S : Tensor02At (I := I) (M := M) x => S (vec2 (I := I) u z))
      (sub_eq_zero.mp hRic)
    simpa [Tensor0SSpace.smul_apply, metricTensor0S_apply, vec2, smul_eq_mul] using h
  have hden := Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hvw
  rw [Riemannian.sectionalCurvatureDenominator_def] at hden
  rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div]
  apply (div_eq_iff hden.ne').mpr
  rw [pow_two]
  exact metricRm04StdAt_eq_scalar_div_six_of_finrank_eq_three_of_einstein g x hdim hEin v w

end DifferentialGeometry.Geometry.Curvature

end

section

/-! # Equality in the expanding scalar-curvature bound

On a smooth Ricci flow, a scalar profile depending only on time near a point
has time derivative twice the squared norm of Ricci there. In dimension three
the profile `-3 / (2 * t)` realizes equality in the trace inequality. The metric
then has sectional curvature `-1 / (4 * t)` at every two-plane at the point.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

/-- If the scalar curvature agrees near a spacetime point with a differentiable
time profile, its derivative there is twice the squared norm of Ricci. -/
theorem two_mul_ricciNormSq_eq_of_scalar_profile
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (x : M) {f : ℝ → ℝ} {a : ℝ}
    (hR : (fun p : ℝ × M => S.scalar p.1 p.2) =ᶠ[𝓝 (t, x)] fun p => f p.1)
    (hf : HasDerivAt f a t) :
    2 * normSq0S (S.family.metric t) x 2 (S.ricci t x) = a := by
  have hspace := hR.comp_tendsto
    (show Filter.Tendsto (fun y : M => (t, y)) (𝓝 x) (𝓝 (t, x)) from
      (continuousAt_const.prodMk continuousAt_id).tendsto)
  change S.scalar t =ᶠ[𝓝 x] fun _ => f t at hspace
  have htime := hR.comp_tendsto
    (show Filter.Tendsto (fun u : ℝ => (u, x)) (𝓝 t) (𝓝 (t, x)) from
      (continuousAt_id.prodMk continuousAt_const).tendsto)
  change (fun u => S.scalar u x) =ᶠ[𝓝 t] f at htime
  have hlap : laplacianAt (flowG S) t (S.scalar t) x = 0 :=
    (laplacian_gradient_eq_zero_of_eventuallyEq_const _ _ hspace).1
  have hevol := (scalar_curvature_evolution S hS ⟨t, ht⟩ x).hasDerivAt
    (D.regular_mem_nhds ht)
  simpa only [hlap, zero_add] using hevol.unique (hf.congr_of_eventuallyEq htime)

private theorem expanding_scalar_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => -3 / (2 * u)) (3 / (2 * t ^ 2)) t := by
  apply ((hasDerivAt_const t (-3 : ℝ)).fun_div ((hasDerivAt_id t).const_mul 2)
    (mul_ne_zero (by norm_num) ht.ne')).congr_deriv
  simp
  ring

private theorem curvature_of_expanding_values
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) (x : M) {t : ℝ}
    (hscalar : metricScalarAt g x = -3 / (2 * t))
    (hnorm : 2 * normSq0S g x 2 (metricRicci g x) = 3 / (2 * t ^ 2)) :
    metricRicci g x = (-1 / (2 * t)) • metricTensor0S g x ∧
      ∀ (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        Riemannian.sectionalCurvature g x v w = -1 / (4 * t) := by
  have hdefect : normSq0S g x 2 (metricRicci g x) - (metricScalarAt g x) ^ 2 / 3 = 0 := by
    rw [hscalar]
    linear_combination (norm := ring_nf) hnorm / 2
  have htf := traceFreeRicci_eq_zero_of_defect_eq_zero hdim g x hdefect
  constructor
  · rw [sub_eq_zero.mp htf, hscalar]
    congr 1
    ring
  · intro v w hvw
    rw [sectionalCurvature_eq_scalar_div_six_of_traceFreeRicci_zero hdim _ x htf v w hvw,
      hscalar]
    ring

/-- On a three-dimensional Ricci flow, the expanding scalar profile on a
spacetime neighborhood forces the Einstein equality and determines sectional
curvature on every tangent two-plane at its center. -/
theorem ricci_and_sectional_of_expanding_scalar
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {t : ℝ} (ht : t ∈ D.regular)
    (htpos : 0 < t) (x : M)
    (hR : (fun p : ℝ × M => S.scalar p.1 p.2) =ᶠ[𝓝 (t, x)] fun p => -3 / (2 * p.1)) :
    S.ricci t x = (-1 / (2 * t)) • metricTensor0S (S.family.metric t) x ∧
      ∀ (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        Riemannian.sectionalCurvature (S.family.metric t) x v w = -1 / (4 * t) := by
  apply curvature_of_expanding_values hdim (S.family.metric t) x hR.eq_of_nhds
  exact two_mul_ricciNormSq_eq_of_scalar_profile S hS ht x hR (expanding_scalar_hasDerivAt htpos)

/-- A backward open cylinder of equality gives the same curvature at its last
slice. The last time need only belong to the flow domain. The Ricci-flow
equation is used strictly before that time. -/
theorem ricci_and_sectional_at_endpoint_of_expanding_scalar
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t)
    (hregular : Set.Ioo a t ⊆ D.regular) (ht : t ∈ D.carrier)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hR : ∀ s ∈ Set.Ioo a t, ∀ y ∈ U, S.scalar s y = -3 / (2 * s)) :
    S.ricci t x = (-1 / (2 * t)) • metricTensor0S (S.family.metric t) x ∧
      ∀ (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        Riemannian.sectionalCurvature (S.family.metric t) x v w = -1 / (4 * t) := by
  have hpos := ha.trans_lt hat
  have hmem : D.carrier ∈ 𝓝[<] t :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hat) (hregular.trans D.regular_subset)
  have hleft : 𝓝[<] t ≤ 𝓝[D.carrier] t :=
    le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hmem)
  have hscalar : ContinuousOn (fun s => S.scalar s x) D.carrier :=
    hS.scalarCont.comp (f := fun s : ℝ => (s, x))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, Set.mem_univ x⟩)
  have hnorm : ContinuousOn (fun s => 2 * normSq0S (S.family.metric s) x 2 (S.ricci s x))
      D.carrier := by
    have hc := continuous_normSq0S_family S.family.metric (fun s y => S.ricci s y)
      hS.smoothMetric.metricTensor_cont hS.ricciCont
    have hcx : Continuous (fun s : D.carrier => (s, x)) := continuous_id.prodMk continuous_const
    have hc' := (hc.comp hcx).const_mul (2 : ℝ)
    exact continuousOn_iff_continuous_domRestrict.mpr hc'
  apply curvature_of_expanding_values hdim (S.family.metric t) x
  · apply tendsto_nhds_unique_of_eventuallyEq ((hscalar t ht).mono_left hleft)
      (expanding_scalar_hasDerivAt hpos).continuousAt.continuousWithinAt
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs using hR s hs x hx
  · have hf : ContinuousAt (fun s : ℝ => 3 / (2 * s ^ 2)) t :=
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hpos.ne'))
    apply tendsto_nhds_unique_of_eventuallyEq ((hnorm t ht).mono_left hleft) hf.continuousWithinAt
    filter_upwards [Ioo_mem_nhdsLT hat] with s hs
    have hlocal : (fun p : ℝ × M => S.scalar p.1 p.2) =ᶠ[𝓝 (s, x)]
        fun p => -3 / (2 * p.1) :=
      Filter.mem_of_superset (prod_mem_nhds (isOpen_Ioo.mem_nhds hs) (hU.mem_nhds hx))
        (fun p hp => hR p.1 hp.1 p.2 hp.2)
    exact two_mul_ricciNormSq_eq_of_scalar_profile S hS (hregular hs) x hlocal
      (expanding_scalar_hasDerivAt (ha.trans_lt hs.1))

/-- At the marked time of the parabolic rescaling, every plane has curvature −¼. -/
example (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hregular : Set.Ioo a 1 ⊆ D.regular) (h1 : 1 ∈ D.carrier)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hR : ∀ s ∈ Set.Ioo a 1, ∀ y ∈ U, S.scalar s y = -3 / (2 * s))
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvature (S.family.metric 1) x v w = -(1 / 4 : ℝ) := by
  have h := ricci_and_sectional_at_endpoint_of_expanding_scalar S hS hdim ha ha1
    hregular h1 hU hx hR
  simpa only [mul_one, neg_div] using h.2 v w hvw

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Vanishing normalized volume loss in a smooth limit chart -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

open CheegerGromovCompactness Integral.Measure Geometry.Curvature

/-- Nonnegative integrands with zero limiting mass have almost everywhere zero
pointwise limit. The real integrability hypotheses exclude undefined integrals. -/
private theorem ae_eq_zero_of_integrals_bounded_by_vanishing_loss
    {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {F : ℕ → X → ℝ} {f : X → ℝ} {L : ℕ → ℝ}
    (hint : ∀ n, Integrable (F n) μ)
    (hpos : ∀ n, 0 ≤ᵐ[μ] F n)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hbound : ∀ᶠ n in atTop, (∫ x, F n x ∂μ) ≤ L n)
    (hL : Tendsto L atTop (𝓝 0)) : f =ᵐ[μ] 0 := by
  let G := fun n x => ENNReal.ofReal (F n x)
  have hm (n : ℕ) : AEMeasurable (G n) μ := (hint n).aemeasurable.ennreal_ofReal
  have hI : Tendsto (fun n => ∫⁻ x, G n x ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => ENNReal.ofReal (L n)) atTop (𝓝 0) by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL)
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hbound] with n hn
    exact (ofReal_integral_eq_lintegral_ofReal (hint n) (hpos n)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hn)
  have hzero : (fun x => liminf (fun n => G n x) atTop) =ᵐ[μ] 0 := by
    apply (lintegral_eq_zero_iff' (AEMeasurable.liminf hm)).mp
    exact le_bot_iff.mp ((lintegral_liminf_le' hm).trans_eq hI.liminf_eq)
  filter_upwards [hlim, hzero, ae_all_iff.mpr hpos] with x hx hz hnonneg
  have hG : Tendsto (fun n => G n x) atTop (𝓝 (ENNReal.ofReal (f x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
  have hle : f x ≤ 0 := ENNReal.ofReal_eq_zero.mp (hG.liminf_eq.symm.trans hz)
  exact le_antisymm hle (ge_of_tendsto' hx hnonneg)

/-- The drop of a nonnegative, nonincreasing quantity between two fixed
positive multiples of times tending to infinity vanishes. Only nonnegative
times are relevant. -/
theorem rescaled_time_drop_tendsto_zero {W : ℝ → ℝ} (hW : AntitoneOn W (Ici 0))
    (hW0 : ∀ t ∈ Ici 0, 0 ≤ W t) {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => W (Q n * a) - W (Q n * b)) atTop (𝓝 0) := by
  let V := fun t : ℝ => W (max t 0)
  have hV : Antitone V := fun a b h =>
    hW (show 0 ≤ max a 0 from le_max_right _ _) (show 0 ≤ max b 0 from le_max_right _ _)
      (max_le_max_right 0 h)
  have hVlim := tendsto_atTop_ciInf hV
    (show BddBelow (range V) from ⟨0, fun _ ⟨t, ht⟩ => ht ▸ hW0 _ (le_max_right t 0)⟩)
  have hcongr : V =ᶠ[atTop] W :=
    (eventually_ge_atTop 0).mono fun t ht => by simp only [V, max_eq_left ht]
  have hlim := hVlim.congr' hcongr
  simpa only [Function.comp_apply, sub_self] using
    (hlim.comp (hQ.atTop_mul_const ha)).sub (hlim.comp (hQ.atTop_mul_const hb))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The normalized three-dimensional scalar defect, expressed relative to the
fixed Riemannian volume of q. Both the scalar and the volume density come from
the same metric g. -/
def scalarDefectDensity (q g : SmoothRiemannianMetric I M) (age : ℝ) (x : M) : ℝ :=
  riemannianVolumeDensity q g x * (age ^ (-(3 / 2) : ℝ) * (metricScalarAt g x + 3 / (2 * age)))

/-- Spatial C² convergence on a compact set controls both factors of the
defect integrand, even without convergence of time derivatives. -/
theorem tendsto_scalarDefectDensity_of_metricCP
    (q : SmoothRiemannianMetric I M) {g : ℕ → SmoothRiemannianMetric I M}
    {h : SmoothRiemannianMetric I M} {K : Set M} (hK : IsCompact K) {x : M} (hx : x ∈ K)
    (hconv : MetricCPConvergenceOn K 2 g h q) {age : ℕ → ℝ} {s : ℝ}
    (hs : 0 < s) (hage : Tendsto age atTop (𝓝 s)) :
    Tendsto (fun i => scalarDefectDensity q (g i) (age i) x) atTop
      (𝓝 (scalarDefectDensity q h s x)) := by
  have hmetric : Tendsto (fun n => metricDerivNorm 0 (g n) h q x) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnn : 0 ≤ metricDerivNorm 0 (g n) h q x := Real.sqrt_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (derivNorm_le_sup hK (by decide : 0 ≤ 2) (g n) h q hx).trans_lt (hN n hn)
  have hρ := tendsto_riemannianVolumeDensity_of_metricDerivNorm g h q x hmetric
  have hd : Tendsto (fun n => riemannianVolumeDensity q (g n) x) atTop
      (𝓝 (riemannianVolumeDensity q h x)) := by
    simpa only [riemannianVolumeDensity_mul, mul_one] using
      hρ.const_mul (riemannianVolumeDensity q h x)
  have hscalar := (hconv.tendstoUniformlyOn_metricScalarAt hK).tendsto_at hx
  exact hd.mul ((hage.rpow_const (Or.inl hs.ne')).mul
    (hscalar.add (tendsto_const_nhds.div (hage.const_mul 2) (mul_ne_zero (by norm_num) hs.ne'))))

omit [I.Boundaryless] in
/-- The integral of the chart density on a product set is the time integral
of the defect against the Riemannian measure of each actual spatial metric. -/
theorem integral_scalarDefectDensity_box
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    (age : ℝ → ℝ) {J : Set ℝ} {U : Set M} (hU : MeasurableSet U)
    (hint : IntegrableOn (fun p : ℝ × M => scalarDefectDensity q (g p.1) (age p.1) p.2)
      (J ×ˢ U) (volume.prod (riemannianVolumeMeasure I M q))) :
    (∫ p in J ×ˢ U, scalarDefectDensity q (g p.1) (age p.1) p.2
      ∂volume.prod (riemannianVolumeMeasure I M q)) =
      ∫ s in J, (age s) ^ (-(3/2) : ℝ) *
        ∫ x in U, metricScalarAt (g s) x + 3 / (2 * age s) ∂riemannianVolumeMeasure I M (g s) := by
  let := riemannianVolumeMeasure_sigmaFinite q
  rw [setIntegral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [] with s
  have hρ : Measurable (fun x => ENNReal.ofReal (riemannianVolumeDensity q (g s) x)) :=
    ENNReal.measurable_ofReal.comp (riemannianVolumeDensity_contMDiff q (g s)).continuous.measurable
  rw [← integral_const_mul, riemannianVolumeMeasure_eq_withDensity q (g s),
      setIntegral_withDensity_eq_setIntegral_toReal_smul hρ
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hU]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (riemannianVolumeDensity_pos q (g s) x).le]
  rfl

/-- A scalar defect bounded in total by the normalized-volume drop on a
rescaled time interval vanishes throughout a relatively compact open box in
the limiting flow. C² convergence concerns the comparison metrics themselves. -/
theorem scalar_profile_of_rescaled_volume_drop
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (P : ℕ → SolutionOn (I := I) (M := M) D) (hP : ∀ n, IsSolutionOn (P n))
    (q : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 ≤ c) (hD : Icc a b ⊆ D.carrier)
    {U : Set M} (hU : IsOpen U) (hK : IsCompact (closure U))
    {Q : ℕ → ℝ} (hQpos : ∀ n, 0 < Q n) (hQ : Tendsto Q atTop atTop)
    {W : ℝ → ℝ} (hW : AntitoneOn W (Ici 0)) (hW0 : ∀ t ∈ Ici 0, 0 ≤ W t)
    (hconv : ∀ s ∈ Ioo a b, MetricCPConvergenceOn (closure U) 2
      (fun n => (P n).family.metric s) (S.family.metric s) q)
    (hbar : ∀ n, ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x ∈ U,
      -3 / (2 * (s + c / Q n)) ≤ (P n).scalar s x)
    (hcharge : ∀ᶠ n in atTop, (∫ s in a..b,
      normalizedScalarDefectIntegral ((P n).family.metric s) (s + c / Q n) U) ≤
        W (Q n * a) - W (Q n * b)) :
    ∀ s ∈ Ioo a b, ∀ x ∈ U, S.scalar s x = -3 / (2 * s) := by
  let := riemannianVolumeMeasure_sigmaFinite q
  let := riemannianVolumeMeasure_isOpenPosMeasure q
  let := riemannianVolumeMeasure_isLocallyFiniteMeasure q
  let : SecondCountableTopology H := I.secondCountableTopology
  let := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := (volume : MeasureTheory.Measure ℝ).prod (riemannianVolumeMeasure I M q)
  let B := Ioo a b ×ˢ U
  let C := Icc a b ×ˢ closure U
  have hsub : B ⊆ C := Set.prod_mono Ioo_subset_Icc_self subset_closure
  have hBc : IsOpen B := isOpen_Ioo.prod hU
  have hCc : IsCompact C := isCompact_Icc.prod hK
  let age := fun n s => s + c / Q n
  let F := fun n (p : ℝ × M) => scalarDefectDensity q ((P n).family.metric p.1) (age n p.1) p.2
  let f := fun p : ℝ × M => scalarDefectDensity q (S.family.metric p.1) p.1 p.2
  have hage (n : ℕ) : ∀ p ∈ C, 0 < age n p.1 := fun p hp =>
    add_pos_of_pos_of_nonneg (ha.trans_le hp.1.1) (div_nonneg hc (hQpos n).le)
  have hint (n : ℕ) : IntegrableOn (F n) B μ := by
    have hρ := riemannianVolumeDensity_family_continuousOn q (P n).family.metric
      (hP n).smoothMetric.metricTensor_cont.continuousOn_chartGram
    have hd : ContinuousOn (fun p : ℝ × M => age n p.1) C :=
      (continuous_fst.add_const _).continuousOn
    have hr : ContinuousOn (fun p : ℝ × M => (P n).scalar p.1 p.2) C :=
      (hP n).scalarCont.mono (fun p hp => ⟨hD hp.1, mem_univ _⟩)
    have hF : ContinuousOn (F n) C :=
      (hρ.mono (fun p hp => ⟨hD hp.1, mem_univ _⟩)).mul
        ((hd.rpow_const fun p hp => Or.inl (hage n p hp).ne').mul
          (hr.add (continuousOn_const.div (continuousOn_const.mul hd)
            (fun p hp => mul_ne_zero (by norm_num) (hage n p hp).ne'))))
    exact (hF.integrableOn_compact hCc).mono_set hsub
  have hn (n : ℕ) : 0 ≤ᵐ[μ.restrict B] F n := by
    have ht : ∀ᵐ p ∂μ.restrict B, ∀ x ∈ U,
        -3 / (2 * (p.1 + c / Q n)) ≤ (P n).scalar p.1 x := by
      dsimp only [μ, B]
      rw [← MeasureTheory.Measure.prod_restrict]
      exact MeasureTheory.Measure.quasiMeasurePreserving_fst.ae (hbar n)
    filter_upwards [ae_restrict_mem hBc.measurableSet, ht] with p hp htime
    apply mul_nonneg (riemannianVolumeDensity_pos _ _ _).le
    apply mul_nonneg (Real.rpow_nonneg (hage n p (hsub hp)).le _)
    have h := htime p.2 hp.2
    change 0 ≤ (P n).scalar p.1 p.2 + 3 / (2 * (p.1 + c / Q n))
    rw [neg_div] at h
    linarith only [h]
  have hlim : ∀ᵐ p ∂μ.restrict B, Tendsto (fun n => F n p) atTop (𝓝 (f p)) := by
    filter_upwards [ae_restrict_mem hBc.measurableSet] with p hp
    apply tendsto_scalarDefectDensity_of_metricCP q hK (subset_closure hp.2)
      (hconv p.1 hp.1) (ha.trans hp.1.1)
    have hshift : Tendsto (fun n => c / Q n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hQ
    simpa only [add_zero] using hshift.const_add p.1
  have hbound : ∀ᶠ n in atTop, (∫ p in B, F n p ∂μ) ≤ W (Q n * a) - W (Q n * b) := by
    filter_upwards [hcharge] with n hn
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hn
    have hF := integral_scalarDefectDensity_box q (P n).family.metric (age n)
      hU.measurableSet (hint n)
    apply hF.le.trans
    simpa only [normalizedScalarDefectIntegral, hdim, Nat.cast_ofNat, neg_div, age] using hn
  have hz := ae_eq_zero_of_integrals_bounded_by_vanishing_loss hint hn hlim hbound
    (rescaled_time_drop_tendsto_zero hW hW0 hQ ha (ha.trans hab))
  have heq : (fun p : ℝ × M => S.scalar p.1 p.2) =ᵐ[μ.restrict B] fun p => -3 / (2 * p.1) := by
    filter_upwards [ae_restrict_mem hBc.measurableSet, hz] with p hp h
    have hpos := ha.trans hp.1.1
    change riemannianVolumeDensity q (S.family.metric p.1) p.2 *
      (p.1 ^ (-(3/2) : ℝ) * (S.scalar p.1 p.2 + 3 / (2 * p.1))) = 0 at h
    have hslack := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (riemannianVolumeDensity_pos _ _ _).ne')).resolve_left (Real.rpow_pos_of_pos hpos _).ne'
    rw [neg_div]
    linarith only [hslack]
  have hR := hS.scalarCont.mono (show B ⊆ D.carrier ×ˢ univ from fun p hp =>
    ⟨hD (Ioo_subset_Icc_self hp.1), mem_univ _⟩)
  have ht : ContinuousOn (fun p : ℝ × M => -3 / (2 * p.1)) B :=
    continuousOn_const.div (continuousOn_const.mul continuous_fst.continuousOn)
      (fun p hp => mul_ne_zero (by norm_num) (ha.trans hp.1.1).ne')
  let : μ.IsOpenPosMeasure :=
    inferInstanceAs (volume.prod (riemannianVolumeMeasure I M q)).IsOpenPosMeasure
  have hpoint : EqOn (fun p : ℝ × M => S.scalar p.1 p.2) (fun p => -3 / (2 * p.1)) B :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := μ) heq hBc hR ht
  intro s hs x hx
  exact @hpoint (s, x) ⟨hs, hx⟩

/-- The normalized loss bound and actual convergence of the comparison metrics
give the full Ricci tensor and every sectional curvature on the last slice of
the limit box. The last time itself need not be regular. -/
theorem curvature_at_last_slice_of_rescaled_volume_drop
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (P : ℕ → SolutionOn (I := I) (M := M) D) (hP : ∀ n, IsSolutionOn (P n))
    (q : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 ≤ c) (hD : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular)
    {U : Set M} (hU : IsOpen U) (hK : IsCompact (closure U))
    {Q : ℕ → ℝ} (hQpos : ∀ n, 0 < Q n) (hQ : Tendsto Q atTop atTop)
    {W : ℝ → ℝ} (hW : AntitoneOn W (Ici 0)) (hW0 : ∀ t ∈ Ici 0, 0 ≤ W t)
    (hconv : ∀ s ∈ Ioo a b, MetricCPConvergenceOn (closure U) 2
      (fun n => (P n).family.metric s) (S.family.metric s) q)
    (hbar : ∀ n, ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x ∈ U,
      -3 / (2 * (s + c / Q n)) ≤ (P n).scalar s x)
    (hcharge : ∀ᶠ n in atTop, (∫ s in a..b,
      normalizedScalarDefectIntegral ((P n).family.metric s) (s + c / Q n) U) ≤
        W (Q n * a) - W (Q n * b)) :
    ∀ x ∈ U, S.ricci b x = (-1 / (2 * b)) •
        DifferentialGeometry.Geometry.Operator.metricTensor0S (S.family.metric b) x ∧
      ∀ (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
        Geometry.Riemannian.sectionalCurvature (S.family.metric b) x v w = -1 / (4 * b) := by
  have hR := scalar_profile_of_rescaled_volume_drop S hS P hP q hdim ha hab hc hD hU hK
    hQpos hQ hW hW0 hconv hbar hcharge
  intro x hx
  exact ricci_and_sectional_at_endpoint_of_expanding_scalar S hS hdim ha.le hab hreg
    (hD ⟨hab.le, le_rfl⟩) hU hx hR

end DifferentialGeometry.PDE.RicciFlow

end

end

section

/-! # Curvature on a smooth limit of rescaled surgery charts -/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold Topology ContDiff
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open CheegerGromovCompactness Geometry.Curvature Geometry.Operator

universe u
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {A : OrientedThreeStage.{u}} {g₀ : A.Metric} {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The starting point of the physical observation of a rescaled interval
[a,b] at scale Q. Its other endpoint is the horizon Qb. -/
def ObservationTower.scaledStart (T : ObservationTower A g₀) {Q a b : ℝ}
    (hQ : 0 < Q) (ha : 0 < a) (hab : a < b) :
    Icc (0 : ℝ) (T.observe (Q * b) (mul_pos hQ (ha.trans hab)).le).horizon :=
  ⟨Q * a, (mul_pos hQ ha).le, mul_le_mul_of_nonneg_left hab.le hQ.le⟩

/-- On one local rescaled box of a surgery flow, the lower scalar barrier
and the charge to its two actual endpoint volumes follow from the original
flow and its controlled events. -/
theorem ObservationTower.comparison_box_estimates (T : ObservationTower A g₀)
    {a b c Q : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hQ : 0 < Q)
    (h0 : InitialScalarBarrier g₀ c) {params : CutoffParameters}
    (cutoff : ∀ i,
      GeometricCutoffRecord (T.observe (Q * b) (mul_pos hQ (ha.trans hab)).le) i params)
    (hcap : (T.observe (Q * b) (mul_pos hQ (ha.trans hab)).le).HasCompactCapVolumeBound)
    (g : ℝ → SmoothRiemannianMetric ThreeModel M)
    (C : (T.observe (Q * b) (mul_pos hQ (ha.trans hab)).le).RescaledComparisonChart
      (T.scaledStart hQ ha hab) hQ g) {U : Set M} (hU : MeasurableSet U) :
    (∀ᵐ s ∂volume.restrict (Ioo a b), ∀ x,
      -3 / (2 * (s + c / Q)) ≤ metricScalarAt (g s) x) ∧
    (∫ s in a..b, normalizedScalarDefectIntegral (g s) (s + c / Q) U) ≤
      T.normalizedVolumeCurve c (Q * a) - T.normalizedVolumeCurve c (Q * b) := by
  have hqa := mul_pos hQ ha
  have hqb := mul_pos hQ (ha.trans hab)
  have hstep := mul_le_mul_of_nonneg_left hab.le hQ.le
  let H := T.observe (Q * b) hqb.le
  let r := T.scaledStart hQ ha hab
  have hinit : ∀ x, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) x := by
    simpa only [H, ObservedHistory.time_zero, zero_add] using
      (T.observeInitial (Q * b) hqb.le).stageZero_scalarLowerBound h0
  have hb := C.ae_scalar_lower_bound hc hQ cutoff hinit
  have hv := H.comparison_defectIntegral_le_normalizedVolume_drop hc hQ cutoff hinit hcap r g hU C
  refine ⟨?_, ?_⟩
  · simpa only [scaledStart, observe_horizon, mul_div_cancel_left₀ _ hQ.ne'] using hb
  · rw [T.normalizedVolumeCurve_of_nonneg c hqa.le, T.normalizedVolumeCurve_of_nonneg c hqb.le,
      T.normalizedVolumeAt_eq_slice c hqa.le hstep]
    simpa only [r, H, scaledStart, observe_horizon, normalizedVolumeAt,
      mul_div_cancel_left₀ _ hQ.ne'] using hv

/-- On an already extracted comparison patch of a three-dimensional surgery
flow, the scalar curvature of the limit follows the equality profile. On
the terminal slice every two-plane has curvature -1 / (4b). -/
theorem ObservationTower.curvature_of_rescaled_surgery_limit (T : ObservationTower A g₀)
    (S : SolutionOn (I := ThreeModel) (M := M) D) (hS : IsSolutionOn S)
    (P : ℕ → SolutionOn (I := ThreeModel) (M := M) D) (hP : ∀ n, IsSolutionOn (P n))
    (q : SmoothRiemannianMetric ThreeModel M)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (h0 : InitialScalarBarrier g₀ c)
    (hbox : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {U : Set M} (hU : IsOpen U) (hK : IsCompact (closure U))
    {params : ℝ → CutoffParameters}
    (cutoff : ∀ t (ht : 0 < t), ∀ i, GeometricCutoffRecord (T.observe t ht.le) i (params t))
    (hcap : ∀ t (ht : 0 < t), (T.observe t ht.le).HasCompactCapVolumeBound)
    {Q : ℕ → ℝ} (hQpos : ∀ n, 0 < Q n) (hQ : Tendsto Q atTop atTop)
    (C : ∀ n,
      (T.observe (Q n * b) (mul_pos (hQpos n) (ha.trans hab)).le).RescaledComparisonChart
      (T.scaledStart (hQpos n) ha hab) (hQpos n) (P n).family.metric)
    (hconv : ∀ s ∈ Ioo a b, MetricCPConvergenceOn (closure U) 2
      (fun n => (P n).family.metric s) (S.family.metric s) q) :
    (∀ s ∈ Ioo a b, ∀ x ∈ U, S.scalar s x = -3 / (2 * s)) ∧
      ∀ s ∈ Ioc a b, ∀ x ∈ U,
        S.ricci s x = (-1 / (2 * s)) • metricTensor0S (S.family.metric s) x ∧
          ∀ (v w : TangentSpace ThreeModel x), LinearIndependent ℝ ![v, w] →
            Geometry.Riemannian.sectionalCurvature (S.family.metric s) x v w = -1 / (4 * s) := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have h (n : ℕ) := T.comparison_box_estimates ha hab hc (hQpos n) h0
    (cutoff _ (mul_pos (hQpos n) (ha.trans hab))) (hcap _ (mul_pos (hQpos n) (ha.trans hab)))
    (P n).family.metric (C n) hU.measurableSet
  have hR := scalar_profile_of_rescaled_volume_drop S hS P hP q hdim ha hab hc.le hbox hU hK
    hQpos hQ ((T.normalizedVolumeCurve_antitone hc h0 cutoff hcap).antitoneOn _)
    (fun t _ => T.normalizedVolumeCurve_nonneg hc.le t) hconv
    (fun n => (h n).1.mono fun _ hs x _ => hs x) (Eventually.of_forall fun n => (h n).2)
  refine ⟨hR, ?_⟩
  intro s hs x hx
  have hsub : Ioo a s ⊆ Ioo a b := fun _ ht => ⟨ht.1, ht.2.trans_le hs.2⟩
  exact ricci_and_sectional_at_endpoint_of_expanding_scalar S hS hdim ha.le hs.1 (hsub.trans hreg)
    (hbox ⟨hs.1.le, hs.2⟩) hU hx (fun t ht => hR t (hsub ht))

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end

section

/-! # Central hyperbolicity on extracted surgery charts

Use the actual decreasing global volume of a single surgery flow observed at
successive horizons. The limit equation then implies vanishing Einstein defect.
An endpoint chart identifies the resulting small defect back at the physical
marks on the final stages of those observations.
-/

noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open Geometry.Curvature Geometry.Operator CheegerGromovCompactness ThickBackward LateBall

universe u
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {A : OrientedThreeStage.{u}} {g₀ : A.Metric} {D : RealTimeInterval}

/-- The physical final-time slices and metrics used in the normalized-volume
argument. Observe for the entire physical time Qb. -/
def ObservationTower.atScaledEnd (T : ObservationTower A g₀) {Q b : ℝ}
    (hQ : 0 < Q) (hb : 0 < b) : ObservedHistory.{u} := T.observe (Q * b) (mul_pos hQ hb).le

/-- For an extracted comparison box of a surgery flow whose physical scales
tend to infinity, the Einstein defect tends uniformly to zero at the physical
images of each compact terminal set. The original metrics belong to the
last stages at the actual horizons Qᵢb, including observations at surgery
times. The conclusion uses the initial scalar bound, the cutoff records
and cap-volume comparisons. No Einstein assumption on the limit is needed. -/
theorem ObservationTower.eventually_physical_einstein_defect_lt_of_rescaled_charts
    (T : ObservationTower A g₀)
    (S : SolutionOn (I := ThreeModel) (M := M) D) (hS : IsSolutionOn S)
    (P : ℕ → SolutionOn (I := ThreeModel) (M := M) D) (hP : ∀ n, IsSolutionOn (P n))
    (q : SmoothRiemannianMetric ThreeModel M)
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (h0 : InitialScalarBarrier g₀ c)
    (hbox : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {U : Set M} (hU : IsOpen U) (hK : IsCompact (closure U))
    {params : ℝ → CutoffParameters}
    (cutoff : ∀ t (ht : 0 < t), ∀ i, GeometricCutoffRecord (T.observe t ht.le) i (params t))
    (hcap : ∀ t (ht : 0 < t), (T.observe t ht.le).HasCompactCapVolumeBound)
    {Q : ℕ → ℝ} (hQpos : ∀ n, 0 < Q n) (hQ : Tendsto Q atTop atTop)
    (C : ∀ n, (T.atScaledEnd (hQpos n) (ha.trans hab)).RescaledComparisonChart
      (T.scaledStart (hQpos n) ha hab) (hQpos n) (P n).family.metric)
    (hconv : ∀ s ∈ Ioo a b, MetricCPConvergenceOn (closure U) 2
      (fun n => (P n).family.metric s) (S.family.metric s) q)
    {V : Set M} (hV : IsCompact V) (hVU : V ⊆ U)
    (hend : MetricCPConvergenceOn V 2 (fun n => (P n).family.metric b) (S.family.metric b) q)
    (φ : ∀ n, let H := T.atScaledEnd (hQpos n) (ha.trans hab)
      M → (H.stage (Fin.last H.eventCount)).Carrier)
    (hφ : ∀ n, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (φ n))
    (hmatch : ∀ n, let H := T.atScaledEnd (hQpos n) (ha.trans hab)
      (P n).family.metric b = localPullMetric
        (scaleMetric (Q n)⁻¹ (inv_pos.mpr (hQpos n))
          (H.stageMetric (Fin.last H.eventCount) H.horizon)) (φ n) (hφ n))
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∀ x ∈ V, let H := T.atScaledEnd (hQpos n) (ha.trans hab)
      einsteinDefectNorm (H.stageMetric (Fin.last H.eventCount) H.horizon)
        (Q n * b) (φ n x) < ξ := by
  have hlim := (T.curvature_of_rescaled_surgery_limit S hS P hP q ha hab hc h0
    hbox hreg hU hK cutoff hcap hQpos hQ C hconv).2
  let H := fun n => T.atScaledEnd (hQpos n) (ha.trans hab)
  let g := fun n => (H n).stageMetric (Fin.last (H n).eventCount) (H n).horizon
  apply eventually_physical_defect_lt_on_chart_images
    (P := fun n => (H n).stage (Fin.last (H n).eventCount)) g φ hφ hQpos
    (S.family.metric b) q hV _ (ha.trans hab) hξ
  · intro x hx
    exact (hlim b ⟨hab, le_rfl⟩ x (hVU hx)).1
  · have he : (fun n => localPullMetric
        (scaleMetric (Q n)⁻¹ (inv_pos.mpr (hQpos n)) (g n)) (φ n) (hφ n)) =
        (fun n => (P n).family.metric b) := funext (fun n => (hmatch n).symm)
    rwa [he]

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end

end

section

/-! # A hyperbolic slice under homothetic Ricci flow -/

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.LateBall

open Geometry.Curvature Geometry.Connection Geometry.Riemannian Tensor0SBundle
open Geometry.Riemannian.BonnetMyers Integral.Connection Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- Curvature −1 determines the covariant Ricci tensor at the point.
The sectional hypothesis is written with the Gram determinant cleared. -/
theorem ricci_of_hyperbolic_three_slice (h : SmoothRiemannianMetric I M)
    (x : M) (dim : Module.finrank ℝ E = 3)
    (sec : ∀ v w : TangentSpace I x, metricRm04StandardAt h x v w w v =
      -(h.inner x v v * h.inner x w w - h.inner x v w ^ 2)) :
    metricRicciAt h x = (-2 : ℝ) • metricTensorField h x := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hdiag (v : TangentSpace I x) : ricciTensor h x v v = -2 * h.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    obtain ⟨e, he, hperp⟩ := exists_perp_pos h x v (h.pos x v hv)
    rw [← ricci_eq_sum_perp h x v (h.pos x v hv) e he hperp]
    have hterm (i) :
        h.inner x (riemannOp (LeviCivita h) x (e i) v v) (e i) = -h.inner x v v := by
      rw [h.symm, ← rm04_eq_inner_riem, sec, hperp, he]
      simp
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, dim]
    norm_num
  have hpair (v w : TangentSpace I x) : ricciTensor h x v w = -2 * h.inner x v w := by
    have hsum := hdiag (v + w)
    simp only [map_add, add_apply, ricciTensor_symm h x w v, h.symm x w v] at hsum
    linarith [hdiag v, hdiag w]
  ext v
  have hv : v = vec2 (v 0) (v 1) := by funext j; fin_cases j <;> rfl
  conv_lhs => rw [hv, metricRicciAt_apply_eq_ricciTensor, hpair]
  change _ = (-2 : ℝ) * metricTensorField h x v
  rw [metricTensorField_apply]

/-- For the actual rescaled metric on any hyperbolic three-manifold, the
metric ODE is the Ricci equation and the Einstein defect is exactly √3/(1+4t). -/
theorem hyperbolic_expansion_and_defect (h : SmoothRiemannianMetric I M)
    (x : M) (dim : Module.finrank ℝ E = 3) {t : ℝ} (ht : 0 ≤ t)
    (sec : ∀ v w : TangentSpace I x, metricRm04StandardAt h x v w w v =
      -(h.inner x v v * h.inner x w w - h.inner x v w ^ 2)) :
    let g := scaleMetric (1 + 4 * t) (by positivity) h
    (∀ v w : TangentSpace I x, HasDerivAt (fun s : ℝ => (1 + 4 * s) * h.inner x v w)
      (-2 * metricRicciAt g x (vec2 v w)) t) ∧
      einsteinDefectNorm g t x = Real.sqrt 3 / (1 + 4 * t) := by
  let c := 1 + 4 * t
  have hc : 0 < c := by dsimp [c]; positivity
  let g := scaleMetric c hc h
  have hRic : metricRicciAt g x = (-2 : ℝ) • metricTensorField h x :=
    (metricRicciAt_scaleMetric c hc h x).trans (ricci_of_hyperbolic_three_slice h x dim sec)
  have hgt : metricTensorField g x = c • metricTensorField h x := by
    ext v
    simp [g, metricTensorField_apply, scaleMetric_inner, smul_eq_mul]
  have hd : (2 * t) • metricRicciAt g x + metricTensorField g x = metricTensorField h x := by
    rw [hRic, hgt, smul_smul, ← add_smul, show 2 * t * -2 + c = 1 by dsimp [c]; ring, one_smul]
  have hnorm : normSq0S h x 2 (metricTensorField h x) = 3 := by
    obtain ⟨e, he⟩ := exists_orthonormal_basis h x
    have hinv := metricInverseInBasis_of_orthonormal h e he
    have hfield : metricTensorField h x = metricTensor0S h x := by
      ext v
      rw [metricTensorField_apply, metricTensor0S_apply]
    rw [hfield, normSq0S_metricTensor0S_eq_card h e _ hinv, Fintype.card_fin]
    exact_mod_cast dim
  constructor
  · intro v w
    have hval : metricRicciAt g x (vec2 v w) = -2 * h.inner x v w := by
      rw [hRic]
      rfl
    change HasDerivAt _ (-2 * metricRicciAt g x (vec2 v w)) t
    rw [hval]
    convert (((hasDerivAt_id t).const_mul 4).const_add 1).mul_const (h.inner x v w) using 1
    · funext s
      dsimp
    · ring
  · change einsteinDefectNorm g t x = Real.sqrt 3 / c
    unfold einsteinDefectNorm
    rw [hd, normSq0S_two_scale, hnorm, ← sq, Real.sqrt_mul (sq_nonneg c⁻¹),
      Real.sqrt_sq (inv_pos.mpr hc).le, div_eq_inv_mul]

/-- The hyperbolic model supplies the central estimate uniformly in the mark,
at every tolerance. One may take T = √3 / (4ξ). -/
theorem hyperbolic_model_central_estimate (h : SmoothRiemannianMetric I M)
    (dim : Module.finrank ℝ E = 3)
    (sec : ∀ x : M, ∀ v w : TangentSpace I x, metricRm04StandardAt h x v w w v =
      -(h.inner x v v * h.inner x w w - h.inner x v w ^ 2)) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ T > (0 : ℝ), ∀ t, T ≤ t → ∀ ht : 0 ≤ t, ∀ x : M,
      einsteinDefectNorm (scaleMetric (1 + 4 * t) (by positivity) h) t x < ξ := by
  let T := Real.sqrt 3 / (4 * ξ)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro t hTt ht x
  rw [(hyperbolic_expansion_and_defect h x dim ht (sec x)).2]
  apply (div_lt_iff₀ (by positivity)).mpr
  have hbound := (div_le_iff₀ (by positivity : 0 < 4 * ξ)).mp hTt
  linarith

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
/-- The exact distance multiplier between two homothetic slices, including
the case of points in different connected components. -/
theorem hyperbolic_expansion_distance (h : SmoothRiemannianMetric I M)
    (x y : M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    riemannianEDistOf (scaleMetric (1 + 4 * b) (by positivity) h) x y =
      ENNReal.ofReal (Real.sqrt ((1 + 4 * b) / (1 + 4 * a))) *
        riemannianEDistOf (scaleMetric (1 + 4 * a) (by positivity) h) x y := by
  have hA : 0 < 1 + 4 * a := by positivity
  have hB : 0 < 1 + 4 * b := by positivity
  rw [edistOf_scale, edistOf_scale,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_div hB.le,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hA).ne']

end DifferentialGeometry.PDE.RicciFlow.LateBall

end

end

section

/-! # The final slice of the homothetically expanding example

At physical time T the metric is (1+4T)h when the initial metric h has
sectional curvature -1. Identify the actual normalized terminal metric
(4+1/T)h, its smooth limit and its exact nonzero defect before taking a limit.
-/

noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.ThickBackward

open Surgery.Topology CheegerGromovCompactness Geometry.Curvature Geometry.Riemannian
open Geometry.Operator Tensor0SBundle LateBall

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

/-- On actual constant-curvature initial data, rescaled slices converge in
every spatial derivative and retain a strictly positive, explicit defect at
each finite physical time. The limiting metric has zero defect at time one. -/
theorem expanding_hyperbolic_slices_and_their_defect (h : SmoothRiemannianMetric ThreeModel M)
    (x : M) (sec : ∀ v w : TangentSpace ThreeModel x, metricRm04StandardAt h x v w w v =
      -(h.inner x v v * h.inner x w w - h.inner x v w ^ 2))
    {T : ℕ → ℝ} (hT : ∀ i, 0 < T i) (hlarge : Tendsto T atTop atTop) :
    let H := scaleMetric 4 (by norm_num) h
    let F := fun i => scaleMetric (4 + (T i)⁻¹) (by have hi := hT i; positivity) h
    MetricCInfConvergenceOnCompacts F H H ∧
      (∀ i, einsteinDefectNorm (F i) 1 x = Real.sqrt 3 / (1 + 4 * T i)) ∧
      (∀ i, 0 < einsteinDefectNorm (F i) 1 x) ∧ einsteinDefectNorm H 1 x = 0 := by
  let H := scaleMetric 4 (by norm_num) h
  let F := fun i => scaleMetric (4 + (T i)⁻¹) (by have hi := hT i; positivity) h
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hconst : MetricCInfConvergenceOnCompacts (fun _ : ℕ => h) h h := by
    intro K _ m ε hε
    exact ⟨0, fun _ _ => by simpa only [metricDerivNormSupOn_self] using hε⟩
  have hlim : Tendsto (fun i => 4 + (T i)⁻¹) atTop (𝓝 (4:ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hlarge)
  have hmetric : MetricCInfConvergenceOnCompacts F H H := by
    intro K hK m
    exact (hconst K hK m).scaleMetric_of_tendsto hK
      (fun i => by have hi := hT i; positivity) (by norm_num) hlim
  have heq (i) : F i = scaleMetric (T i)⁻¹ (inv_pos.mpr (hT i))
      (scaleMetric (1 + 4 * T i) (by have hi := hT i; positivity) h) := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    dsimp only [F]
    simp only [scaleMetric_inner]
    field_simp [(hT i).ne']
    ring
  have hdef (i) : einsteinDefectNorm (F i) 1 x = Real.sqrt 3 / (1 + 4 * T i) := by
    rw [heq]
    have hscale := einstein_defect_under_parabolic_scaling
      (scaleMetric (1 + 4 * T i) (by have hi := hT i; positivity) h) x (T i) (T i)⁻¹
      (inv_pos.mpr (hT i))
    rw [inv_mul_cancel₀ (hT i).ne'] at hscale
    exact hscale.trans (hyperbolic_expansion_and_defect h x hdim (hT i).le sec).2
  refine ⟨hmetric, hdef, fun i => ?_, ?_⟩
  · rw [hdef]
    have hi := hT i
    positivity
  · have hRic : metricRicciAt H x = (-2:ℝ) • metricTensorField h x := by
      exact (metricRicciAt_scaleMetric _ _ h x).trans (ricci_of_hyperbolic_three_slice h x hdim sec)
    have hgt : metricTensorField H x = (4:ℝ) • metricTensorField h x := by
      ext v
      simp [H, metricTensorField_apply, scaleMetric_inner, smul_eq_mul]
    have hzero : (2 * (1:ℝ)) • metricRicciAt H x + metricTensorField H x = 0 := by
      rw [hRic, hgt, smul_smul, ← add_smul]
      norm_num
    unfold einsteinDefectNorm
    change Real.sqrt (normSq0S H x 2 _) = 0
    rw [hzero, (normSq0S_eq_zero_iff H x 2 0).mpr rfl, Real.sqrt_zero]

end DifferentialGeometry.PDE.RicciFlow.ThickBackward

end

end
