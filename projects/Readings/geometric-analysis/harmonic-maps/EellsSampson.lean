/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Metric.NeighborhoodRetraction
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import DifferentialGeometry.Geometry.Geodesic.Maximal.Interval
import DifferentialGeometry.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Comparison
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.Heat.Kernel.PointwiseForcing
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import DifferentialGeometry.Analysis.Calculus.Compactness.ArzelaAscoli
import DifferentialGeometry.Geometry.Comparison.Variation.GeodesicVariationJacobi
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.AlongCurveKato
import DifferentialGeometry.Geometry.Curvature.SectionalContraction
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
import DifferentialGeometry.Geometry.Metric.CurveEnergy.Minimizing
import DifferentialGeometry.Geometry.Operator.Gradient.MetricSharpSmoothness
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
import DifferentialGeometry.Geometry.Comparison.Variation.EndpointParallel
import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Sections
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTwoTensor.Basic
import DifferentialGeometry.Geometry.Exponential.Radial
import DifferentialGeometry.Bundle.Section
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Lifting
import DifferentialGeometry.Analysis.Calculus.Cutoff.Clamp.Smooth
import DifferentialGeometry.Geometry.Exponential.ConjugatePoint.CurvatureBound
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Bundle.TangentSpace
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences
import DifferentialGeometry.Bundle.VelocityLift
import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothMap
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.Jets
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalOrthonormalTrace
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import DifferentialGeometry.Analysis.Parabolic.Harnack.HamiltonDifferentialHarnack
import DifferentialGeometry.Analysis.Heat.Kernel.Positivity
import Mathlib.Analysis.Calculus.ParametricIntegral
import DifferentialGeometry.Analysis.Heat.Kernel.Representation
import DifferentialGeometry.Analysis.Calculus.Compactness.SmoothLimits
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Smooth representatives and the homotopy class of a limit

Use a single Euclidean tube both to smooth a continuous map and to join close maps.
The source of the second construction need only be compact.
-/

noncomputable section

open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry

namespace RicciFlow.HarmonicMaps

section Tube

variable {M N V : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Retract the segment from the embedded map to an arbitrary nearby Euclidean map. -/
theorem homotopic_of_tube {e : N → V} {r : V → N} {U : Set V} {δ : ℝ}
    (he : Continuous e) (hr : ContinuousOn r U) (hid : ∀ y, r (e y) = y)
    (hδ : 0 < δ) (hU : Metric.thickening δ (range e) ⊆ U)
    (f g : C(M, N)) (w : M → V) (hw : Continuous w)
    (hend : ∀ x, r (w x) = g x) (hnear : ∀ x, dist (w x) (e (f x)) < δ) :
    f.Homotopic g := by
  let P : unitInterval × M → V := fun z =>
    (1 - (z.1 : ℝ)) • e (f z.2) + (z.1 : ℝ) • w z.2
  have hP : Continuous P := by
    unfold P
    fun_prop
  have hmem (z : unitInterval × M) : P z ∈ U := by
    apply hU
    refine Metric.mem_thickening_iff.mpr ⟨_, mem_range_self (f z.2), ?_⟩
    exact (convex_ball (e (f z.2)) δ) (Metric.mem_ball_self hδ) (hnear z.2)
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)
  exact ⟨{ toContinuousMap := ⟨r ∘ P, hr.comp_continuous hP hmem⟩
           map_zero_left := by intro x; simp [P, hid]
           map_one_left := by intro x; simp [P, hend] }⟩

end Tube

section Representative

variable {E F M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N] [T2Space N] [Nonempty N]
  [TopologicalSpace M] [CompactSpace M]

include F in
/-- A uniform limit of continuous maps into a closed manifold is eventually homotopic
to the approximating maps. Convergence here is in the compact-open topology. -/
theorem eventually_homotopic {f : C(M, N)} {v : ℕ → C(M, N)}
    (hv : Tendsto v atTop (𝓝 f)) : ∀ᶠ j in atTop, (v j).Homotopic f := by
  obtain ⟨n, e, r, U, he, _, _, hU, heU, hr, hid⟩ :=
    exists_compact_embedding_and_retraction (E := F) (M := N)
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_range he.continuous).exists_thickening_subset_open hU heU
  let J : C(N, EuclideanSpace ℝ (Fin n)) := ⟨e, he.continuous⟩
  have ht : Tendsto (fun i => J.comp (v i)) atTop (𝓝 (J.comp f)) :=
    (ContinuousMap.continuous_postcomp J).continuousAt.tendsto.comp hv
  filter_upwards [Metric.tendsto_nhds.mp ht δ hδ] with j hj
  exact (homotopic_of_tube he.continuous hr.continuousOn hid hδ hsub f (v j)
    (e ∘ v j) (he.continuous.comp (v j).continuous) (fun x => hid (v j x))
    (fun x => lt_of_le_of_lt
      (ContinuousMap.dist_apply_le_dist (f := J.comp (v j)) (g := J.comp f) x) hj)).symm

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Every continuous map between closed manifolds with nonempty target has a smooth
representative in its free homotopy class. No curvature assumption is needed. -/
theorem exists_smooth_representative (f : C(M, N)) :
    ∃ g : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g ∧ f.Homotopic g := by
  obtain ⟨n, e, r, U, he, _, _, hU, heU, hr, hid⟩ :=
    exists_compact_embedding_and_retraction (E := F) (M := N)
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_range he.continuous).exists_thickening_subset_open hU heU
  obtain ⟨w, hnear, _⟩ := (he.continuous.comp f.continuous).exists_contMDiff_approx
    𝓘(ℝ, E) (⊤ : ℕ∞) (ε := fun _ => δ) continuous_const (fun _ => hδ)
  have hmem (x : M) : w x ∈ U :=
    hsub (Metric.mem_thickening_iff.mpr ⟨e (f x), mem_range_self _, hnear x⟩)
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (r ∘ w) := fun x =>
    ((hr _ (hmem x)).contMDiffAt (hU.mem_nhds (hmem x))).comp x w.contMDiff.contMDiffAt
  exact ⟨⟨r ∘ w, hs.continuous⟩, hs, homotopic_of_tube he.continuous hr.continuousOn
    hid hδ hsub f _ w w.contMDiff.continuous (fun _ => rfl) hnear⟩

end Representative

end RicciFlow.HarmonicMaps

end

/-! # Energy loss and almost stationary times

Time starts at zero. No derivative at zero and no limit for the velocity are assumed.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.HarmonicMaps

section Time

variable {E D : ℝ → ℝ}

/-- The integrated loss formula on a closed time interval, using two-sided
derivatives at the two ends. -/
theorem energy_loss {a b : ℝ} (h : ∀ t ∈ uIcc a b, HasDerivAt E (-D t) t)
    (hc : ContinuousOn D (uIcc a b)) :
    E b + (∫ t in a..b, D t) = E a := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => -D t) h hc.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hi
  linarith

/-- Descent at positive times and continuity down to the initial slice suffice. -/
theorem energy_antitone (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t > 0, HasDerivAt E (-D t) t) (hp : ∀ t > 0, 0 ≤ D t) :
    AntitoneOn E (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -D t) (convex_Ici 0) hc
  · rw [interior_Ici]
    exact fun t ht => (hd t ht).hasDerivWithinAt
  · rw [interior_Ici]
    exact fun t ht => neg_nonpos.mpr (hp t ht)

/-- Select times in *open* unit intervals with loss exactly the drop in energy.
Starting at two leaves a whole unit for heat comparison and a further wait. -/
theorem almost_stationary_times (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t > 0, HasDerivAt E (-D t) t) (hp : ∀ t > 0, 0 ≤ D t)
    (he : ∀ t ≥ 0, 0 ≤ E t) :
    ∃ t : ℕ → ℝ, (∀ n : ℕ, t n ∈ Ioo ((n : ℝ) + 2) ((n : ℝ) + 3)) ∧
      (∀ n : ℕ, D (t n) = E (n + 2) - E (n + 3)) ∧
      Tendsto t atTop atTop ∧ Tendsto (D ∘ t) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n => n + 2
  have ha (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  have hb (n : ℕ) : a (n + 1) = (n : ℝ) + 3 := by simp [a]; ring
  have step (n : ℕ) : ∃ t ∈ Ioo (a n) (a (n+1)), D t = E (a n) - E (a (n+1)) := by
    have h1 : a (n+1) - a n = 1 := by rw [hb]; unfold a; ring
    obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope E (fun t => -D t)
      (show a n < a (n+1) by linarith) (hc.mono fun _ h => (ha n).trans h.1)
      (fun s hs => hd s ((ha n).trans_lt hs.1))
    rw [h1, div_one] at ht'
    exact ⟨t, ht, by linarith⟩
  choose t ht hD using step
  have hanti : Antitone (E ∘ a) := by
    intro i j hij
    exact energy_antitone hc hd hp (ha i) (ha j)
      (add_le_add_left (Nat.cast_le.mpr hij) 2)
  have hbdd : BddBelow (range (E ∘ a)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact he _ (ha n)
  have hlim := tendsto_atTop_ciInf hanti hbdd
  refine ⟨t, fun n => by rw [← hb]; exact ht n, fun n => by rw [← hb]; exact hD n,
    tendsto_atTop_mono (fun n => (ht n).1.le)
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop), ?_⟩
  have eq : D ∘ t = fun n => (E ∘ a) n - (E ∘ a) (n + 1) := funext hD
  rw [eq]
  simpa only [Function.comp_apply, sub_self] using hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))

end Time

section Integral

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M] (μ : Measure M) [IsFiniteMeasure μ]

/-- Integration with respect to fixed finite volume is continuous in the uniform norm. -/
def integrateDensity : C(M, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun a f => integral_const_mul a (fun x => f x) }
    (μ.real univ) (fun f => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm))

/-- Differentiate a density in the uniform norm. Integration kills the flux term. -/
theorem energy_derivative {e : ℝ → C(M, ℝ)} {d q : C(M, ℝ)} {t : ℝ}
    (hd : HasDerivAt e d t) (hflux : (∫ x, d x + q x ∂μ) = 0) :
    HasDerivAt (fun s => ∫ x, e s x ∂μ) (-(∫ x, q x ∂μ)) t := by
  have h : integrateDensity μ d + integrateDensity μ q = 0 := by
    rw [← map_add]
    exact hflux
  rw [show -(∫ x, q x ∂μ) = integrateDensity μ d from (eq_neg_of_add_eq_zero_left h).symm]
  exact (integrateDensity μ).hasFDerivAt.comp_hasDerivAt t hd

/-- A continuous nonnegative density with zero integral is zero at every point. -/
theorem vanishing_density [μ.IsOpenPosMeasure] {q : C(M, ℝ)}
    (hp : ∀ x, 0 ≤ q x) (hz : integrateDensity μ q = 0) (x : M) : q x = 0 := by
  by_contra hx
  exact (integral_pos_of_integrable_nonneg_nonzero q.continuous
    (q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hp hx (μ := μ)).ne' hz

end Integral

end RicciFlow.HarmonicMaps

end

/-! # Tension, energy and volume on closed Riemannian manifolds

The source and target may have different dimensions. The tension is the sum of the
accelerations of the images of unit geodesics from an orthonormal frame.
-/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace RicciFlow.HarmonicMaps

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

/-- The target acceleration along the image of one source geodesic. -/
def imageAcceleration (u : M → N) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, F) (u x) := by
  let c := fun s => u (maximalGeodesic g x v s)
  have hc : c 0 = u x := congrArg u (maximalGeodesic_zero g x v)
  exact hc ▸ covDerivAlong h c (fun s => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c s (1 : ℝ)) 0

/-- Trace the image accelerations. This definition is used on twice smooth maps. -/
def mapTension (u : M → N) (x : M) : TangentSpace 𝓘(ℝ, F) (u x) :=
  ∑ i, imageAcceleration g h u x (smoothOrthoFrame g x i x)

/-- Half the squared Hilbert–Schmidt norm of the differential. -/
def mapDensity (u : M → N) (x : M) : ℝ :=
  (∑ i, let v := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x (smoothOrthoFrame g x i x)
        h.inner (u x) v v) / 2

/-- The squared length makes sense across different target tangent spaces. -/
def tensionSquared (u : M → N) (x : M) : ℝ :=
  h.inner (u x) (mapTension g h u x) (mapTension g h u x)

omit [FiniteDimensional ℝ F] in
private theorem metric_square_nonneg (y : N) (v : TangentSpace 𝓘(ℝ, F) y) :
    0 ≤ h.inner y v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (h.pos y v hv).le

omit [FiniteDimensional ℝ F] in
/-- Positivity uses the metric on the target, independently in each direction. -/
theorem mapDensity_nonneg (u : M → N) (x : M) : 0 ≤ mapDensity g h u x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => metric_square_nonneg h _ _) (by norm_num)

/-- No continuous choice of orthonormal basis on the whole manifold is necessary. -/
theorem tensionSquared_nonneg (u : M → N) (x : M) : 0 ≤ tensionSquared g h u x :=
  metric_square_nonneg h _ _

variable [T2Space M] [CompactSpace M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- Dirichlet energy with the source Riemannian volume. -/
def mapEnergy (u : M → N) : ℝ :=
  ∫ x, mapDensity g h u x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)

/-- Integrate the local first variation identity. The derivative is in the sup norm.
The construction of the flux field and the pointwise product rule are inputs. -/
theorem derivative_from_divergence {e : ℝ → C(M, ℝ)} {d q : C(M, ℝ)} {t : ℝ}
    (Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hd : HasDerivAt e d t) (hlocal : ∀ x, d x + q x = divergenceG g Z x) :
    HasDerivAt (fun s => ∫ x, e s x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g))
      (-(∫ x, q x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g))) t := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  apply energy_derivative _ hd
  simp_rw [hlocal]
  exact integral_divergence_eq_zero_of_compact g Z

/-- Zero integrated squared tension forces the actual vector to vanish at each point. -/
theorem tension_zero_of_integral (u : M → N) (hc : Continuous (tensionSquared g h u))
    (hz : (∫ x, tensionSquared g h u x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)) = 0)
    (x : M) : mapTension g h u x = 0 := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let := riemannianVolumeMeasure_isOpenPosMeasure g
  have hx := vanishing_density (riemannianVolumeMeasure 𝓘(ℝ, E) M g)
    (q := ⟨_, hc⟩) (tensionSquared_nonneg g h u) hz x
  by_contra hn
  exact (h.pos (u x) _ hn).ne' hx

end RicciFlow.HarmonicMaps

end

/-! # The constant class, directly in any curvature -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace RicciFlow.HarmonicMaps

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

open DifferentialGeometry.Geometry.Riemannian.AlongCurve

/-- A constant map sends each geodesic to a stationary curve. -/
theorem constant_harmonic (y : N) (x : M) :
    mapTension g h (fun _ => y) x = 0 := by
  have ha (v : TangentSpace 𝓘(ℝ, E) x) :
      imageAcceleration g h (fun _ => y) x v = 0 := by
    change covDerivAlong h (fun _ : ℝ => y)
      (fun s => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun _ : ℝ => y) s (1 : ℝ)) 0 = 0
    simp only [mfderiv_const]
    change covDerivAlong h (fun _ : ℝ => y) (fun _ => 0) 0 = 0
    have hz : chartRepAt (I := 𝓘(ℝ, F)) (fun _ : ℝ => y) (fun _ => 0) 0 =
        (fun _ => (0 : F)) := by
      funext t
      exact map_zero _
    rw [covDerivAlong, hz, chartCovDerivAlong, ChartChristoffel.contraction_zero_right]
    simp
  exact Finset.sum_eq_zero fun i _ => ha _

variable [T2Space M] [CompactSpace M]

/-- No flow, comparison family or curvature hypothesis is required when a
homotopy to a constant is known. The competitor may lie in any class. -/
theorem null_class_minimizer (f : C(M, N)) (y : N) (hf : f.Homotopic (ContinuousMap.const M y)) :
    ∃ u : C(M, N), f.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → mapEnergy g h u ≤ mapEnergy g h v := by
  refine ⟨ContinuousMap.const M y, hf, contMDiff_const, constant_harmonic g h y, ?_⟩
  intro v _
  have h0 : mapEnergy g h (ContinuousMap.const M y) = 0 := by
    change mapEnergy g h (fun _ => y) = 0
    simp [mapEnergy, mapDensity]
  rw [h0]
  exact integral_nonneg (mapDensity_nonneg g h v)

end RicciFlow.HarmonicMaps

end

/-! # Scalar comparison of an energy density on a closed domain

The pointwise trace calculation starts after interchanging covariant derivatives.
The comparison proof uses the compact parabolic maximum principle with potential.
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic

namespace RicciFlow.HarmonicMaps

/-- In a Ricci eigenframe w is the squared speed in each direction, λ the Ricci
eigenvalue, Q the target curvature pairing. The common third-order term cancels. -/
theorem bochner_inequality {ι : Type*} [Fintype ι] (w lam : ι → ℝ) (Q : ι → ι → ℝ)
    {K e dt lap sq third : ℝ} (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, -K ≤ lam i)
    (hQ : ∀ i j, Q i j ≤ 0) (hsq : 0 ≤ sq) (he : 2 * e = ∑ i, w i)
    (ht : dt = third)
    (hb : lap = sq + third + ∑ i, lam i * w i - ∑ i, ∑ j, Q i j) :
    dt ≤ lap + 2 * K * e := by
  have hp : -K * (2 * e) ≤ ∑ i, lam i * w i := by
    rw [he, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (hw i)
  have hq : ∑ i, ∑ j, Q i j ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hQ i j
  linarith

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- Multiplying a scalar heat solution by the integrating factor and applying
the maximum principle gives comparison on any closed time interval. -/
theorem density_comparison {T K : ℝ} (hT : 0 ≤ T) (u v : ℝ → M → ℝ)
    (hu : IsHeatPotSubsolutionOn (RealTimeInterval.closed 0 T hT)
      (stationaryMetricFamily g) (fun _ _ => 2 * K) u)
    (hv : IsHeatOnStationary (RealTimeInterval.closed 0 T hT) g v)
    (h0 : ∀ x, u 0 x ≤ v 0 x) (x : M) :
    u T x ≤ Real.exp (2 * K * T) * v T x := by
  let G := stationaryMetricFamily g
  let a : ℝ → ℝ := fun t => Real.exp (2 * K * t)
  have ha : ContDiff ℝ ∞ a := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have da (t : ℝ) : HasDerivAt a (a t * (2 * K)) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (2 * K)).exp)
  have hv' : IsHeatPotSupersolutionOn (RealTimeInterval.closed 0 T hT) G
      (fun _ _ => 2 * K) (fun t y => a t * v t y) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (ha.contMDiff.comp contMDiff_fst).contMDiffOn.mul hv.jointSmooth
    · exact (ha.continuous.comp continuous_fst).continuousOn.mul hv.jointCont
    · exact fun t ht => contMDiff_const.mul (hv.sliceSmooth t ht)
    · exact fun t ht y => ((da t).mul (hv.equation t ht y)).differentiableAt
    · intro t ht y
      have hs := hv.sliceSmooth t ((RealTimeInterval.closed 0 T hT).regular_subset ht)
      have hΔ := laplacianAt_smul G t (a t) (f := v t)
        (fun z => hs.mdifferentiableAt (by simp))
        (gradientFun_mdiffAt (G.metric t) hs y)
      change laplacianAt G t (a t • v t) y + 2 * K * (a t * v t y) ≤
        deriv (a * fun s => v s y) t
      rw [hΔ, ((da t).mul (hv.equation t ht y)).deriv]
      dsimp [G]
      exact le_of_eq (by ring)
  apply heat_pot_comparison G hT _ u _ hu hv' (2 * K)
    (fun _ _ _ => le_rfl) _ T (right_mem_Icc.mpr hT) x
  intro y
  simpa [a] using h0 y

/-- The finite-time estimate takes a constant for the scalar heat solution. -/
theorem finite_time_bound {T K A : ℝ} (hT : 0 ≤ T) (u : ℝ → M → ℝ)
    (hu : IsHeatPotSubsolutionOn (RealTimeInterval.closed 0 T hT)
      (stationaryMetricFamily g) (fun _ _ => 2 * K) u)
    (h0 : ∀ x, u 0 x ≤ A) (x : M) : u T x ≤ Real.exp (2 * K * T) * A := by
  apply density_comparison g hT u (fun _ _ => A) hu _ h0 x
  refine ⟨contMDiffOn_const, continuousOn_const, fun _ _ => contMDiff_const, ?_⟩
  intro t ht y
  unfold laplacianAt
  rw [laplacian_const, zero_mul, add_zero]
  exact hasDerivAt_const t A

/-- The finite-time bound and a uniform restart preclude a finite last time b.
The restart hypothesis expresses maximality: every available lifetime fits before b. -/
theorem no_finite_last_time {b K A : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (u : ℝ → M → ℝ) (h0 : ∀ x, u 0 x ≤ A)
    (hsub : ∀ t (ht : 0 ≤ t), t < b →
      IsHeatPotSubsolutionOn (RealTimeInterval.closed 0 t ht)
        (stationaryMetricFamily g) (fun _ _ => 2 * K) u)
    (restart : ∀ C : ℝ, 0 ≤ C → ∃ δ > 0, ∀ t ∈ Ico (0 : ℝ) b,
      (∀ x, u t x ≤ C) → t + δ ≤ b) : False := by
  obtain ⟨δ, hd, hδ⟩ := restart (Real.exp (2 * K * b) * A)
    (mul_nonneg (Real.exp_pos _).le hA)
  let t := max 0 (b - δ / 2)
  have ht : 0 ≤ t := le_max_left _ _
  have ht' : t < b := max_lt hb (by linarith)
  have hbound (x : M) : u t x ≤ Real.exp (2 * K * b) * A := by
    apply (finite_time_bound g ht u (hsub t ht ht') h0 x).trans
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht'.le (by positivity))) hA
  have hfit := hδ t ⟨ht, ht'⟩ hbound
  have : b - δ / 2 ≤ t := le_max_right _ _
  linarith

variable [T2Space M]

local instance comparisonMeasurableSpace : MeasurableSpace M := borel M
local instance comparisonBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The two scalar inputs on a unit interval, before applying any comparison.
The scalar solution starts from the given density and its value at one is represented
by a continuous kernel bounded by B. -/
def HeatWindow (K B : ℝ) (e : ℝ → C(M, ℝ)) : Prop :=
  IsHeatPotSubsolutionOn (RealTimeInterval.closed 0 1 zero_le_one)
    (stationaryMetricFamily g) (fun _ _ => 2 * K) (fun t => e t) ∧
  ∃ (v : ℝ → M → ℝ) (p : M → C(M, ℝ)),
    IsHeatOnStationary (RealTimeInterval.closed 0 1 zero_le_one) g v ∧
    (∀ x, v 0 x = e 0 x) ∧ (∀ x y, p x y ≤ B) ∧
    ∀ x, v 1 x = ∫ y, p x y * e 0 y ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)

/-- Compare from the earlier density, keeping just one unit of exponential growth. -/
theorem one_unit_bound {K B : ℝ} {e : ℝ → C(M, ℝ)} (hw : HeatWindow g K B e)
    (hp : ∀ x, 0 ≤ e 0 x) (x : M) :
    e 1 x ≤ Real.exp (2 * K) * (B *
      ∫ y, e 0 y ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)) := by
  obtain ⟨hsub, v, p, hv, h0, hB, h1⟩ := hw
  have h := density_comparison g zero_le_one (fun t => e t) v hsub hv
    (fun y => (h0 y).ge) x
  rw [mul_one, h1] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← integral_const_mul]
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact integral_mono
    (((p x).continuous.mul (e 0).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul (e 0).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun y => mul_le_mul_of_nonneg_right (hB x y) (hp y))

end RicciFlow.HarmonicMaps

end

/-! # From the trace identities to a uniform scalar heat estimate

The constant B is chosen once for the domain metric. We use the heat kernel
constructed in DifferentialGeometry and start each comparison at a smooth slice.
-/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- A pointwise input. The time derivative and the Laplacian share the term b.
The curvature signs are recorded separately for the domain and the target. -/
def TraceData (m : ℕ) (K e dt lap : ℝ) : Prop :=
  ∃ (w l : Fin m → ℝ) (Q : Fin m → Fin m → ℝ) (S b : ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, -K ≤ l i) ∧ (∀ i j, Q i j ≤ 0) ∧ 0 ≤ S ∧
    2 * e = ∑ i, w i ∧ dt = b ∧ lap = S + b + ∑ i, l i * w i - ∑ i, ∑ j, Q i j

/-- Regularity and the two traces on a translated closed interval. -/
def BochnerWindow (K : ℝ) (e : ℝ → C(M, ℝ))
    (D : RealTimeInterval := RealTimeInterval.closed 0 1 zero_le_one) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
    (fun z : ℝ × M => e z.1 z.2) (D.regular ×ˢ univ) ∧
  ContinuousOn (fun z : ℝ × M => e z.1 z.2) (D.carrier ×ˢ univ) ∧
  (∀ t ∈ D.carrier, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (e t)) ∧
  ∀ t ∈ D.regular, ∀ x, ∃ d : ℝ, HasDerivAt (fun s => e s x) d t ∧
    TraceData (Module.finrank ℝ E) K (e t x) d (laplacianAt (stationaryMetricFamily g) t (e t) x)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
/-- The pointwise trace inequalities give the scalar subsolution. -/
theorem density_subsolution {K : ℝ} {e : ℝ → C(M, ℝ)} {D : RealTimeInterval}
    (hw : BochnerWindow g K e D) :
    IsHeatPotSubsolutionOn D
      (stationaryMetricFamily g) (fun _ _ => 2 * K) (fun s => e s) := by
  obtain ⟨hj, hcont, hs, ht⟩ := hw
  refine ⟨hj, hcont, hs, ?_, ?_⟩
  · intro t h x
    obtain ⟨_, hd, _⟩ := ht t h x
    exact hd.differentiableAt
  · intro t h x
    obtain ⟨d, hd, w, l, Q, _, _, hw, hl, hQ, hS, he, hd', hΔ⟩ := ht t h x
    rw [hd.deriv]
    exact bochner_inequality w l Q hw hl hQ hS he hd' hΔ

/-- Local existence, uniqueness on overlaps and a common restart interval give a
single trajectory on a downward closed set of times. Values outside it are unused.
The trace identities are required only inside this set and away from time zero. -/
structure Lifetime (K : ℝ) (e : ℝ → C(M, ℝ)) where
  valid : ℝ → Prop
  lower : ∀ {s t}, s ≤ t → valid t → valid s
  start : ∃ a > 0, valid a
  nonneg : 0 ≤ K
  traces : ∀ a > 0, ∀ T (ht : 0 ≤ T), valid (a + T) →
    BochnerWindow g K (fun s => e (a + s)) (RealTimeInterval.closed 0 T ht)
  restart : ∀ C : ℝ, 0 ≤ C → ∃ δ > 0, ∀ t > 0, valid t →
    (∀ x, e t x ≤ C) → valid (t + δ)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
/-- A bound on any proposed finite horizon permits repeated restarts until
that horizon is passed. The initial comparison starts at a smooth positive time. -/
theorem Lifetime.reaches {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : ℝ}
    {e : ℝ → C(M, ℝ)} (P : Lifetime g K e) (T : ℝ) :
    P.valid T := by
  obtain ⟨a, ha, hstart⟩ := P.start
  by_contra hT
  have earlier (s : ℝ) (hs : P.valid s) : s < T :=
    lt_of_not_ge fun h => hT (P.lower h hs)
  obtain ⟨A, hA⟩ := (isCompact_range (e a).continuous).bddAbove
  let B := max 0 A
  have hb : 0 ≤ B := le_max_left _ _
  have h0 (x : M) : e a x ≤ B := (hA (mem_range_self x)).trans (le_max_right _ _)
  let C := Real.exp (2 * K * (T - a)) * B
  obtain ⟨δ, hd, extend⟩ := P.restart C (mul_nonneg (Real.exp_pos _).le hb)
  have step (s : ℝ) (hs : a ≤ s) (hv : P.valid s) : P.valid (s + δ) := by
    apply extend s (ha.trans_le hs) hv
    have hw := P.traces a ha (s - a) (sub_nonneg.mpr hs) (by rwa [show a + (s - a) = s by ring])
    have hu := density_subsolution g hw
    intro x
    have h := finite_time_bound g (sub_nonneg.mpr hs) (fun r => e (a + r)) hu
      (by simpa only [add_zero] using h0) x
    rw [show a + (s - a) = s by ring] at h
    refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hb)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (earlier s hv).le a)
      (mul_nonneg (by norm_num) P.nonneg)
  have all (n : ℕ) : P.valid (a + n * δ) := by
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step _ (le_add_of_nonneg_right (by positivity)) ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - a) / δ)
  exact (not_lt_of_ge (earlier _ (all n)).le) (by linarith [(div_lt_iff₀ hd).mp hn])


private theorem kernel_continuous :
    Continuous (fun z : M × M => heatKernel g 1 z.1 z.2) := by
  let P : M × M → ℝ × M × M := fun z => (1, z)
  have hP : Continuous P := continuous_const.prodMk continuous_id
  have hm : ∀ z, P z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (M × M)) :=
    fun z => ⟨mem_Ioi.mpr zero_lt_one, mem_univ z⟩
  exact (continuousOn_heatKernel g).comp_continuous hP hm

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
private theorem uniform_upper (k : M → M → ℝ)
    (hc : Continuous (fun z : M × M => k z.1 z.2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, k x y ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
  exact ⟨max 0 B, le_max_left _ _, fun x y =>
    le_trans (show k x y ≤ B from hB ⟨(x, y), rfl⟩) (le_max_right _ _)⟩

omit [T2Space M] [CompactSpace M] in
private theorem kernel_slice (k : M → M → ℝ)
    (hc : Continuous (fun z : M × M => k z.1 z.2)) (x : M) : Continuous (k x) := by
  have hi : Continuous (fun y : M => (x, y)) := continuous_const.prodMk continuous_id
  exact hc.comp hi

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Integral.Measure

private theorem smooth_window (w : C(M, ℝ)) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w) :
    ∃ v : ℝ → M → ℝ,
      IsHeatOnStationary (RealTimeInterval.closed 0 1 zero_le_one) g v ∧
      (∀ x, v 0 x = w x) ∧
      ∀ x, v 1 x = ∫ y, heatKernel g 1 x y * w y ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  let f : SmoothScalar g := ⟨w, hs⟩
  refine ⟨scalarHeatFlow g (smoothToLp g f),
    scalarHeatFlow_isHeatOnStationary_smoothInitial g f zero_le_one,
    scalarHeatFlow_smoothInitial_zero_apply g f, ?_⟩
  intro x
  exact (integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g f zero_lt_one x).symm

/-- All the scalar comparisons use the same upper bound for the kernel. -/
theorem scalar_windows :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : ℝ) (e : ℝ → C(M, ℝ)),
      BochnerWindow g K e → HeatWindow g K B e := by
  obtain ⟨B, hB, hle⟩ := uniform_upper (heatKernel g 1) (kernel_continuous g)
  refine ⟨B, hB, ?_⟩
  intro K e hw
  have sub := density_subsolution g hw
  obtain ⟨v, hv, hi, hf⟩ := smooth_window g (e 0) (sub.sliceSmooth 0 (left_mem_Icc.mpr zero_le_one))
  let p : M → C(M, ℝ) := fun x =>
    ⟨heatKernel g 1 x, kernel_slice (heatKernel g 1) (kernel_continuous g) x⟩
  exact ⟨sub, v, p, hv, hi, hle, hf⟩

end RicciFlow.HarmonicMaps

end

/-! # Jacobi fields in parallel orthonormal coordinates

Here J is a spatial derivative of a geodesic homotopy, V its derivative in the
homotopy parameter, and R the components of R(J,T)T. Only the signed pairing is used.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace RicciFlow.HarmonicMaps

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {J V R : ℝ → P}

/-- Differentiate the first variation, keeping both terms of the product rule. -/
theorem jacobi_slope {s : ℝ} (hJ : HasDerivAt J (V s) s)
    (hV : HasDerivAt V (-R s) s) :
    HasDerivAt (fun r => ⟪J r, V r⟫) (‖V s‖ ^ 2 - ⟪J s, R s⟫) s := by
  simpa only [inner_neg_right, real_inner_self_eq_norm_sq, sub_eq_add_neg, add_comm]
    using hJ.inner ℝ hV

/-- The tangent line at zero supports the energy of one spatial direction.
Its initial slope need not vanish. -/
theorem jacobi_support (hJ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt J (V s) s)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt V (-R s) s)
    (hR : ∀ s ∈ Ioo (0 : ℝ) 1, ⟪J s, R s⟫ ≤ 0) :
    ‖J 0‖ ^ 2 / 2 + ⟪J 0, V 0⟫ ≤ ‖J 1‖ ^ 2 / 2 := by
  let F : ℝ → ℝ := fun s => ‖J s‖ ^ 2 / 2
  let d : ℝ → ℝ := fun s => ⟪J s, V s⟫
  have hF (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt F (d s) s := by
    have h := (hJ s hs).norm_sq.div_const 2
    rwa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt d (‖V s‖ ^ 2 - ⟪J s, R s⟫) s := jacobi_slope (hJ s hs) (hV s hs)
  have m : MonotoneOn d (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hd s (interior_subset hs)).deriv]
      rw [interior_Icc] at hs
      exact sub_nonneg.mpr ((hR s hs).trans (sq_nonneg _))
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F d zero_lt_one
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => hF s (Ioo_subset_Icc_self hs))
  have h := m (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hc) hc.1.le
  rw [he, sub_zero, div_one] at h
  change F 0 + d 0 ≤ F 1
  linarith

/-- Local input to the energy comparison. At one domain point, use a parallel frame
along its geodesic. The whole density curve is a, with initial slope p. -/
def JacobiData (m n : ℕ) (a : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ J V R : Fin m → ℝ → EuclideanSpace ℝ (Fin n),
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (J i) (V i s) s) ∧
    (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (V i) (-R i s) s) ∧
    (∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ⟪J i s, R i s⟫ ≤ 0) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, a s = ∑ i, ‖J i s‖ ^ 2 / 2) ∧
    p = ∑ i, ⟪J i 0, V i 0⟫

/-- Sum the supporting inequalities over an orthonormal frame of the source. -/
theorem JacobiData.support {m n : ℕ} {a : ℝ → ℝ} {p : ℝ} (h : JacobiData m n a p) :
    a 0 + p ≤ a 1 := by
  obtain ⟨J, V, R, hJ, hV, hR, ha, rfl⟩ := h
  rw [ha 0 (left_mem_Icc.mpr zero_le_one), ha 1 (right_mem_Icc.mpr zero_le_one),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => jacobi_support (hJ i) (hV i) (hR i)

end RicciFlow.HarmonicMaps

end

/-! # Infinitesimal expansion without dividing by the length of a Jacobi field -/

noncomputable section

open Set Filter
open scoped RealInnerProductSpace Topology

namespace RicciFlow.HarmonicMaps

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  {J V R : ℝ → P}

private theorem monotone_from_right {f : ℝ → ℝ} {a : ℝ}
    (ha : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hd : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ d, HasDerivAt f d s ∧ (s < 1 → 0 ≤ d))
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : a ≤ f t := by
  have m : MonotoneOn f (Ioc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun x h => (hd x h).choose_spec.1.continuousAt.continuousWithinAt)
    · exact fun x h =>
        (hd x (interior_subset h)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, h, h'⟩ := hd x (interior_subset hx)
      rw [h.deriv]
      rw [interior_Ioc] at hx
      exact h' hx.2
  apply le_of_tendsto ha
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)]
    with x hx hx'
  exact m ⟨hx, le_trans (le_of_lt hx') ht.2⟩ ht (le_of_lt hx')

/-- The Jacobi equation and curvature sign force expansion from a common origin.
The auxiliary slope has derivative |V-J/s|² minus the curvature pairing. -/
theorem radial_expansion (h0 : J 0 = 0)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt J (V s) s)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt V (-R s) s)
    (hR : ∀ s ∈ Ioo (0 : ℝ) 1, ⟪J s, R s⟫ ≤ 0) :
    ‖V 0‖ ≤ ‖J 1‖ := by
  let Y : ℝ → ℝ := fun s => ⟪J s, V s⟫ - ‖J s‖ ^ 2 / s
  let F : ℝ → ℝ := fun s => ‖J s‖ ^ 2 / s ^ 2
  have hstart := (hJ 0 (left_mem_Icc.mpr zero_le_one)).tendsto_slope_zero_right
  simp only [zero_add, h0, sub_zero] at hstart
  have hF : Tendsto F (𝓝[>] 0) (𝓝 (‖V 0‖ ^ 2)) := by
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, F, div_eq_mul_inv, mul_comm]
      using hstart.norm.pow 2
  have hY : Tendsto Y (𝓝[>] 0) (𝓝 0) := by
    have hd := (jacobi_slope (hJ 0 (left_mem_Icc.mpr zero_le_one))
      (hV 0 (left_mem_Icc.mpr zero_le_one))).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have hm := hd.sub (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) tendsto_id |>.mul hF)
    simp only [h0, inner_zero_left, zero_mul, sub_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hp : 0 < s := hs
    dsimp [Y, F]
    field_simp
  have lower : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ Y s := by
    apply monotone_from_right hY
    intro s hs
    have hp := hs.1
    have hj := hJ s (Ioc_subset_Icc_self hs)
    have hv := hV s (Ioc_subset_Icc_self hs)
    refine ⟨_, (jacobi_slope hj hv).sub (hj.norm_sq.div (hasDerivAt_id' s) hp.ne'), ?_⟩
    intro hlt
    have hn := sq_nonneg ‖J s - s • V s‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at hn
    field_simp
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (hR s ⟨hp, hlt⟩) (sq_nonneg s)]
  have h : ‖V 0‖ ^ 2 ≤ F 1 := by
    refine monotone_from_right hF ?_ 1 ⟨zero_lt_one, le_rfl⟩
    intro s hs
    have hp := hs.1
    have hj := hJ s (Ioc_subset_Icc_self hs)
    refine ⟨_, hj.norm_sq.div ((hasDerivAt_id' s).pow 2) (pow_ne_zero _ hp.ne'), ?_⟩
    intro _
    have hy := lower s hs
    dsimp [Y] at hy
    dsimp
    field_simp at hy ⊢
    nlinarith
  simp [F] at h
  nlinarith [norm_nonneg (J 1)]

end RicciFlow.HarmonicMaps

end

/-! # Comparing Dirichlet energies along a geodesic homotopy

The geodesic lift and the local differential identities are geometric inputs.
The supporting inequality and its integral are conclusions.
-/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace RicciFlow.HarmonicMaps

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [CompactSpace M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

/-- The pointwise initial slopes are divergences. They can have either sign. -/
theorem energy_comparison (H : ℝ → C(M, N))
    (Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (h0 : Continuous (mapDensity g h (H 0))) (h1 : Continuous (mapDensity g h (H 1)))
    (hJ : ∀ x, JacobiData (Module.finrank ℝ E) (Module.finrank ℝ F)
      (fun s => mapDensity g h (H s) x) (divergenceG g Z x)) :
    mapEnergy g h (H 0) ≤ mapEnergy g h (H 1) := by
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hi : Integrable (mapDensity g h (H 0)) μ :=
    h0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (mapDensity g h (H 1)) μ :=
    h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : Integrable (divergenceG g Z) μ :=
    (divergence_g_contMDiff g Z).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle := integral_mono (hi.add hz) hj (fun x => (hJ x).support)
  simp only [Pi.add_apply, integral_add hi hz] at hle
  rw [show (∫ x, divergenceG g Z x ∂μ) = 0 from
    integral_divergence_eq_zero_of_compact g Z, add_zero] at hle
  exact hle

/-- A comparison supplied by geometry, including the full path of densities.
Here s ranges over the unit interval in each Jacobi equation. -/
def HasJacobiComparison (u v : C(M, N)) : Prop :=
  ∃ (H : ℝ → C(M, N)) (Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯),
    H 0 = u ∧ H 1 = v ∧ Continuous (mapDensity g h (H 0)) ∧
    Continuous (mapDensity g h (H 1)) ∧
    ∀ x, JacobiData (Module.finrank ℝ E) (Module.finrank ℝ F)
      (fun s => mapDensity g h (H s) x) (divergenceG g Z x)

/-- Pass the comparison to any competitor approximated in energy by smooth ones.
The approximation hypothesis is weaker than convergence in the first derivative norm. -/
theorem minimum_of_comparisons (u v : C(M, N)) (w : ℕ → C(M, N))
    (hw : ∀ j, HasJacobiComparison g h u (w j))
    (he : Tendsto (fun j => mapEnergy g h (w j)) atTop (𝓝 (mapEnergy g h v))) :
    mapEnergy g h u ≤ mapEnergy g h v := by
  refine ge_of_tendsto he (Eventually.of_forall fun j => ?_)
  obtain ⟨H, Z, hH, hW, h0, h1, hJ⟩ := hw j
  rw [← hH, ← hW]
  exact energy_comparison g h H Z h0 h1 hJ

end RicciFlow.HarmonicMaps

end

/-! # The harmonic limit of a controlled flow

The metric space structure on N presents its topology. All energy and tension
calculations use the Riemannian metric h. The hypotheses below are the analytic
inputs, not claims that the nonlinear initial value problem has been solved.
-/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace RicciFlow.HarmonicMaps

variable {E F M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space M] [CompactSpace M]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

local instance limitMeasurableSpace : MeasurableSpace M := borel M
local instance limitBorelSpace : BorelSpace M := ⟨rfl⟩

/-- Inputs from the map equation, first variation and Bochner traces.
The path may be extended constantly to negative times. -/
structure FlowData (f : C(M, N)) where
  u : ℝ → C(M, N)
  e : ℝ → C(M, ℝ)
  K : ℝ
  life : Lifetime g K e
  initial : u 0 = f
  joint : ∀ z : ℝ × M, life.valid z.1 → ContinuousAt (fun y : ℝ × M => u y.1 y.2) z
  smooth : ∀ t > 0, life.valid t → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u t)
  timeDiff : ∀ t > 0, life.valid t → ∀ x,
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => u s x) t
  equation : ∀ t > 0, life.valid t → ∀ x,
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => u s x) t (1 : ℝ) = mapTension g h (u t) x
  q : ℝ → C(M, ℝ)
  density : ∀ t ≥ 0, life.valid t → ∀ x, e t x = mapDensity g h (u t) x
  square : ∀ t > 0, life.valid t → ∀ x, q t x = tensionSquared g h (u t) x
  initialCont : ContinuousWithinAt e (Ici 0) 0
  variation : ∀ t > 0, life.valid t → ∃ (d : C(M, ℝ))
    (Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯),
    HasDerivAt e d t ∧ ∀ x,
      d x + h.inner (u t x) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => u s x) t (1 : ℝ))
        (mapTension g h (u t) x) = divergenceG g Z x

namespace FlowData

variable {g h} {f : C(M, N)} (U : FlowData g h f)

/-- The restart estimates used at infinity. Uniform control of spatial derivatives
implies equicontinuity and a bound for squared tension. Smooth compactness also
identifies the two components of any uniform limit. -/
def RegularAfterWait : Prop :=
  ∀ C : ℝ, (∀ t > 1, ∀ x, U.e t x ≤ C) →
    (∃ L : ℝ, ∀ t ≥ 2, ∀ x, U.q t x ≤ L) ∧
    (∀ s : ℕ → ℝ, (∀ j, 2 ≤ s j) →
      Equicontinuous (fun j x => (U.u (s j) x, U.q (s j) x))) ∧
    ∀ (s : ℕ → ℝ) (v : C(M, N)) (r : C(M, ℝ)), Tendsto s atTop atTop →
      Tendsto (U.u ∘ s) atTop (𝓝 v) → Tendsto (U.q ∘ s) atTop (𝓝 r) →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧ ∀ x, r x = tensionSquared g h v x

/-- Integrals use the same fixed volume on every slice. -/
def total (t : ℝ) : ℝ := ∫ x, U.e t x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)

/-- Total squared speed along the flow. -/
def dissipation (t : ℝ) : ℝ := ∫ x, U.q t x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)

/-- The path equation turns the first variation into loss of energy. -/
theorem total_derivative (t : ℝ) (ht : 0 < t) :
    HasDerivAt U.total (-U.dissipation t) t := by
  obtain ⟨d, Z, hd, hz⟩ := U.variation t ht (U.life.reaches t)
  refine derivative_from_divergence g (q := U.q t) Z hd fun x => ?_
  rw [U.square t ht (U.life.reaches t), tensionSquared]
  simpa only [U.equation t ht (U.life.reaches t) x] using hz x

theorem total_continuous : ContinuousOn U.total (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with ht' | ht'
  · subst t
    let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
    exact (integrateDensity (riemannianVolumeMeasure 𝓘(ℝ, E) M g)).continuous.continuousAt
      |>.comp_continuousWithinAt U.initialCont
  · exact (U.total_derivative t ht').continuousAt.continuousWithinAt

omit [T2Space M] in
theorem density_nonneg (t : ℝ) (ht : 0 ≤ t) (x : M) : 0 ≤ U.e t x := by
  rw [U.density t ht (U.life.reaches t)]
  exact mapDensity_nonneg g h _ x

omit [T2Space M] in
theorem square_nonneg (t : ℝ) (ht : 0 < t) (x : M) : 0 ≤ U.q t x := by
  rw [U.square t ht (U.life.reaches t)]
  exact tensionSquared_nonneg g h _ x

theorem dissipation_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ U.dissipation t :=
  integral_nonneg (U.square_nonneg t ht)

variable [NeZero (Module.finrank ℝ E)] in
/-- A uniform density bound for all times strictly after time one. -/
theorem eventual_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t > 1, ∀ x,
      U.e t x ≤ Real.exp (2 * U.K) * (B * U.total 0) := by
  obtain ⟨B, hB, hp⟩ := scalar_windows g
  refine ⟨B, hB, ?_⟩
  intro t ht x
  have ha := sub_pos.mpr ht
  have window := U.life.traces (t - 1) ha 1 zero_le_one (U.life.reaches _)
  have hc := one_unit_bound g (hp _ _ window)
    (by simpa only [add_zero] using U.density_nonneg (t - 1) ha.le) x
  simp only [sub_add_cancel, add_zero] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ hB) (Real.exp_pos _).le)
  exact energy_antitone U.total_continuous U.total_derivative U.dissipation_nonneg
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha.le) ha.le

theorem total_eq_energy (t : ℝ) (ht : 0 ≤ t) : U.total t = mapEnergy g h (U.u t) := by
  unfold total mapEnergy
  simp_rw [U.density t ht (U.life.reaches t)]

/-- A smooth comparison map costs no more than the original C¹ datum. -/
theorem smooth_slice_le : mapEnergy g h (U.u 1) ≤ mapEnergy g h f := by
  have h := energy_antitone U.total_continuous U.total_derivative U.dissipation_nonneg
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  rwa [U.total_eq_energy 1 zero_le_one, U.total_eq_energy 0 le_rfl, U.initial] at h

omit [T2Space M] in
/-- Following the trajectory up to any finite time really is a homotopy. -/
theorem slice_homotopic (t : ℝ) : f.Homotopic (U.u t) := by
  refine ⟨{ toContinuousMap := ⟨fun z => U.u ((z.1 : ℝ) * t) z.2, ?_⟩
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · have h : Continuous (fun z : ℝ × M => U.u z.1 z.2) :=
      continuous_iff_continuousAt.mpr fun z => U.joint z (U.life.reaches _)
    exact h.comp (((continuous_subtype_val.comp continuous_fst).mul
      continuous_const).prodMk continuous_snd)
  · intro x
    simp [U.initial]
  · intro x
    simp

variable [NeZero (Module.finrank ℝ E)] [CompactSpace N] [Nonempty N]

/-- Choose nearly stationary times, extract a *single* subsequence of maps and
squared tensions, and prove smooth harmonicity in the starting homotopy class. -/
theorem harmonic_subsequence (hr : U.RegularAfterWait) :
    ∃ (s : ℕ → ℝ) (v : C(M, N)), Tendsto s atTop atTop ∧
      Tendsto (U.u ∘ s) atTop (𝓝 v) ∧ f.Homotopic v ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧ ∀ x, mapTension g h v x = 0 := by
  obtain ⟨t, ht, _, hLarge, hd⟩ := almost_stationary_times U.total_continuous
    U.total_derivative U.dissipation_nonneg (fun s hs => integral_nonneg (U.density_nonneg s hs))
  obtain ⟨_, _, he⟩ := U.eventual_bound
  obtain ⟨⟨L, hL⟩, heq, hclosed⟩ := hr _ he
  have ht2 (j : ℕ) : 2 ≤ t j := by linarith [(ht j).1, Nat.cast_nonneg (α := ℝ) j]
  let z : ℕ → C(M, N × ℝ) := fun j => (U.u (t j)).prodMk (U.q (t j))
  have hp (x : M) : ∃ Q : Set (N × ℝ), IsCompact Q ∧ ∀ᶠ j in atTop, z j x ∈ Q :=
    ⟨univ ×ˢ Icc 0 L, isCompact_univ.prod isCompact_Icc, Eventually.of_forall fun j =>
      ⟨mem_univ _, U.square_nonneg (t j) (by linarith [ht2 j]) x, hL _ (ht2 j) x⟩⟩
  obtain ⟨φ, W, hφ, hW⟩ :=
    DifferentialGeometry.Analysis.arzela_ascoli_subseq_tendsto_of_pointwise_compact z (heq t ht2) hp
  let s := t ∘ φ
  let v : C(M, N) := ContinuousMap.fst.comp W
  let r : C(M, ℝ) := ContinuousMap.snd.comp W
  have hv : Tendsto (U.u ∘ s) atTop (𝓝 v) :=
    ((ContinuousMap.continuous_postcomp (ContinuousMap.fst : C(N × ℝ, N))).tendsto W).comp hW
  have hq : Tendsto (U.q ∘ s) atTop (𝓝 r) :=
    ((ContinuousMap.continuous_postcomp (ContinuousMap.snd : C(N × ℝ, ℝ))).tendsto W).comp hW
  have hs : Tendsto s atTop atTop := hLarge.comp hφ.tendsto_atTop
  obtain ⟨hsm, heqr⟩ := hclosed s v r hs hv hq
  obtain ⟨j, hj⟩ := (eventually_homotopic (F := F) hv).exists
  refine ⟨s, v, hs, hv, (U.slice_homotopic (s j)).trans hj, hsm, ?_⟩
  have er : ⇑r = tensionSquared g h v := funext heqr
  apply tension_zero_of_integral g h v (by rw [← er]; exact r.continuous)
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let Iμ := integrateDensity (riemannianVolumeMeasure 𝓘(ℝ, E) M g)
  have hi : Tendsto (fun j => U.dissipation (s j)) atTop (𝓝 (Iμ r)) :=
    (Iμ.continuous.tendsto r).comp hq
  rw [← er]
  exact tendsto_nhds_unique hi (hd.comp hφ.tendsto_atTop)

end FlowData

end RicciFlow.HarmonicMaps

end

/-! # Eells–Sampson from flow, regularity and comparison data

This is an implication. Nonpositive curvature is used in constructing the data.
The existence of these data is not proved here.
-/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace RicciFlow.HarmonicMaps

variable {E F M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space M] [CompactSpace M] [CompactSpace N] [Nonempty N]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

/-- The geometric and analytic inputs are explicit. The comparison is needed
only for smooth competitors. Smoothing by the flow also handles C¹ competitors. -/
theorem exists_minimizer_of_flow_and_comparison (f₀ : C(M, N))
    (flow : ∀ f : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f →
      ∃ U : FlowData g h f, U.RegularAfterWait)
    (comparison : ∀ u v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u →
      (∀ x, mapTension g h u x = 0) → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v →
      u.Homotopic v → HasJacobiComparison g h u v) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v := by
  obtain ⟨f, hf, h₀⟩ := exists_smooth_representative (E := E) (F := F) f₀
  obtain ⟨U, hU⟩ := flow f (hf.of_le (by simp))
  obtain ⟨_, u, _, _, hfu, hu, hτ⟩ := U.harmonic_subsequence hU
  have h₁ := h₀.trans hfu
  refine ⟨u, h₁, hu, hτ, ?_⟩
  intro v hv h₀v
  obtain ⟨V, _⟩ := flow v hv
  have hclass := h₁.symm.trans (h₀v.trans (V.slice_homotopic 1))
  obtain ⟨H, Z, hH, hV, hA, hB, hJ⟩ :=
    comparison u _ hu hτ (V.smooth 1 zero_lt_one (V.life.reaches 1)) hclass
  apply le_trans _ V.smooth_slice_le
  rw [← hH, ← hV]
  exact energy_comparison g h H Z hA hB hJ

end RicciFlow.HarmonicMaps

end

/-! # Convexity for an actual variation through geodesics -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

/-- Only genuine two-planes are tested. -/
def NonpositiveSectional : Prop :=
  ∀ (y : N) (v w : TangentSpace 𝓘(ℝ, F) y), LinearIndependent ℝ ![v, w] →
    sectionalCurvature h y v w ≤ 0

/-- The curvature sign also holds where the variation loses rank. -/
theorem curvature_pair_nonpos (hk : NonpositiveSectional h)
    (y : N) (v w : TangentSpace 𝓘(ℝ, F) y) :
    h.inner y v (riemannOp (LeviCivita h) y v w w) ≤ 0 := by
  by_cases hi : LinearIndependent ℝ ![v, w]
  · have hp := sectionalCurvatureDenominator_pos_of_linearIndependent h y v w hi
    have hs := hk y v w hi
    rw [sectionalCurvature_eq_riemann] at hs
    rw [sectionalCurvatureDenominator_def] at hp
    simpa only [zero_mul] using (div_le_iff₀ hp).mp hs
  by_cases hv : v = 0
  · rw [h.symm, hv, map_zero]
  rw [LinearIndependent.pair_iff' hv] at hi
  push Not at hi
  obtain ⟨a, rfl⟩ := hi
  have hz : riemannOp (LeviCivita h) y v v (a • v) = 0 := by
    have he := riemannOp_swap (LeviCivita h) y v v (a • v)
    have ht : (2 : ℝ) • riemannOp (LeviCivita h) y v v (a • v) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [he]
      abel
    exact (smul_eq_zero.mp ht).resolve_left two_ne_zero
  rw [(riemannOp (LeviCivita h) y v).map_smul, smul_apply, hz, smul_zero, map_zero]


/-- A spatial direction of a two-parameter family has its own half squared length. -/
def rayEnergy (f : ℝ → ℝ → N) (t : ℝ) : ℝ :=
  h.inner (f 0 t) (varFst (I := 𝓘(ℝ, F)) f 0 t) (varFst (I := 𝓘(ℝ, F)) f 0 t) / 2

/-- The first variable varies the geodesic, the second travels along it. -/
def raySlope (f : ℝ → ℝ → N) (t : ℝ) : ℝ :=
  h.inner (f 0 t) (covSnd h f (varFst (I := 𝓘(ℝ, F)) f) 0 t) (varFst (I := 𝓘(ℝ, F)) f 0 t)

omit [T2Space N] in
/-- Metric compatibility gives the derivative, whether or not the paths are geodesics. -/
theorem ray_derivative {f : ℝ → ℝ → N} (hf : IsSmoothVariation (I := 𝓘(ℝ, F)) f)
    (t : ℝ) : HasDerivAt (rayEnergy h f) (raySlope h f t) t := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (8 : ℕ) (f 0) :=
    (hf : ContMDiff _ _ _ _).comp (contMDiff_const.prodMk contMDiff_id)
  have hd := inner_self_hasDerivAt_along (by norm_num : (1 : ℕ∞ω) ≤ (8 : ℕ))
    h (f 0) (varFst (I := 𝓘(ℝ, F)) f 0) t hc.contMDiffAt
    (variationField_chartRep_differentiableAt f hf t)
  have he := hd.div_const 2
  rwa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at he

/-- Jacobi's equation and the curvature sign make the derivative nondecreasing. -/
theorem geodesic_slope_mono (hk : NonpositiveSectional h) {f : ℝ → ℝ → N}
    (hf : IsSmoothVariation (I := 𝓘(ℝ, F)) f)
    (hg : ∀ a, IsGeodesic h (f a)) : Monotone (raySlope h f) := by
  let J := varFst (I := 𝓘(ℝ, F)) f 0
  let V := covDerivAlong h (f 0) J
  let R := riemannOp (LeviCivita h)
  let T := curveVelocity (I := 𝓘(ℝ, F)) (f 0)
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (8 : ℕ) (f 0) :=
    (hf : ContMDiff _ _ _ _).comp (contMDiff_const.prodMk contMDiff_id)
  have hj := isJacobiAlong_varFst_of_isGeodesic h f hf hg
  have hd (t : ℝ) : HasDerivAt (raySlope h f)
      (h.inner (f 0 t) (V t) (V t) - h.inner (f 0 t) (J t) (R (f 0 t) (J t) (T t) (T t))) t := by
    have H := inner_covDeriv_hasDerivAt_along (by norm_num : (1 : ℕ∞ω) ≤ (8 : ℕ))
      h (f 0) J J t hc.contMDiffAt (variationField_covDeriv_chartRep_differentiableAt h f hf t)
      (variationField_chartRep_differentiableAt f hf t)
    rw [jacobi_d2_eq h (f 0) J (hj t), h.symm _ _ (J t), map_neg, add_comm,
      ← sub_eq_add_neg] at H
    exact H
  apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  exact sub_nonneg.mpr ((curvature_pair_nonpos h hk _ _ _).trans
    (metric_inner_self_nonneg h _ _))

/-- Supporting line at the initial endpoint, for a genuine geodesic variation. -/
theorem geodesic_support (hk : NonpositiveSectional h) {f : ℝ → ℝ → N}
    (hf : IsSmoothVariation (I := 𝓘(ℝ, F)) f)
    (hg : ∀ a, IsGeodesic h (f a)) :
    rayEnergy h f 0 + raySlope h f 0 ≤ rayEnergy h f 1 := by
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (rayEnergy h f) (raySlope h f)
    zero_lt_one (fun t _ => (ray_derivative h hf t).continuousAt.continuousWithinAt)
    (fun t _ => ray_derivative h hf t)
  have hv := geodesic_slope_mono h hk hf hg hc.1.le
  rw [hd, sub_zero, div_one] at hv
  linarith

end RicciFlow.HarmonicMaps

end

/-! # Source geodesics on a closed manifold -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The very curves used to define tension are smooth geodesics with the requested velocity. -/
theorem launch_data (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    let c := maximalGeodesic g x v
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c ∧ IsGeodesic g c ∧
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) : E) = (v : E) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
  let _ : RiemannianBundle (fun z : M => TangentSpace 𝓘(ℝ, E) z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M => TangentSpace 𝓘(ℝ, E) z) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  let _ : CompleteSpace M := inferInstance
  have he : IsMetricNorm (I := 𝓘(ℝ, E)) g :=
    fun z w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g z w
  rw [maximalGeodesic_eq_intrinsicGeodesic g he x v]
  have hg := intrinsicGeodesic_isGeodesic g he x v
  exact ⟨isGeodesic_contMDiff g hg (intrinsicGeodesic_continuous g he x v),
    hg, intrinsicGeodesic_mfderiv_zero g he x v⟩

end RicciFlow.HarmonicMaps

end

/-! # The smooth vector field in the first variation -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps


variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


open DifferentialGeometry.Geometry.Operator

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem smooth_pair {P B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
    [TopologicalSpace P] [ChartedSpace B P] {u : P → N} {V W : ∀ x, TangentSpace 𝓘(ℝ, F) (u x)}
    {s : Set P} (hu : ContMDiff I 𝓘(ℝ, F) ∞ u)
    (hv : ContMDiffOn I (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F (u x) (V x)) s)
    (hw : ContMDiffOn I (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F (u x) (W x)) s) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x => h.inner (u x) (V x) (W x)) s := by
  intro x hx
  have ht : ContMDiffWithinAt I (𝓘(ℝ, F).prod 𝓘(ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial N ℝ) (u y)
        (h.inner (u y) (V y) (W y))) s x := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
    · exact (h.contMDiff.comp hu).contMDiffAt.contMDiffWithinAt
    · exact hv x hx
    · exact hw x hx
  simp only [contMDiffWithinAt_totalSpace] at ht
  exact ht.2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Joint smoothness gives a smooth velocity section along each time slice. -/
theorem velocity_smooth {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U))
    (t : ℝ) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F (U t x)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => U s x) t (1 : ℝ))) := by
  let p : TangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨t, (1 : ℝ)⟩
  have hp : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun _ : M => p) :=
    contMDiff_const
  have hz : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (zeroSection E (TangentSpace 𝓘(ℝ, E) : M → Type _)) :=
    contMDiff_zeroSection ℝ _
  have he := (hu.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (contMDiff_equivTangentBundleProd_symm.comp (hp.prodMk hz))
  have eq (x : M) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => U s x) t (1 : ℝ) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) (Function.uncurry U) (t, x)
        ((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, E) x)) := by
    change mfderiv _ _ (Function.uncurry U ∘ fun s => (s, x)) t _ = _
    rw [mfderiv_comp (f := fun s : ℝ => (s, x)) t (hu.mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
    rfl
  simp_rw [eq]
  exact he

omit [FiniteDimensional ℝ F] in
/-- Raise the covector obtained by pairing velocity with the differential. -/
theorem smooth_flux {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    {W : ∀ x, TangentSpace 𝓘(ℝ, F) (u x)}
    (hw : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F (u x) (W x))) :
    ∃ Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯,
      ∀ x v, g.inner x (Z x) v = h.inner (u x) (W x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x v) := by
  let cv : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    fun x => ((h.inner (u x) (W x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x)).toLinearMap
  refine ⟨⟨fun x => metricSharp g x (cv x), metricSharp_contMDiff_total g (cv := cv) ?_⟩,
    fun x v => inner_metricSharp g x (cv x) v⟩
  intro α j
  have hb := DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn
    (I := 𝓘(ℝ, E)) α j
  have hbase : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) α).baseSet =
      (chartAt E α).source :=
    DifferentialGeometry.Tensor.Coordinates.trivializationAt_baseSet_eq_chartAt_source α
  rw [hbase] at hb
  have hd := (hu.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hb
  exact smooth_pair h (V := W) (W := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := 𝓘(ℝ, E)) α j x))
    hu hw.contMDiffOn hd

end RicciFlow.HarmonicMaps

end

/-! # Changing orthonormal frames in the map energy -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps


variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


variable [NeZero (Module.finrank ℝ E)] [T2Space M]

omit [FiniteDimensional ℝ F] [T2Space M] in
/-- The trace can be taken in any orthonormal basis at the point. -/
theorem density_frame (u : M → N) (x : M)
    (B : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) x)
    (hb : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) :
    mapDensity g h u x =
      (∑ i, let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x (B i)
            h.inner (u x) w w) / 2 := by
  let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x
  let A := ((h.inner (u x)).comp L).flip.comp L
  have ha := orthonormal_basis_bilin_trace g x A (fun i => smoothOrthoFrame g x i x)
    (smoothOrthoFrame_orthonormal_at_center g x)
  exact congrArg (· / 2) (ha.trans (orthonormal_basis_bilin_trace g x A B hb).symm)

omit [FiniteDimensional ℝ F] in
/-- A single frame works near each center. Continuity does not require a global frame. -/
theorem density_continuous {u : M → N}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 u) : Continuous (mapDensity g h u) := by
  rw [continuous_iff_continuousAt]
  intro α
  let V := fun (i : Fin (Module.finrank ℝ E)) x =>
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x (smoothOrthoFrame g α i x)
  have hd (i : Fin (Module.finrank ℝ E)) : Continuous
      (fun x => h.inner (u x) (V i x) (V i x)) := by
    have hv : Continuous (fun x => TotalSpace.mk' F (u x) (V i x)) :=
      (hu.continuous_tangentMap le_rfl).comp (smoothOrthoFrame_smooth g α i).continuous
    have ht : Continuous (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial N ℝ)
        (u x) (h.inner (u x) (V i x) (V i x))) := by
      apply Continuous.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      · exact h.contMDiff.continuous.comp hu.continuous
      · exact hv
      · exact hv
    rw [continuous_iff_continuousAt]
    intro x
    have ha := ht.continuousAt (x := x)
    simp only [FiberBundle.continuousAt_totalSpace] at ha
    exact ha.2
  have hc : Continuous (fun x => (∑ i, h.inner (u x) (V i x) (V i x)) / 2) :=
    (continuous_finsetSum _ fun i _ => hd i).div_const 2
  apply hc.continuousAt.congr
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓘(ℝ, E)) α] with x hx
  exact (density_frame g h u x _ (smoothOrthoFrame_orthonormal g α hx)).symm

end RicciFlow.HarmonicMaps

end

/-! # One direction of the first variation -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps


variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem variation_slice {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U)) (s : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (U s) :=
  hu.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem variation_curve {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U))
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) :
    IsSmoothVariation (I := 𝓘(ℝ, F)) (fun r s => U s (c r)) :=
  (hu.comp (contMDiff_snd.prodMk (hc.comp contMDiff_fst))).of_le (by simp)

theorem target_derivative {f : ℝ → ℝ → N}
    (hf : IsSmoothVariation (I := 𝓘(ℝ, F)) f) :
    HasDerivAt (fun r => h.inner (f r 0) (varSnd (I := 𝓘(ℝ, F)) f r 0)
      (varFst (I := 𝓘(ℝ, F)) f r 0))
      (raySlope h f 0 + h.inner (f 0 0) (varSnd (I := 𝓘(ℝ, F)) f 0 0)
        (covFst h f (varFst (I := 𝓘(ℝ, F)) f) 0 0)) 0 := by
  let k := fun s r => f r s
  have hk : IsSmoothVariation (I := 𝓘(ℝ, F)) k :=
    (hf : ContMDiff _ _ _ _).comp (contMDiff_snd.prodMk contMDiff_fst)
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (8 : ℕ) (k 0) :=
    (hk : ContMDiff _ _ _ _).comp (contMDiff_const.prodMk contMDiff_id)
  unfold raySlope
  rw [covDerivAlong_varFst_eq_covDerivAlong_varSnd h f hf]
  exact inner_deriv_at (by norm_num : (1 : ℕ∞ω) ≤ (8 : ℕ)) h (k 0)
    (varFst (I := 𝓘(ℝ, F)) k 0) (varSnd (I := 𝓘(ℝ, F)) k 0) 0 hc.contMDiffAt
    (variationField_chartRep_differentiableAt k hk 0)
    (velocityField_chartRep_differentiableAt k hk 0)

variable [T2Space M] [NeZero (Module.finrank ℝ E)]

omit [NeZero (Module.finrank ℝ E)] in
theorem source_derivative
    (Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) (hg : IsGeodesic g c) :
    HasDerivAt (fun r => g.inner (c r) (Z (c r)) (curveVelocity (I := 𝓘(ℝ, E)) c r))
      (g.inner (c 0)
        ((LeviCivita g).toFun Z.toFun (c 0) (curveVelocity (I := 𝓘(ℝ, E)) c 0))
        (curveVelocity (I := 𝓘(ℝ, E)) c 0)) 0 := by
  have hc2 := (hc.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt (x := 0)
  have hd := inner_deriv_at (by norm_num : (1 : ℕ∞ω) ≤ 2) g c (fun r => Z (c r))
    (fun r => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c r (1 : ℝ)) 0 hc2
    (chartRepAt_differentiableAt_of_total_contMDiffAt
      ((Z.contMDiff.comp hc).of_le (by simp)).contMDiffAt)
    (differentiableAt_chartRepAt_curveVelocity hc2)
  rw [covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g c 0 hc2 (hg 0),
    map_zero, add_zero, covDerivAlong_restrict_eq_leviCivita g c (fun x => Z x) 0 hc
      (Z.contMDiff.mdifferentiable (by simp) _)] at hd
  exact hd


variable [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem image_velocity {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) (r : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (u ∘ c) r (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (c r) (curveVelocity (I := 𝓘(ℝ, E)) c r) := by
  rw [mfderiv_comp r (hu.mdifferentiable (by simp) _) (hc.mdifferentiable (by simp) _)]
  rfl

/-- Compute the same scalar derivative on the source and on the target. -/
theorem directional_variation {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U))
    (Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hz : ∀ x v, g.inner x (Z x) v = h.inner (U 0 x)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (U 0) x v))
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    raySlope h (fun r s => U s (maximalGeodesic g x v r)) 0 +
      h.inner (U 0 x) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ))
        (imageAcceleration g h (U 0) x v) =
      g.inner x ((LeviCivita g).toFun Z.toFun x v) v := by
  let c := maximalGeodesic g x v
  let f := fun r s => U s (c r)
  let W := fun x => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ)
  obtain ⟨hc, hg, hv⟩ := launch_data g x v
  have he (r : ℝ) : h.inner (f r 0) (varSnd (I := 𝓘(ℝ, F)) f r 0)
      (varFst (I := 𝓘(ℝ, F)) f r 0) = g.inner (c r) (Z (c r))
        (curveVelocity (I := 𝓘(ℝ, E)) c r) := by
    rw [hz, ← image_velocity (variation_slice hu 0) hc r]
    rfl
  have ht := target_derivative h (variation_curve hu hc)
  change HasDerivAt (fun r => h.inner (f r 0) (varSnd (I := 𝓘(ℝ, F)) f r 0)
    (varFst (I := 𝓘(ℝ, F)) f r 0)) _ 0 at ht
  simp_rw [he] at ht
  have hs := ht.unique (source_derivative g Z hc hg)
  have h0 : c 0 = x := maximalGeodesic_zero g x v
  have hacc (y : M) (A : TangentSpace 𝓘(ℝ, F) (U 0 y)) (hy : y = x) :
      h.inner (U 0 y) (W y) A =
        h.inner (U 0 x) (W x) (congrArg (U 0) hy ▸ A) := by
    subst y
    rfl
  have hsrc (y : M) (w : TangentSpace 𝓘(ℝ, E) y) (hy : y = x) (hw : (w : E) = (v : E)) :
      g.inner y ((LeviCivita g).toFun Z.toFun y w) w =
        g.inner x ((LeviCivita g).toFun Z.toFun x v) v := by
    subst y
    exact congrArg (fun z => g.inner x ((LeviCivita g).toFun Z.toFun x z) z) hw
  exact (congrArg (raySlope h f 0 + ·) (hacc (c 0)
    (covFst h f (varFst (I := 𝓘(ℝ, F)) f) 0 0) h0)).symm.trans
      (hs.trans (hsrc (c 0) _ h0 hv))

omit [FiniteDimensional ℝ F] in
theorem directional_energy {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U))
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (t : ℝ) :
    rayEnergy h (fun r s => U s (maximalGeodesic g x v r)) t =
      let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (U t) x v
      h.inner (U t x) w w / 2 := by
  obtain ⟨hc, _, hv⟩ := launch_data g x v
  let c := maximalGeodesic g x v
  have he (y : M) (a : TangentSpace 𝓘(ℝ, E) y) (hy : y = x) (ha : (a : E) = (v : E)) :
      let b := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (U t) y a
      let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (U t) x v
      h.inner (U t y) b b / 2 = h.inner (U t x) w w / 2 := by
    subst y
    exact congrArg (fun z => let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (U t) x z
                             h.inner (U t x) w w / 2) ha
  exact (congrArg (fun w => h.inner (U t (c 0)) w w / 2)
    (image_velocity (variation_slice hu t) hc 0)).trans
      (he (c 0) _ (maximalGeodesic_zero g x v) hv)

end RicciFlow.HarmonicMaps

end

/-! # Testing image accelerations against target fields -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps


variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


variable [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)] [T2Space N]

/-- Test an image acceleration by a smooth target field. Both terms on the right
are quadratic in the source vector. -/
theorem acceleration_pair {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (X : Cₛ^∞⟮𝓘(ℝ, F); F, (TangentSpace 𝓘(ℝ, F) : N → Type _)⟯)
    (Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hz : ∀ y w, g.inner y (Z y) w =
      h.inner (u y) (X (u y)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u y w))
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    h.inner (u x) (X (u x)) (imageAcceleration g h u x v) =
      g.inner x ((LeviCivita g).toFun Z.toFun x v) v -
      h.inner (u x)
        ((LeviCivita h).toFun X.toFun (u x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x v))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x v) := by
  let c := maximalGeodesic g x v
  obtain ⟨hc, hg, hv⟩ := launch_data g x v
  have h0 : c 0 = x := maximalGeodesic_zero g x v
  let k := u ∘ c
  have h2 := ((hu.comp hc).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt (x := 0)
  have hd := inner_deriv_at (by norm_num : (1 : ℕ∞ω) ≤ 2) h k (fun r => X (k r))
    (fun r => mfderiv 𝓘(ℝ) 𝓘(ℝ, F) k r (1 : ℝ)) 0 h2
    (chartRepAt_differentiableAt_of_total_contMDiffAt
      ((X.contMDiff.comp (hu.comp hc)).of_le (by simp)).contMDiffAt)
    (differentiableAt_chartRepAt_curveVelocity h2)
  rw [covDerivAlong_restrict_eq_leviCivita h k (fun y => X y) 0 (hu.comp hc)
    (X.contMDiff.mdifferentiable (by simp) _)] at hd
  have he (r : ℝ) : h.inner (k r) (X (k r)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) k r (1 : ℝ)) =
      g.inner (c r) (Z (c r)) (curveVelocity (I := 𝓘(ℝ, E)) c r) := by
    rw [hz, ← image_velocity hu hc r]
    rfl
  have ds := source_derivative g Z hc hg
  have eq := hd.unique (ds.congr_of_eventuallyEq (Eventually.of_forall he))
  have ha (y : M) (A : TangentSpace 𝓘(ℝ, F) (u y)) (hy : y = x) :
      h.inner (u x) (X (u x)) (congrArg u hy ▸ A) = h.inner (u y) (X (u y)) A := by
    subst y
    rfl
  let T := fun (y : M) (w : TangentSpace 𝓘(ℝ, E) y) =>
    let b := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u y w
    g.inner y ((LeviCivita g).toFun Z.toFun y w) w -
      h.inner (u y) ((LeviCivita h).toFun X.toFun (u y) b) b
  have hT (y : M) (w : TangentSpace 𝓘(ℝ, E) y) (hy : y = x) (hw : (w : E) = (v : E)) :
      T y w = T x v := by
    subst y
    exact congrArg (T x) hw
  refine (ha (c 0) (covDerivAlong h k (fun r => mfderiv 𝓘(ℝ) 𝓘(ℝ, F) k r
    (1 : ℝ)) 0) h0).trans (Eq.trans ?_ (hT (c 0)
      (curveVelocity (I := 𝓘(ℝ, E)) c 0) h0 hv))
  dsimp only [T]
  rw [← image_velocity (c := c) hu hc 0, eq_sub_iff_add_eq, add_comm]
  exact eq

/-- Each scalar component of the acceleration is the diagonal of a bilinear form. -/
theorem acceleration_quadratic {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (x : M) (w : TangentSpace 𝓘(ℝ, F) (u x)) :
    ∃ A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ,
      ∀ v, h.inner (u x) w (imageAcceleration g h u x v) = A v v := by
  obtain ⟨X, _, hx⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt
      (I := 𝓘(ℝ, F)) (u x) w
  obtain ⟨Z, hz⟩ := smooth_flux g h hu (W := fun y => X (u y)) (X.contMDiff.comp hu)
  let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x
  let D := (LeviCivita h).toFun X.toFun (u x)
  let A := (g.inner x).comp ((LeviCivita g).toFun Z.toFun x)
  let B := ((h.inner (u x)).comp (D.comp L)).flip.comp L
  refine ⟨A - B, fun v => ?_⟩
  rw [← hx]
  exact acceleration_pair g h hu X Z hz x v

/-- Trace in any orthonormal basis, even where the map loses rank. -/
theorem tension_frame {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) (x : M)
    (B : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) x)
    (hb : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) :
    mapTension g h u x = ∑ i, imageAcceleration g h u x (B i) := by
  let w := mapTension g h u x - ∑ i, imageAcceleration g h u x (B i)
  obtain ⟨A, ha⟩ := acceleration_quadratic g h hu x w
  have hz : h.inner (u x) w w = 0 := by
    change h.inner (u x) w (mapTension g h u x - ∑ i, imageAcceleration g h u x (B i)) = 0
    rw [map_sub, mapTension, map_sum, map_sum, sub_eq_zero]
    simp_rw [ha]
    exact (orthonormal_basis_bilin_trace g x A (fun i => smoothOrthoFrame g x i x)
      (smoothOrthoFrame_orthonormal_at_center g x)).trans
        (orthonormal_basis_bilin_trace g x A B hb).symm
  by_contra hne
  exact (h.pos (u x) w (sub_ne_zero.mpr hne)).ne' hz

end RicciFlow.HarmonicMaps

end

/-! # Tracing the directional first variation -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps


variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Analysis.Elliptic

variable [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- Trace of the individual slopes. -/
def slopeTrace (U : ℝ → M → N) (x : M) : ℝ :=
  ∑ i, raySlope h (fun r s => U s (maximalGeodesic g x (smoothOrthoFrame g x i x) r)) 0

omit [FiniteDimensional ℝ F] in
theorem density_as_sum {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U)) (x : M) :
    (fun t => mapDensity g h (U t) x) =
      fun t => ∑ i, rayEnergy h
        (fun r s => U s (maximalGeodesic g x (smoothOrthoFrame g x i x) r)) t := by
  funext t
  simp_rw [directional_energy g h hu]
  exact Finset.sum_div _ _ _

theorem density_derivative {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U)) (x : M) :
    HasDerivAt (fun t => mapDensity g h (U t) x) (slopeTrace g h U x) 0 := by
  rw [density_as_sum g h hu x]
  exact HasDerivAt.fun_sum fun i _ =>
    ray_derivative h (variation_curve hu (launch_data g x (smoothOrthoFrame g x i x)).1) 0

/-- The local first variation, including the existence of the smooth divergence field. -/
theorem first_variation {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U)) :
    ∃ Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯, ∀ x,
      slopeTrace g h U x +
        h.inner (U 0 x) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ))
          (mapTension g h (U 0) x) = divergenceG g Z x := by
  obtain ⟨Z, hz⟩ := smooth_flux g h (variation_slice hu 0)
    (W := fun x => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ))
    (velocity_smooth hu 0)
  refine ⟨Z, fun x => ?_⟩
  rw [divergence_g_eq_smoothOrthoFrame_trace, mapTension, map_sum, slopeTrace,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => directional_variation g h hu Z hz x _

/-- Supporting inequality at each point, before using harmonicity or integration. -/
theorem density_support [T2Space N] (hk : NonpositiveSectional h) {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U))
    (hg : ∀ x, IsGeodesic h (fun t => U t x)) (x : M) :
    mapDensity g h (U 0) x + slopeTrace g h U x ≤ mapDensity g h (U 1) x := by
  rw [congrFun (density_as_sum g h hu x) 0, congrFun (density_as_sum g h hu x) 1,
    slopeTrace, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    geodesic_support h hk (variation_curve hu (launch_data g x (smoothOrthoFrame g x i x)).1)
      (fun _ => hg _)

end RicciFlow.HarmonicMaps

end

/-! # Differentiating a continuous field in the uniform norm -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- Compactness upgrades continuous scalar time derivatives to a derivative in C(M,ℝ). -/
theorem uniform_derivative {e : ℝ → C(M, ℝ)} {d : ℝ → M → ℝ}
    (hd : Continuous (Function.uncurry d))
    (he : ∀ t x, HasDerivAt (fun s => e s x) (d t x) t) (t : ℝ) :
    HasDerivAt e ((⟨_, hd⟩ : C(ℝ × M, ℝ)).curry t) t := by
  let D := (⟨_, hd⟩ : C(ℝ × M, ℝ)).curry
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (D.continuousAt (x := t)) ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with s hs hst
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro x
  have step {a b : ℝ} (hab : a < b) (ha : t - δ ≤ a) (hb : b ≤ t + δ) :
      dist (slope e a b x) (D t x) < ε := by
    obtain ⟨c, hc, hv⟩ := exists_hasDerivAt_eq_slope (fun r => e r x) (fun r => d r x)
      hab (fun r _ => (he r x).continuousAt.continuousWithinAt) (fun r _ => he r x)
    have hct : dist c t < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hc.1, hc.2]
    have hx := (ContinuousMap.dist_lt_iff hε).mp (hnear hct) x
    have hval : slope e a b x = D c x := by
      rw [slope_def_module]
      change (b - a)⁻¹ * (e b x - e a x) = d c x
      rw [hv, div_eq_mul_inv, mul_comm]
    rw [hval]
    exact hx
  have hs' : s ≠ t := hs
  have hst' : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hst
  rcases lt_or_gt_of_ne hs' with h | h
  · rw [slope_comm]
    exact step h (by linarith [(abs_lt.mp hst').1]) (by linarith)
  exact step h (by linarith) (by linarith [(abs_lt.mp hst').2])

end RicciFlow.HarmonicMaps

end

/-! # Spatial derivatives and the uniform time derivative -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps


variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


variable [T2Space M] [NeZero (Module.finrank ℝ E)]

omit [FiniteDimensional ℝ F] in
/-- Differentiate only in the spatial factor, using one frame near each base point. -/
theorem joint_density {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M => mapDensity g h (U p.1) p.2) := by
  intro p
  let α := p.2
  let V := fun (i : Fin (Module.finrank ℝ E)) (z : ℝ × M) =>
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (U z.1) z.2 (smoothOrthoFrame g α i z.2)
  have hv (i) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × M => TotalSpace.mk' F (U z.1 z.2) (V i z)) := by
    have hz : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)) :=
      contMDiff_zeroSection ℝ _
    have he := (hu.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (contMDiff_equivTangentBundleProd_symm.comp ((hz.comp contMDiff_fst).prodMk
        ((smoothOrthoFrame_smooth g α i).comp contMDiff_snd)))
    have eq (z : ℝ × M) : V i z =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) (Function.uncurry U) (z.1, z.2)
          ((0 : ℝ), smoothOrthoFrame g α i z.2) := by
      change mfderiv _ _ (Function.uncurry U ∘ fun y => (z.1, y)) z.2 _ = _
      rw [mfderiv_comp (f := fun y : M => (z.1, y)) z.2 (hu.mdifferentiable (by simp) _)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id), mfderiv_prod_right]
      rfl
    simp_rw [eq]
    exact he
  have ha (i) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × M => h.inner (U z.1 z.2) (V i z) (V i z)) :=
    contMDiffOn_univ.mp (smooth_pair h (V := V i) (W := V i) hu
      (hv i).contMDiffOn (hv i).contMDiffOn)
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × M => (∑ i, h.inner (U z.1 z.2) (V i z) (V i z)) / 2) := by
    simp only [div_eq_mul_inv]
    exact (contMDiff_finsetSum fun i _ => ha i).mul contMDiff_const
  apply hs.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto p)
    (smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓘(ℝ, E)) α)] with z hz
  exact density_frame g h (U z.1) z.2 _ (smoothOrthoFrame_orthonormal g α hz)


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] in
/-- Apply the time tangent (1,0) to a joint scalar field. -/
theorem smooth_uniform_derivative [CompactSpace M] {e : ℝ → C(M, ℝ)}
    (he : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M => e p.1 p.2)) (t : ℝ) :
    ∃ d : C(M, ℝ), HasDerivAt e d t ∧ ∀ x, HasDerivAt (fun s => e s x) (d x) t := by
  let J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)
  let f := fun p : ℝ × M => e p.1 p.2
  let d := fun (s : ℝ) (x : M) =>
    (mfderiv J 𝓘(ℝ) f (s, x) ((1 : ℝ), (0 : TangentSpace 𝓘(ℝ, E) x)) : ℝ)
  have hd : Continuous (Function.uncurry d) := by
    have hp : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
      have hc : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun s : ℝ => (s, (1 : ℝ))) := contMDiff_id.prodMk contMDiff_const
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hc
      exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℝ))).comp hc
    have hz : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (zeroSection E (TangentSpace 𝓘(ℝ, E) : M → Type _)) :=
      contMDiff_zeroSection ℝ _
    have ht := (he.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (contMDiff_equivTangentBundleProd_symm.comp
        ((hp.comp contMDiff_fst).prodMk (hz.comp contMDiff_snd)))
    exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
      ht.continuous)
  have hd' (s : ℝ) (x : M) : HasDerivAt (fun a => e a x) (d s x) s := by
    have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun a => e a x) :=
      he.comp (contMDiff_id.prodMk contMDiff_const)
    have eq : (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun a => e a x) s (1 : ℝ) : ℝ) = d s x := by
      change mfderiv _ _ (f ∘ fun a => (a, x)) s _ = _
      rw [mfderiv_comp (f := fun a : ℝ => (a, x)) s (he.mdifferentiable (by simp) _)
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const), mfderiv_prod_left]
      rfl
    rw [← eq, mfderiv_eq_fderiv]
    exact ((contMDiff_iff_contDiff.mp hs).differentiable (by simp) s).hasFDerivAt.hasDerivAt
  exact ⟨_, uniform_derivative hd hd' t, hd' t⟩

end RicciFlow.HarmonicMaps

end

/-! # The logarithm selected by a homotopy -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps


variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


open DifferentialGeometry.Geometry.Riemannian.Exponential

/-- Retain the footpoint. An inverse branch selects a logarithm for a pair of points. -/
def endpointMap (p : TangentBundle 𝓘(ℝ, F) N) : N × N := (p.1, expMap h p.1 p.2)

variable [T2Space N] [CompactSpace N] [NeZero (Module.finrank ℝ F)]

/-- Precisely the covering and smooth inverse properties used below. -/
def EndpointCover : Prop :=
  (∀ y : N, IsCoveringMap (expMap h y)) ∧
    IsLocalDiffeomorph 𝓘(ℝ, F).tangent (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞ (endpointMap h)

omit [FiniteDimensional ℝ E] [CompactSpace N] [NeZero (Module.finrank ℝ F)]
  [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Lift the original homotopy from the zero section. Only its final slice must be smooth. -/
theorem lifted_logarithm (hp : EndpointCover h) {u v : C(M, N)}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v)
    (huv : u.Homotopic v) :
    ∃ L : M → TangentBundle 𝓘(ℝ, F) N, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F).tangent ∞ L ∧
      ∀ x, endpointMap h (L x) = (u x, v x) := by
  obtain ⟨H⟩ := huv
  let A : C(unitInterval × M, N × N) :=
    ⟨fun z => (u z.2, H z), (u.continuous.comp continuous_snd).prodMk H.continuous⟩
  let γ := fun x => (⟨fun t => H (t, x),
    H.continuous.comp (continuous_id.prodMk continuous_const)⟩ : C(unitInterval, N))
  have h0 (x : M) : γ x 0 = expMap h (u x) 0 := by
    rw [expMap_zero]
    exact H.apply_zero x
  let V := fun x => (hp.1 (u x)).liftPath (γ x) 0 (h0 x)
  let P := fun z : unitInterval × M =>
    (⟨u z.2, V z.2 z.1⟩ : TangentBundle 𝓘(ℝ, F) N)
  have he : endpointMap h ∘ P = A := by
    funext z
    exact Prod.ext rfl (congrFun ((hp.1 (u z.2)).liftPath_lifts (γ z.2) 0 (h0 z.2)) z.1)
  have hinit : Continuous (fun x => P (0, x)) := by
    have hz : Continuous (fun x => (⟨u x, 0⟩ : TangentBundle 𝓘(ℝ, F) N)) :=
      (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, F) : N → Type _) (n := ∞)
        (IB := 𝓘(ℝ, F))).continuous.comp u.continuous
    apply hz.congr
    intro x
    exact congrArg (fun w => (⟨u x, w⟩ : TangentBundle 𝓘(ℝ, F) N))
      ((hp.1 (u x)).liftPath_zero (γ x) 0 (h0 x)).symm
  have hP : Continuous P := hp.2.isLocalHomeomorph.continuous_lift
    (T2Space.isSeparatedMap _) A he hinit fun x =>
      (FiberBundle.continuous_totalSpaceMk F (TangentSpace 𝓘(ℝ, F)) (u x)).comp
        (V x).continuous
  let L := fun x => P (1, x)
  have hc : Continuous L := hP.comp (continuous_const.prodMk continuous_id)
  have hl (x : M) : endpointMap h (L x) = (u x, v x) :=
    (congrFun he (1, x)).trans (congrArg (fun y => (u x, y)) (H.apply_one x))
  refine ⟨L, fun x => ?_, hl⟩
  have hj : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞ (endpointMap h ∘ L) := by
    rw [show endpointMap h ∘ L = fun y => (u y, v y) from funext hl]
    exact hu.prodMk hv
  have hi := hp.2 (L x)
  apply (hi.contMDiffAt_localInverse.comp x (hj x)).congr_of_eventuallyEq
  exact (hi.localInverse_eventuallyEq_left.comp_tendsto (hc.tendsto x)).symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Follow the lifted velocities. No smoothness is needed of the original homotopy. -/
theorem geodesic_homotopy (hp : EndpointCover h) {u v : C(M, N)}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v)
    (huv : u.Homotopic v) :
    ∃ U : ℝ → M → N, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U) ∧
      (∀ x, IsGeodesic h (fun t => U t x)) ∧ U 0 = u ∧ U 1 = v := by
  obtain ⟨L, hl, he⟩ := lifted_logarithm h hp hu hv huv
  let U := fun (t : ℝ) x => expMap h (L x).1 (t • (L x).2)
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F).tangent ∞
        (fun z : ℝ × M => TotalSpace.mk' F (L z.2).1 (z.1 • (L z.2).2)) := by
      exact ContMDiff.smul_bundle (s := fun z : ℝ × M => (L z.2).2)
        contMDiff_fst (hl.comp contMDiff_snd)
    exact contMDiff_snd.comp (hp.2.contMDiff.comp hs)
  · intro x
    have hL : (fun t => U t x) = maximalGeodesic h (L x).1 (L x).2 :=
      funext fun t => expMap_smul h _ _ t
    rw [hL]
    exact (launch_data h _ _).2.1
  · funext x
    change expMap h (L x).1 ((0 : ℝ) • (L x).2) = u x
    rw [zero_smul, expMap_zero]
    exact congrArg Prod.fst (he x)
  · funext x
    change expMap h (L x).1 ((1 : ℝ) • (L x).2) = v x
    rw [one_smul]
    exact congrArg Prod.snd (he x)

end RicciFlow.HarmonicMaps

end

/-! # Minimality from intrinsic data -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps


variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

variable [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)] [T2Space N]

local instance comparisonMeasurable : MeasurableSpace M := borel M
local instance comparisonBorel : BorelSpace M := ⟨rfl⟩

/-- Integrate the supporting line. Its linear term vanishes only after integration. -/
theorem geodesic_minimum (hk : NonpositiveSectional h) {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U))
    (hg : ∀ x, IsGeodesic h (fun t => U t x))
    (ht : ∀ x, mapTension g h (U 0) x = 0) :
    mapEnergy g h (U 0) ≤ mapEnergy g h (U 1) := by
  obtain ⟨Z, hz⟩ := first_variation g h hu
  have hs (x : M) : slopeTrace g h U x = divergenceG g Z x := by
    simpa only [ht x, map_zero, add_zero] using hz x
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hi (t : ℝ) : Integrable (mapDensity g h (U t)) μ :=
    (density_continuous g h ((variation_slice hu t).of_le (by simp)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (divergenceG g Z) μ :=
    (divergence_g_contMDiff g Z).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle := integral_mono ((hi 0).add hj) (hi 1) (fun x => by
    simpa only [Pi.add_apply, hs x] using density_support g h hk hu hg x)
  simp only [Pi.add_apply, integral_add (hi 0) hj] at hle
  rw [show (∫ x, divergenceG g Z x ∂μ) = 0 from
    integral_divergence_eq_zero_of_compact g Z, add_zero] at hle
  exact hle

/-- No comparison, Jacobi field or divergence field is supplied by the caller. -/
theorem harmonic_minimum [CompactSpace N] [NeZero (Module.finrank ℝ F)]
    (hk : NonpositiveSectional h) (hp : EndpointCover h) {u v : C(M, N)}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) (ht : ∀ x, mapTension g h u x = 0)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (huv : u.Homotopic v) :
    mapEnergy g h u ≤ mapEnergy g h v := by
  obtain ⟨U, hU, hg, h0, h1⟩ := geodesic_homotopy h hp hu hv huv
  rw [← h0, ← h1]
  exact geodesic_minimum g h hk hU hg (by rw [h0]; exact ht)

end RicciFlow.HarmonicMaps

end

/-! # Recovering the first variation of an actual heat path -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps


variable {E F M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


open DifferentialGeometry.Integral.DivergenceTheorem

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- Translate the origin to the current time. The two velocities have the same base point. -/
theorem velocity_shift {u c : ℝ → N} (t : ℝ)
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ c)
    (he : u =ᶠ[𝓝 t] fun s => c (s - t)) :
    MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, F) u t ∧
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) u t (1 : ℝ) : F) =
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) c 0 (1 : ℝ) : F) := by
  have hd : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
  have hs : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun s => s - t) t :=
    mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt
  refine ⟨((hc.mdifferentiable (by simp) _).comp t hs).congr_of_eventuallyEq he, ?_⟩
  have hb : (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s => s - t) t (1 : ℝ) : ℝ) = 1 := by
    rw [mfderiv_eq_fderiv]
    exact hd.deriv
  have hh : (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) u t (1 : ℝ) : F) =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (c ∘ fun s => s - t) t (1 : ℝ) : F) := by
    rw [he.mfderiv_eq]
    rfl
  rw [hh, mfderiv_comp t (hc.mdifferentiable (by simp) _) hs]
  change (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) c (t - t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s => s - t) t
    (1 : ℝ) : ℝ) : F) = _
  rw [hb, sub_self]
  rfl

variable [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- Sufficient path data. Neither squared tension nor the flux is an input. -/
structure HeatPath (f : C(M, N)) where
  u : ℝ → C(M, N)
  e : ℝ → C(M, ℝ)
  K : ℝ
  life : Lifetime g K e
  initial : u 0 = f
  joint : ∀ z : ℝ × M, life.valid z.1 → ContinuousAt (fun y : ℝ × M => u y.1 y.2) z
  regular : ∀ p : ℝ × M, 0 < p.1 → life.valid p.1 →
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun z : ℝ × M => u z.1 z.2) p
  equation : ∀ t > 0, life.valid t → ∀ x,
    mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => u s x) t (1 : ℝ) = mapTension g h (u t) x
  density : ∀ t ≥ 0, life.valid t → ∀ x, e t x = mapDensity g h (u t) x
  initialCont : ContinuousWithinAt e (Ici 0) 0

variable {g h} {f : C(M, N)} (P : HeatPath g h f)

omit [T2Space M] [NeZero (Module.finrank ℝ E)] in
/-- A smooth cutoff lets a local computation use the entire parameter line. -/
theorem HeatPath.recenter (t : ℝ) (ht : 0 < t) :
    ∃ U : ℝ → M → N,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U) ∧
        ∀ᶠ s in 𝓝 t, (P.u s : M → N) = U (s - t) := by
  obtain ⟨φ, hφ, he, hr⟩ := exists_contDiff_eventuallyEq_id_range_subset (Ioi_mem_nhds ht)
  refine ⟨fun a => P.u (φ (a + t)), ?_, ?_⟩
  · have hψ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun a => φ (a + t)) :=
      contMDiff_iff_contDiff.mpr (hφ.comp (contDiff_id.add contDiff_const))
    intro p
    exact (P.regular (φ (p.1 + t), p.2) (hr (mem_range_self _)) (P.life.reaches _)).comp p
      ((hψ.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  · filter_upwards [he] with s hs
    simp only [sub_add_cancel, hs, id_eq]

omit [T2Space M] [NeZero (Module.finrank ℝ E)] in
/-- Smoothness at one time, with the velocity identified by the equation. -/
theorem HeatPath.slice_data (t : ℝ) (ht : 0 < t) (hv : P.life.valid t) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (P.u t) ∧
    (∀ x, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, F) (fun s => P.u s x) t) ∧
    Continuous (tensionSquared g h (P.u t)) := by
  obtain ⟨U, hu, he⟩ := P.recenter t ht
  have h0 : (P.u t : M → N) = U 0 := by simpa using he.self_of_nhds
  have hx (x : M) := velocity_shift (u := fun s => P.u s x) (c := fun a => U a x) t
    (hu.comp (contMDiff_id.prodMk contMDiff_const)) (he.mono fun s hs => congrFun hs x)
  refine ⟨by rw [h0]; exact variation_slice hu 0, fun x => (hx x).1, ?_⟩
  let W := fun x => mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ)
  have hW : ∀ x, (mapTension g h (U 0) x : F) = (W x : F) := by
    intro x
    have hh := (hx x).2
    rw [P.equation t ht hv, h0] at hh
    exact hh
  rw [h0]
  have hw := velocity_smooth hu 0
  have ha := contMDiffOn_univ.mp (smooth_pair h (V := W) (W := W)
    (variation_slice hu 0) hw.contMDiffOn hw.contMDiffOn)
  apply ha.continuous.congr
  intro x
  unfold tensionSquared
  have hh : mapTension g h (U 0) x = W x := hW x
  rw [hh]


/-- No uniform differentiability, pointwise first variation or flux hypothesis is needed. -/
theorem HeatPath.local_variation (t : ℝ) (ht : 0 < t) (hv : P.life.valid t) :
    ∃ (d : C(M, ℝ)) (Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯),
      HasDerivAt P.e d t ∧ ∀ x,
        d x + h.inner (P.u t x) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => P.u s x) t (1 : ℝ))
          (mapTension g h (P.u t) x) = divergenceG g Z x := by
  obtain ⟨U, hu, he⟩ := P.recenter t ht
  have h0 : (P.u t : M → N) = U 0 := by simpa using he.self_of_nhds
  let e : ℝ → C(M, ℝ) := fun a => ⟨_, density_continuous g h
    ((variation_slice hu a).of_le (by simp))⟩
  obtain ⟨d, hd, hx⟩ := smooth_uniform_derivative (e := e) (joint_density g h hu) 0
  obtain ⟨Z, hz⟩ := first_variation g h hu
  refine ⟨d, Z, ?_, fun x => ?_⟩
  · apply (HasDerivAt.comp_sub_const t t (f := e) (f' := d) (by simpa using hd))
      |>.congr_of_eventuallyEq
    filter_upwards [he, Ioi_mem_nhds ht] with s hs hst
    ext x
    rw [P.density s (le_of_lt hst) (P.life.reaches s), hs]
    rfl
  · have hw := (velocity_shift (u := fun s => P.u s x) (c := fun a => U a x) t
      (hu.comp (contMDiff_id.prodMk contMDiff_const)) (he.mono fun s hs => congrFun hs x)).2
    have hτ : (mapTension g h (U 0) x : F) =
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ) : F) := by
      rw [P.equation t ht hv x, h0] at hw
      exact hw
    have hτ' : mapTension g h (U 0) x =
        mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ) := hτ
    rw [(hx x).unique (density_derivative g h hu x), P.equation t ht hv x, h0]
    simpa only [← hτ'] using hz x

/-- The previous compactness argument can now be applied to these reduced inputs. -/
def HeatPath.toFlow : FlowData g h f where
  u := P.u
  e := P.e
  K := P.K
  life := P.life
  initial := P.initial
  joint := P.joint
  smooth t ht hv := (P.slice_data t ht hv).1
  timeDiff t ht hv := (P.slice_data t ht hv).2.1
  equation := P.equation
  q t := if ht : 0 < t then ⟨_, (P.slice_data t ht (P.life.reaches t)).2.2⟩ else 0
  density := P.density
  square t ht _ x := by simp only [dite_eq_left ht]; rfl
  initialCont := P.initialCont
  variation := P.local_variation

end RicciFlow.HarmonicMaps

end

/-! # Eells–Sampson with the remaining inputs displayed -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps


variable {E F M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


variable [T2Space M] [CompactSpace M] [CompactSpace N] [Nonempty N]
  [NeZero (Module.finrank ℝ E)] [NeZero (Module.finrank ℝ F)]

/-- Local heat theory and the exponential covering are still inputs. First variation,
Jacobi comparison and the passage to all C¹ competitors are conclusions. -/
theorem exists_minimizer_of_heat_and_cover (f₀ : C(M, N))
    (hk : NonpositiveSectional h) (hp : EndpointCover h)
    (flow : ∀ f : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f →
      ∃ P : HeatPath g h f, P.toFlow.RegularAfterWait) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v := by
  obtain ⟨f, hf, h₀⟩ := exists_smooth_representative (E := E) (F := F) f₀
  obtain ⟨P, hP⟩ := flow f (hf.of_le (by simp))
  obtain ⟨_, u, _, _, hfu, hu, hτ⟩ := P.toFlow.harmonic_subsequence hP
  have h₁ := h₀.trans hfu
  refine ⟨u, h₁, hu, hτ, ?_⟩
  intro v hv h₀v
  obtain ⟨Q, _⟩ := flow v hv
  let V := Q.toFlow
  have hc := h₁.symm.trans (h₀v.trans (V.slice_homotopic 1))
  exact (harmonic_minimum g h hk hp hu hτ
    (V.smooth 1 zero_lt_one (V.life.reaches 1)) hc).trans V.smooth_slice_le

end RicciFlow.HarmonicMaps

end

/-! # Exponential maps on a compact target of nonpositive curvature -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Compactness gives completeness for the distance built from the given metric. -/
theorem exp_data :
    (∀ y : N, expDomain h y = univ) ∧
    ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, F) ∞
      (fun z : TangentBundle 𝓘(ℝ, F) N => expMap h z.1 z.2) ∧
    ∀ y : N, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun v : F => expMap h y v) := by
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  let _ : IsManifold 𝓘(ℝ, F) 1 N := IsManifold.of_le (n := ∞) (by decide)
  let _ : RiemannianBundle (fun z : N => TangentSpace 𝓘(ℝ, F) z) := ⟨h.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle F (fun z : N => TangentSpace 𝓘(ℝ, F) z) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  let _ : EMetricSpace N := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, F) N
  let _ : CompleteSpace N := inferInstance
  have he : IsMetricNorm (I := 𝓘(ℝ, F)) h :=
    fun z w => tensor0SBundle_enorm_eq_riemannianBundle_enorm h z w
  refine ⟨expDomain_eq_univ_of_completeSpace h he, ?_, ?_⟩
  · simp_rw [expMap_eq_expMapIntrinsic h he]
    exact intrinsicExp_smooth h he
  · intro y
    rw [expMap_eq_expMapIntrinsic h he]
    exact intrinsicFiber_smooth h he y

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The zero upper curvature bound rules out a kernel even on long rays. -/
theorem exp_bijective (hk : NonpositiveSectional h) (y : N) (v : F) :
    Function.Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun w : F => expMap h y w) v) := by
  have hi := injective_mfderiv_expMap_of_curvature_upper_bound h y v
    (by rw [(exp_data h).1]; trivial) (κ := 0) (by positivity) (by
      intro t _ w
      rw [zero_mul, h.symm]
      exact curvature_pair_nonpos h hk _ w _)
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

omit [NeZero (Module.finrank ℝ F)] in
/-- For an endomorphism, surjectivity suffices in finite dimension. -/
theorem invertible_of_onto (A : F →L[ℝ] F) (ha : Function.Surjective A) :
    A.IsInvertible := by
  exact ⟨ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr ha))
    (LinearMap.range_eq_top.mpr ha), rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Inverse branches with fixed footpoint are smooth. -/
theorem exp_local (hk : NonpositiveSectional h) (y : N) :
    IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun v : F => expMap h y v) := by
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  intro v
  have hd := exp_bijective h hk y v
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ v) ((exp_data h).2.2 y).contMDiffOn
  exact invertible_of_onto (F := F)
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun w : F => expMap h y w) v : F →L[ℝ] F) hd.2


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The first component can be moved by a section. Change velocity to correct the second. -/
theorem endpoint_local (hk : NonpositiveSectional h) :
    IsLocalDiffeomorph 𝓘(ℝ, F).tangent (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞ (endpointMap h) := by
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  let _ : IsManifold 𝓘(ℝ, F) 1 N := IsManifold.of_le (n := ∞) (by decide)
  have hs : ContMDiff 𝓘(ℝ, F).tangent (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞ (endpointMap h) :=
    (contMDiff_proj (TangentSpace 𝓘(ℝ, F))).prodMk (exp_data h).2.1
  rintro ⟨y, v⟩
  obtain ⟨X, _, hx⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt (I := 𝓘(ℝ, F)) y v
  rw [← hx]
  let z : TangentBundle 𝓘(ℝ, F) N := ⟨y, X y⟩
  let A : F × F →L[ℝ] F × F :=
    mfderiv 𝓘(ℝ, F).tangent (𝓘(ℝ, F).prod 𝓘(ℝ, F)) (endpointMap h) z
  let S := fun x : N => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, F) N)
  let i := fun w : F => (⟨y, w⟩ : TangentBundle 𝓘(ℝ, F) N)
  have ds := hs.mdifferentiable (by simp) z
  have dX : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent S y :=
    X.contMDiff.mdifferentiable (by simp) y
  have di : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent i (X y) :=
    (contMDiff_tangentFiber (I := 𝓘(ℝ, F)) (n := ∞) y).mdifferentiable (by simp) _
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ z) hs.contMDiffOn
  apply invertible_of_onto (F := F × F) A
  rintro ⟨a, b⟩
  let u : F × F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F).tangent S y a
  have ha : (A u).1 = a := by
    have e := mfderiv_comp y (g := endpointMap h) (f := S) ds dX
    have dr := (exp_data h).2.1.mdifferentiable (by simp) z
    have e' := mfderiv_prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, F)) (x := y))
      (dr.comp y dX)
    rw [mfderiv_id] at e'
    exact congrArg (fun T => (T a : F × F).1) (e.symm.trans e')
  obtain ⟨w, hw⟩ := (exp_bijective h hk y (X y)).2 (b - (A u).2)
  let r : F × F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F).tangent i (X y) w
  have hr : A r = (0, b - (A u).2) := by
    have e := mfderiv_comp (X y : F) (g := endpointMap h) (f := i) ds di
    have e' := mfderiv_prodMk (mdifferentiableAt_const (I := 𝓘(ℝ, F))
      (I' := 𝓘(ℝ, F)) (c := y)) (((exp_data h).2.2 y).mdifferentiable (by simp) (X y))
    rw [mfderiv_const (M := F) (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, F)) (c := y)
      (x := X y)] at e'
    exact (DFunLike.congr_fun (e.symm.trans e') w).trans (Prod.ext rfl hw)
  refine ⟨u + r, ?_⟩
  rw [map_add, hr]
  exact Prod.ext ((add_zero _).trans ha) (add_sub_cancel _ _)

end RicciFlow.HarmonicMaps

end

/-! # Continuation of lifts by compact confinement -/

noncomputable section

open Set Filter
open scoped Topology

namespace RicciFlow.HarmonicMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {p : X → Y} {γ : ℝ → Y} {x : X}

/-- Reach time t with a lift starting at x. Values outside the interval are immaterial. -/
def LiftsTo (p : X → Y) (γ : ℝ → Y) (x : X) (t : ℝ) : Prop :=
  ∃ k : ℝ → X, k 0 = x ∧ ContinuousOn k (Icc 0 t) ∧ EqOn (p ∘ k) γ (Icc 0 t)

/-- Glue on an inverse branch which contains the old endpoint. -/
theorem extend_lift (hγ : Continuous γ) {t b : ℝ} (ht : 0 ≤ t) (hb : t ≤ b)
    {k : ℝ → X} (h0 : k 0 = x) (hc : ContinuousOn k (Icc 0 t))
    (he : EqOn (p ∘ k) γ (Icc 0 t)) (e : OpenPartialHomeomorph X Y)
    (hp : p = e) (hs : k t ∈ e.source) (hm : MapsTo γ (Icc t b) e.target) :
    LiftsTo p γ x b := by
  subst p
  let l := fun r => if r ≤ t then k r else e.symm (γ r)
  have h₁ : EqOn l k (Icc 0 t) := fun r hr => ite_eq_left hr.2
  have h₂ : EqOn l (e.symm ∘ γ) (Icc t b) := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr'
    · have h : e (k t) = γ t := he ⟨ht, le_rfl⟩
      simp only [l, ite_eq_left le_rfl, Function.comp_apply, ← h, e.left_inv hs]
    · exact ite_eq_right hr'.not_ge
  refine ⟨l, (h₁ (left_mem_Icc.mpr ht)).trans h0, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc ht hb]
    exact (hc.congr h₁).union_of_isClosed
      ((e.continuousOn_symm.comp hγ.continuousOn hm).congr h₂) isClosed_Icc isClosed_Icc
  · intro r hr
    rcases le_total r t with h | h
    · exact (congrArg e (h₁ ⟨hr.1, h⟩)).trans (he ⟨hr.1, h⟩)
    · exact (congrArg e (h₂ ⟨h, hr.2⟩)).trans (e.right_inv (hm ⟨h, hr.2⟩))

/-- A compact set of possible endpoints suffices. The partial lifts need not be chosen
compatibly. Take a subsequence at the supremum, then use a single inverse branch. -/
theorem lift_of_compact [FirstCountableTopology X] [T2Space Y]
    (hp : IsLocalHomeomorph p) (hγ : Continuous γ) (hx : p x = γ 0)
    {K : Set X} (hK : IsCompact K)
    (bound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℝ → X, k 0 = x → ContinuousOn k (Icc 0 t) →
      EqOn (p ∘ k) γ (Icc 0 t) → k t ∈ K) :
    LiftsTo p γ x 1 := by
  let S := {t ∈ Icc (0 : ℝ) 1 | LiftsTo p γ x t}
  have h0 : 0 ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun _ => x, rfl, continuousOn_const, ?_⟩
    intro r hr
    rw [show r = 0 from le_antisymm hr.2 hr.1]
    exact hx
  have hb : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
  let b := sSup S
  have hb₁ : b ≤ 1 := csSup_le ⟨0, h0⟩ (fun _ ht => ht.1.2)
  obtain ⟨u, _, hu, hs⟩ := exists_seq_tendsto_sSup ⟨0, h0⟩ hb
  choose k hk hc he using fun n => (hs n).2
  obtain ⟨z, _, σ, hσ, hz⟩ := hK.tendsto_subseq
    (x := fun n => k n (u n)) (fun n => bound _ (hs n).1 _ (hk n) (hc n) (he n))
  have hu' : Tendsto (u ∘ σ) atTop (𝓝 b) := hu.comp hσ.tendsto_atTop
  have heq : p z = γ b := by
    apply tendsto_nhds_unique (hp.continuous.continuousAt.tendsto.comp hz)
    apply (hγ.continuousAt.tendsto.comp hu').congr'
    exact Eventually.of_forall fun n => (he (σ n) ⟨(hs (σ n)).1.1, le_rfl⟩).symm
  obtain ⟨e, hze, hpe⟩ := hp z
  have hm : γ b ∈ e.target := by rw [← heq, hpe]; exact e.map_source hze
  obtain ⟨a, c, ⟨ha, hc'⟩, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((e.open_target.preimage hγ).mem_nhds hm)
  obtain ⟨n, hn, hn'⟩ := ((hz.eventually (e.open_source.mem_nhds hze)).and
    (hu'.eventually (eventually_gt_nhds ha))).exists
  have hreach (d : ℝ) (hbd : b ≤ d) (hd : d < c) : LiftsTo p γ x d := by
    apply extend_lift hγ (hs (σ n)).1.1 ((le_csSup hb (hs (σ n))).trans hbd)
      (hk (σ n)) (hc (σ n)) (he (σ n)) e hpe hn
    exact fun _ hr => hi ⟨lt_of_lt_of_le hn' hr.1, lt_of_le_of_lt hr.2 hd⟩
  rcases hb₁.eq_or_lt with h | h
  · exact hreach 1 h.le (h ▸ hc')
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min h hc')
  have hds : d ∈ S := ⟨⟨(le_csSup hb h0).trans hd.le, (lt_min_iff.mp hd').1.le⟩,
    hreach d hd.le (lt_min_iff.mp hd').2⟩
  exact (hd.not_ge (le_csSup hb hds)).elim

end RicciFlow.HarmonicMaps

end

/-! # A covering criterion using only one family of paths in each neighborhood -/

noncomputable section

open Set Filter
open scoped Topology unitInterval

namespace RicciFlow.HarmonicMaps

variable {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] [T2Space X] {p : X → Y}

/-- Continuous dependence of the lifted paths follows from local invertibility. -/
theorem lift_family (hp : IsLocalHomeomorph p)
    {H : I × A → Y} (hc : Continuous H) {s : A → X} (hs : Continuous s)
    (lift : ∀ a, ∃ k : I → X, Continuous k ∧ k 0 = s a ∧ ∀ t, p (k t) = H (t, a)) :
    ∃ L : I × A → X, Continuous L ∧ (∀ a, L (0, a) = s a) ∧ ∀ z, p (L z) = H z := by
  choose k hk h0 he using lift
  let L := fun z : I × A => k z.2 z.1
  refine ⟨L, ?_, h0, fun z => he z.2 z.1⟩
  exact hp.continuous_lift (T2Space.isSeparatedMap _) ⟨H, hc⟩
    (funext fun z => he z.2 z.1) (hs.congr fun a => (h0 a).symm) hk

/-- The sheet index is the endpoint over the center of a backwards lift.
Forward lifting from that index gives the inverse trivialization. -/
theorem sheets_of_lifts [T2Space Y] (hp : IsLocalHomeomorph p)
    {y : Y} {U : Set Y} (hy : y ∈ U) (ho : IsOpen U)
    {H : I × U → Y} (hc : Continuous H) (h0 : ∀ a, H (0, a) = y)
    (h1 : ∀ a, H (1, a) = a.1)
    (forward : ∀ a : U, ∀ x, p x = y →
      ∃ k : I → X, Continuous k ∧ k 0 = x ∧ ∀ t, p (k t) = H (t, a))
    (back : ∀ a : U, ∀ x, p x = a.1 →
      ∃ k : I → X, Continuous k ∧ k 0 = x ∧ ∀ t, p (k t) = H (σ t, a)) :
    IsEvenlyCovered p y (p ⁻¹' {y}) := by
  have hd : DiscreteTopology (p ⁻¹' {y}) :=
    (hp.isLocalHomeomorphOn.isDiscrete_of_image
      ((finite_singleton y).subset (image_preimage_subset p {y})).isDiscrete).to_subtype
  let π : (p ⁻¹' U) → U := fun z => ⟨p z, z.2⟩
  have hπ : Continuous π := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  let q := fun a : U × (p ⁻¹' {y}) => a.2.1
  obtain ⟨F, hF, hF0, hFe⟩ := lift_family hp
    (H := fun z : I × (U × (p ⁻¹' {y})) => H (z.1, z.2.1))
    (hc.comp (continuous_fst.prodMk continuous_snd.fst))
    (s := q) (continuous_subtype_val.comp continuous_snd)
    (fun a => forward a.1 a.2 a.2.2)
  obtain ⟨B, hB, hB0, hBe⟩ := lift_family hp
    (H := fun z : I × (p ⁻¹' U) => H (σ z.1, π z.2))
    (hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (hπ.comp continuous_snd))) continuous_subtype_val (fun z => back (π z) z rfl)
  have eF (a : U × (p ⁻¹' {y})) : p (F (1, a)) = a.1.1 := (hFe (1, a)).trans (h1 a.1)
  have eB (z : (p ⁻¹' U)) : p (B (1, z)) = y := by
    rw [hBe]
    simp only [unitInterval.symm_one, h0]
  let f : U × (p ⁻¹' {y}) → (p ⁻¹' U) :=
    fun a => ⟨F (1, a), show p (F (1, a)) ∈ U by rw [eF]; exact a.1.2⟩
  let b : (p ⁻¹' U) → U × (p ⁻¹' {y}) := fun z => (π z, ⟨B (1, z), eB z⟩)
  have e (z : (p ⁻¹' U)) (a : U × (p ⁻¹' {y})) (ha : a.1 = π z)
      (t : I) (ht : F (t, a) = B (σ t, z)) : ∀ r, F (r, a) = B (σ r, z) := by
    apply congrFun ((T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective
      (hF.comp (continuous_id.prodMk (continuous_const (y := a))))
      (hB.comp (unitInterval.continuous_symm.prodMk (continuous_const (y := z)))) _ t ht)
    funext r
    exact (hFe (r, a)).trans (by
      simp only [Function.comp_apply, hBe, unitInterval.symm_symm, ha])
  refine ⟨hd, U, hy, ho, ho.preimage hp.continuous,
    ⟨⟨b, f, ?_, ?_⟩, hπ.prodMk ((hB.comp (continuous_const.prodMk continuous_id)).subtype_mk _),
      (hF.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩, fun _ => rfl⟩
  · intro z
    apply Subtype.ext
    have hb : F (0, b z) = B (σ 0, z) := by rw [hF0, unitInterval.symm_zero]
    exact (e z (b z) rfl 0 hb 1).trans (by rw [unitInterval.symm_one, hB0])
  · intro a
    have ha : a.1 = π (f a) := Subtype.ext (eF a).symm
    refine Prod.ext ha.symm (Subtype.ext ?_)
    have hf : F (1, a) = B (σ 1, f a) := by rw [unitInterval.symm_one, hB0]
    have eq := e (f a) a ha 1 hf 0
    rw [unitInterval.symm_zero, hF0] at eq
    exact eq.symm

end RicciFlow.HarmonicMaps

end

/-! # A radial bound for partial lifts -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

/-- Integrating factor on an interval of length at most one. No endpoint derivative is needed. -/
theorem escape_bound {t C : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {E : ℝ → ℝ}
    (hc : ContinuousOn E (Icc 0 t)) (h0 : 0 ≤ E 0 + C)
    (hd : ∀ r ∈ Ioo (0 : ℝ) t, ∃ d, HasDerivAt E d r ∧ d ≤ E r + C) :
    E t ≤ Real.exp 1 * (E 0 + C) - C := by
  let G := fun r => Real.exp (-r) * (E r + C)
  have hG : ContinuousOn G (Icc 0 t) :=
    continuousOn_id.neg.rexp.mul (hc.add continuousOn_const)
  have hD (r : ℝ) (hr : r ∈ interior (Icc (0 : ℝ) t)) :
      DifferentiableAt ℝ G r ∧ deriv G r ≤ 0 := by
    obtain ⟨d, hd', hle⟩ := hd r (by rwa [interior_Icc] at hr)
    have h : HasDerivAt G _ r := ((hasDerivAt_id' r).neg.exp).mul (hd'.add_const C)
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv]
    simp only [Pi.neg_apply]
    linarith only [mul_nonneg (Real.exp_pos (-r)).le (sub_nonneg.mpr hle)]
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hG
    (fun r hr => (hD r hr).1.differentiableWithinAt) (fun r hr => (hD r hr).2)
  have h := hm (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  simp only [G, Real.exp_zero, inv_one, one_mul, Real.exp_neg] at h
  exact le_sub_iff_add_le.mpr (((inv_mul_le_iff₀ (Real.exp_pos t)).mp h).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) h0))

open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

omit [FiniteDimensional ℝ F] [T2Space N] in
/-- The squared speed of the given smooth path is bounded on the whole unit interval. -/
theorem speed_bound {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      let v := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ r (1 : ℝ)
      h.inner (γ r) v v ≤ C := by
  let V := fun r => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ r (1 : ℝ)
  have hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F).tangent ∞ (velocityLift (I := 𝓘(ℝ, F)) γ) :=
    fun t => (hγ t).velocityLift (by simp)
  have hc := (smooth_pair h (V := V) (W := V) (s := Icc (0 : ℝ) 1) hγ
    hv.contMDiffOn hv.contMDiffOn).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  exact ⟨max 0 C, le_max_left _ _, fun r hr => (hC ⟨r, hr, rfl⟩).trans (le_max_right _ _)⟩

variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Pair the two image velocities before estimating. Only the radial part of Gauss's
lemma is needed. This also works at the zero vector. -/
theorem radial_pair_bound (y : N) (v w : F) :
    let A := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun u : F => expMap h y u) v
    h.inner y w v + h.inner y v w ≤ h.inner y v v + h.inner (expMap h y v) (A w) (A w) := by
  intro A
  have hv : v ∈ expDomain h y := by rw [(exp_data h).1]; trivial
  have hp := metric_inner_self_nonneg h (expMap h y v) (A v - A w)
  simp only [map_sub, sub_apply] at hp
  rw [h.symm _ (A w) (A v)] at hp
  have h₁ : h.inner (expMap h y v) (A v) (A w) = h.inner y v w :=
    gauss_lemma h y (v := v) (w := w) hv
  have h₂ : h.inner (expMap h y v) (A v) (A v) = h.inner y v v :=
    gauss_lemma h y (v := v) (w := v) hv
  rw [h.symm y w v]
  linarith


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- On the interior a continuous lift is smooth. Differentiate its squared radius,
using the actual velocity of the path downstairs. -/
theorem radius_derivative (hk : NonpositiveSectional h) (y : N)
    {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ)
    {k : ℝ → F} {r : ℝ} (hc : ContinuousAt k r)
    (he : (fun s => expMap h y (k s)) =ᶠ[𝓝 r] γ) :
    let v := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ r (1 : ℝ)
    ∃ d, HasDerivAt (fun s => h.inner y (k s) (k s)) d r ∧
      d ≤ h.inner y (k r) (k r) + h.inner (γ r) v v := by
  let p := fun u : F => expMap h y u
  have hi := exp_local h hk y (k r)
  have hpk : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (p ∘ k) r :=
    (hγ r).congr_of_eventuallyEq he
  have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ k r :=
    (hi.contMDiffAt_localInverse.comp r hpk).congr_of_eventuallyEq
      (hi.localInverse_eventuallyEq_left.comp_tendsto hc).symm
  have hd := (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt
  let B : F →L[ℝ] F →L[ℝ] ℝ := h.inner y
  have hd' : HasDerivAt (fun s => B (k s) (k s)) _ r :=
    (B.hasFDerivAt.comp_hasDerivAt r hd).clm_apply hd
  refine ⟨_, hd', (radial_pair_bound h y (k r) (deriv k r)).trans ?_⟩
  let A : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) p (k r)
  have hv : A (deriv k r) = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ r (1 : ℝ) : F) := by
    have hchain := mfderiv_comp r (g := p) (f := k)
      (((exp_data h).2.2 y).mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hchain
    have he' : p ∘ k =ᶠ[𝓝 r] γ := he
    exact DFunLike.congr_fun (hchain.symm.trans (he'.mfderiv_eq
      (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, F)))) (1 : ℝ)
  let G := fun (z : N) (u : F) => h.inner z u u
  exact le_of_eq (congrArg (h.inner y (k r) (k r) + ·) (congrArg₂ G he.eq_of_nhds hv))


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Lift every smooth path on [0,1] from any chosen initial vector. -/
theorem exp_lifts (hk : NonpositiveSectional h) (y : N)
    {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ)
    (x : F) (hx : expMap h y x = γ 0) :
    ∃ k : unitInterval → F, Continuous k ∧ k 0 = x ∧ ∀ t, expMap h y (k t) = γ t := by
  let _ : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain ⟨C, hC, hspeed⟩ := speed_bound h hγ
  let R := Real.exp 1 * (h.inner y x x + C) - C
  let c := metricCoerciveConst h y
  suffices LiftsTo (fun u : F => expMap h y u) γ x 1 by
    obtain ⟨k, h0, hc, he⟩ := this
    exact ⟨fun t => k t, hc.comp_continuous continuous_subtype_val (fun t => t.2),
      h0, fun t => he t.2⟩
  apply lift_of_compact (exp_local h hk y).isLocalHomeomorph hγ.continuous hx
    (isCompact_closedBall (0 : F) (Real.sqrt (R / c)))
  intro t ht k h0 hc he
  have hR : h.inner y (k t) (k t) ≤ R := by
    let B : F →L[ℝ] F →L[ℝ] ℝ := h.inner y
    have hbc : ContinuousOn (fun s => B (k s) (k s)) (Icc 0 t) :=
      (B.continuous.comp_continuousOn hc).clm_apply hc
    have hi : 0 ≤ B (k 0) (k 0) + C := add_nonneg (metric_inner_self_nonneg h _ _) hC
    have hd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) t) :
        ∃ d, HasDerivAt (fun s => B (k s) (k s)) d r ∧ d ≤ B (k r) (k r) + C := by
      have hn := Icc_mem_nhds hr.1 hr.2
      obtain ⟨d, hd, hle⟩ := radius_derivative h hk y hγ (hc.continuousAt hn)
        (he.eventuallyEq_of_mem hn)
      exact ⟨d, hd, hle.trans (add_le_add le_rfl (hspeed r ⟨hr.1.le, hr.2.le.trans ht.2⟩))⟩
    have H := escape_bound ht hbc hi hd
    rw [h0] at H
    exact H
  rw [Metric.mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (show 0 < c from metricCoerciveConst_pos h y), mul_comm]
  exact (metricCoerciveConst_le h y (k t)).trans hR

end RicciFlow.HarmonicMaps

end

/-! # Cartan–Hadamard covering on a compact nonpositively curved target -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Use a short logarithm at each center to supply a continuous family of radial paths.
Lift them with respect to the exponential at the original footpoint. -/
theorem exp_covering (hk : NonpositiveSectional h) (y : N) :
    IsCoveringMap (expMap h y) := by
  change IsCoveringMap (fun v : F => expMap h y v)
  intro z
  obtain ⟨e, he, hpe⟩ := (exp_local h hk z).isLocalHomeomorph (0 : F)
  have hz : z ∈ e.target := by
    have h0 : e 0 = z := by rw [← hpe]; exact expMap_zero h z
    exact h0 ▸ e.map_source he
  let w := fun a : e.target => e.symm a
  have hw : Continuous w := continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm
  let H := fun a : unitInterval × e.target => expMap h z ((a.1 : ℝ) • w a.2)
  have hc : Continuous H := ((exp_data h).2.2 z).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).smul (hw.comp continuous_snd))
  have h0 (a : e.target) : H (0, a) = z := by
    change expMap h z ((0 : ℝ) • w a) = z
    rw [zero_smul]
    exact expMap_zero h z
  have h1 (a : e.target) : H (1, a) = a.1 := by
    change expMap h z ((1 : ℝ) • w a) = a.1
    rw [one_smul]
    exact (congrFun hpe (w a)).trans (e.right_inv a.2)
  apply sheets_of_lifts (exp_local h hk y).isLocalHomeomorph hz e.open_target hc h0 h1
  · intro a x hx
    have hs : ContDiff ℝ ∞ (fun t : ℝ => t • w a) := contDiff_id.smul contDiff_const
    exact exp_lifts h hk y (((exp_data h).2.2 z).comp hs.contMDiff) x (hx.trans (h0 a).symm)
  · intro a x hx
    have hs : ContDiff ℝ ∞ (fun t : ℝ => (1 - t) • w a) :=
      (contDiff_const.sub contDiff_id).smul contDiff_const
    apply exp_lifts h hk y (((exp_data h).2.2 z).comp hs.contMDiff) x
    simp only [Function.comp_apply, sub_zero]
    exact hx.trans (h1 a).symm

/-- Both exponential properties used to compare maps are now conclusions. -/
theorem endpoint_cover (hk : NonpositiveSectional h) : EndpointCover h := by
  exact ⟨exp_covering h hk, endpoint_local h hk⟩

end RicciFlow.HarmonicMaps

end

/-! # Nonpositive curvature and the remaining heat hypotheses -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [CompactSpace N] [Nonempty N]

variable [NeZero (Module.finrank ℝ F)]

omit [Nonempty N] in
/-- Unconditional smooth comparison on closed manifolds in the dimensions under study. -/
theorem smooth_minimum (hk : NonpositiveSectional h) {u v : C(M, N)}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) (ht : ∀ x, mapTension g h u x = 0)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (huv : u.Homotopic v) :
    mapEnergy g h u ≤ mapEnergy g h v := by
  exact harmonic_minimum g h hk (endpoint_cover h hk) hu ht hv huv

/-- The long-time argument now needs only the heat and regularity data. -/
theorem exists_minimizer_of_heat (f₀ : C(M, N)) (hk : NonpositiveSectional h)
    (flow : ∀ f : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f →
      ∃ P : HeatPath g h f, P.toFlow.RegularAfterWait) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v := by
  exact exists_minimizer_of_heat_and_cover g h f₀ hk (endpoint_cover h hk) flow

end RicciFlow.HarmonicMaps

end

/-! # What happens to a differential when we leave the Euclidean tube? -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.CheegerGromovCompactness

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
/-- The zeroth and first orders together give convergence in the tangent bundle. -/
theorem tangent_limit {U : Set A} (ho : IsOpen U) {f : ℕ → A → B} {v : A → B}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U) (hv : ContDiffOn ℝ ∞ v U)
    (hl : MapCInfConvergenceOnCompacts U f v)
    (p : TangentBundle 𝓘(ℝ, A) A) (hp : p.1 ∈ U) :
    Tendsto (fun j => tangentMap 𝓘(ℝ, A) 𝓘(ℝ, B) (f j) p)
      atTop (𝓝 (tangentMap 𝓘(ℝ, A) 𝓘(ℝ, B) v p)) := by
  have hs := singleton_subset_iff.mpr hp
  have h0 := (tendstoUniformlyOn_of_cPConvergence
    (hl {p.1} isCompact_singleton hs 0)).tendsto_at (mem_singleton p.1)
  have h1 := (hl.tendstoUniformlyOn_iteratedFDeriv ho isCompact_singleton hs hf hv 1).tendsto_at
    (mem_singleton p.1)
  have he : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => A) B =>
    L (fun _ => (p.2 : A))) := continuous_eval_const _
  have hd := (he.tendsto _).comp h1
  let w : Fin 1 → A := fun _ => p.2
  change Tendsto (fun j => iteratedFDeriv ℝ 1 (f j) p.1 w)
    atTop (𝓝 (iteratedFDeriv ℝ 1 v p.1 w)) at hd
  simp only [iteratedFDeriv_one_apply] at hd
  have ht := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, B)).symm.continuous.tendsto _).comp
    (h0.prodMk_nhds hd)
  simp only [tangentMap, mfderiv_eq_fderiv]
  exact ht

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ F] [T2Space N] in
/-- Restrict to the open tube. A retraction need not be continuous outside it. -/
theorem tangent_continuous_on {V : Set B} (ho : IsOpen V) {r : B → N}
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V)
    (p : TangentBundle 𝓘(ℝ, B) B) (hp : p.1 ∈ V) :
    ContinuousAt (tangentMap 𝓘(ℝ, B) 𝓘(ℝ, F) r) p := by
  have hu := ho.uniqueMDiffOn (I := 𝓘(ℝ, B))
  have hc := hr.continuousOn_tangentMapWithin (by simp) hu
  have hn := (ho.preimage (FiberBundle.continuous_proj B (TangentSpace 𝓘(ℝ, B)))).mem_nhds
    (show p ∈ (fun z : TangentBundle 𝓘(ℝ, B) B => z.1) ⁻¹' V from hp)
  apply (hc.continuousAt hn).congr
  filter_upwards [hn] with q hq
  exact tangentMapWithin_eq_tangentMap (hu q.1 hq)
    ((hr.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ F] [T2Space N] in
/-- The metric square is one continuous function on the total space. -/
theorem square_continuous :
    Continuous (fun p : TangentBundle 𝓘(ℝ, F) N => h.inner p.1 p.2 p.2) := by
  have hp : ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, F) ∞
      (fun p : TangentBundle 𝓘(ℝ, F) N => p.1) :=
    contMDiff_proj (TangentSpace 𝓘(ℝ, F))
  exact (contMDiffOn_univ.mp (smooth_pair h (V := fun p => p.2) (W := fun p => p.2)
    hp contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn)).continuous


variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space N] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
/-- Differentiate through both fixed maps, retaining the moving footpoint. -/
theorem retract_tangent_limit {U : Set A} (ho : IsOpen U) {V : Set B} (hv : IsOpen V)
    {a : M → A} (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ a) (hu : range a ⊆ U)
    {r : B → N} (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V)
    {f : ℕ → A → B} {v : A → B} (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U)
    (hs : ContDiffOn ℝ ∞ v U) (hl : MapCInfConvergenceOnCompacts U f v)
    (hm : ∀ j x, f j (a x) ∈ V) (hn : ∀ x, v (a x) ∈ V)
    (p : TangentBundle 𝓘(ℝ, E) M) :
    Tendsto (fun j => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (r ∘ f j ∘ a) p)
      atTop (𝓝 (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (r ∘ v ∘ a) p)) := by
  let q := tangentMap 𝓘(ℝ, E) 𝓘(ℝ, A) a p
  have hp : q.1 ∈ U := hu (mem_range_self _)
  have eq (b : A → B) (hb : ContDiffOn ℝ ∞ b U) (hm' : b (a p.1) ∈ V) :
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (r ∘ b ∘ a) p =
        tangentMap 𝓘(ℝ, B) 𝓘(ℝ, F) r (tangentMap 𝓘(ℝ, A) 𝓘(ℝ, B) b q) := by
    have db : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, B) b (a p.1) :=
      ((contMDiffOn_iff_contDiffOn.mpr hb).contMDiffAt
        (ho.mem_nhds (hu (mem_range_self p.1)))).mdifferentiableAt (by simp)
    have dr := (hr.contMDiffAt (hv.mem_nhds hm')).mdifferentiableAt (by simp)
    have da := ha.mdifferentiable (by simp) p.1
    rw [tangentMap_comp_at p dr (db.comp p.1 da), tangentMap_comp_at p db da]
  simp_rw [fun j => eq (f j) (hf j) (hm j p.1), eq v hs (hn p.1)]
  exact (tangent_continuous_on hv hr _ (hn p.1)).tendsto.comp (tangent_limit ho hf hs hl q hp)

omit [FiniteDimensional ℝ F] [T2Space N] in
/-- Evaluate the converging differentials on one fixed orthonormal basis at x. -/
theorem density_limit {u : ℕ → M → N} {v : M → N}
    (hl : ∀ p : TangentBundle 𝓘(ℝ, E) M, Tendsto
      (fun j => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (u j) p)
        atTop (𝓝 (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) v p))) (x : M) :
    Tendsto (fun j => mapDensity g h (u j) x) atTop (𝓝 (mapDensity g h v x)) := by
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  exact ((square_continuous h).tendsto _).comp (hl ⟨x, smoothOrthoFrame g x i x⟩)

end RicciFlow.HarmonicMaps

end

/-! # Compactness of slices with spatial derivative bounds -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [CompactSpace N] [Nonempty N]

local instance tubeMeasurable : MeasurableSpace M := borel M
local instance tubeBorel : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ F] [CompactSpace N] [Nonempty N] [T2Space N] in
/-- The earlier scalar heat bound serves again, this time as a dominator. -/
theorem energy_limit {u : ℕ → C(M, N)} {v : C(M, N)}
    (hs : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u j))
    {C : ℝ} (hb : ∀ j x, mapDensity g h (u j) x ≤ C)
    (hl : ∀ p : TangentBundle 𝓘(ℝ, E) M, Tendsto
      (fun j => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (u j) p)
        atTop (𝓝 (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) v p))) :
    Tendsto (fun j => mapEnergy g h (u j)) atTop (𝓝 (mapEnergy g h v)) := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · exact fun j => (density_continuous g h ((hs j).of_le (by simp))).aestronglyMeasurable
  · exact integrable_const C
  · intro j
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mapDensity_nonneg g h (u j) x)]
      exact hb j x
  · exact Eventually.of_forall (density_limit h g hl)

/-- Only spatial derivatives are requested, tested in fixed smooth Euclidean
parametrizations. There is no convergence, time derivative or tension in this condition. -/
def SpatialBounds (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E M] [ChartedSpace F N]
    (u : ℕ → C(M, N)) : Prop :=
  ∀ (m n : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) (_ : IsOpen U)
    (b : EuclideanSpace ℝ (Fin m) → M) (e : N → EuclideanSpace ℝ (Fin n)),
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ b U →
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e →
    ∀ (r : ℕ) (K : Set (EuclideanSpace ℝ (Fin m))), IsCompact K → K ⊆ U →
      ∃ D : ℝ, ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ r (e ∘ u j ∘ b) x‖ ≤ D

/-- Smooth compactness in two Euclidean tubes. The limit stays on the embedded
target since that image is closed. A straight segment in the tube keeps the class. -/
theorem compact_slices [Nonempty M] (f₀ : C(M, N)) (u : ℕ → C(M, N))
    (hs : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u j)) (hh : ∀ j, f₀.Homotopic (u j))
    {C : ℝ} (hb : ∀ j x, mapDensity g h (u j) x ≤ C) (hj : SpatialBounds E F u) :
    ∃ (σ : ℕ → ℕ) (v : C(M, N)), StrictMono σ ∧ f₀.Homotopic v ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧
      Tendsto (fun j => mapEnergy g h (u (σ j))) atTop (𝓝 (mapEnergy g h v)) := by
  obtain ⟨m, a, b, U, ha, _, _, ho, hu, hbs, hba⟩ :=
    exists_compact_embedding_and_retraction (E := E) (M := M)
  obtain ⟨n, e, r, V, he, _, _, hv, hV, hr, hre⟩ :=
    exists_compact_embedding_and_retraction (E := F) (M := N)
  let G := fun j => e ∘ u j ∘ b
  have hg (j : ℕ) : ContDiffOn ℝ ∞ (G j) U :=
    contMDiffOn_iff_contDiffOn.mp ((he.comp (hs j)).comp_contMDiffOn hbs)
  obtain ⟨σ, L, hσ, hL, hc⟩ := exists_cInf_subseq_on ho G hg (hj m n U ho b e hbs he)
  have ht := tendstoUniformlyOn_of_cPConvergence
    (hc (range a) (isCompact_range ha.continuous) hu 0)
  have hi (j : ℕ) (x : M) : G j (a x) = e (u j x) := by simp only [G, Function.comp_apply, hba]
  have hK := isCompact_range he.continuous
  have hm (x : M) : L (a x) ∈ V := by
    apply hV
    apply hK.isClosed.mem_of_tendsto (ht.tendsto_at (mem_range_self x))
    exact Eventually.of_forall fun j => ⟨u (σ j) x, (hi _ _).symm⟩
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (L ∘ a) :=
    fun x => ((contMDiffOn_iff_contDiffOn.mpr hL).contMDiffAt
      (ho.mem_nhds (hu (mem_range_self x)))).comp x (ha x)
  have hs' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (r ∘ L ∘ a) :=
    fun x => (hr.contMDiffAt (hv.mem_nhds (hm x))).comp x (hw x)
  let v : C(M, N) := ⟨r ∘ L ∘ a, hs'.continuous⟩
  refine ⟨σ, v, hσ, ?_, hs', energy_limit g h (fun j => hs (σ j)) (fun j => hb (σ j)) ?_⟩
  · obtain ⟨δ, hd, hsub⟩ := hK.exists_thickening_subset_open hv hV
    obtain ⟨j, hnear⟩ := (Metric.tendstoUniformlyOn_iff.mp ht δ hd).exists
    apply (hh (σ j)).trans
    apply homotopic_of_tube he.continuous hr.continuousOn hre hd hsub _ v (L ∘ a)
      hw.continuous (fun _ => rfl)
    intro x
    rw [← hi]
    exact hnear _ (mem_range_self x)
  · intro p
    have hz := retract_tangent_limit ho hv ha hu hr (fun j => hg (σ j)) hL hc
      (fun j x => by rw [hi]; exact hV (mem_range_self _)) hm p
    have eq (j : ℕ) : r ∘ G (σ j) ∘ a = (u (σ j) : M → N) := by
      funext x
      simp only [Function.comp_apply, hi, hre]
    simp_rw [eq] at hz
    exact hz

end RicciFlow.HarmonicMaps

end

/-! # A fixed-time route to Eells–Sampson -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [CompactSpace N] [Nonempty N]

open DifferentialGeometry.Integral.Measure

omit [CompactSpace N] [Nonempty N] in
/-- All paths with a common trace constant and bounded initial energy enjoy the
same pointwise bound, however large their initial maximum densities. -/
theorem family_bound (K D : ℝ) :
    ∃ C : ℝ, ∀ {f : C(M, N)} (P : HeatPath g h f), P.K = K → mapEnergy g h f ≤ D →
      ∀ t > 1, ∀ x, P.e t x ≤ C := by
  obtain ⟨B, hB, hw⟩ := scalar_windows g
  refine ⟨Real.exp (2 * K) * (B * D), ?_⟩
  intro f P he hd t ht x
  let U := P.toFlow
  have ha := sub_pos.mpr ht
  have win := U.life.traces (t - 1) ha 1 zero_le_one (U.life.reaches _)
  have hc := one_unit_bound g (hw _ _ win)
    (by simpa only [add_zero] using U.density_nonneg (t - 1) ha.le) x
  simp only [sub_add_cancel, add_zero] at hc
  rw [← he]
  refine hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hB)
    (Real.exp_pos _).le)
  have hle := energy_antitone U.total_continuous U.total_derivative U.dissipation_nonneg
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha.le) ha.le
  rw [U.total_eq_energy 0 le_rfl, U.initial] at hle
  exact hle.trans hd

/-- Interior regularization to be supplied by the nonlinear equation. Only one
positive-time slice per solution is involved. -/
def SpatialSmoothing : Prop :=
  ∀ (C : ℝ) (f : ℕ → C(M, N)) (P : ∀ j, HeatPath g h (f j)),
    (∀ j, ∀ t ∈ Icc (2 : ℝ) 3, ∀ x, (P j).e t x ≤ C) →
    SpatialBounds E F (fun j => (P j).u 3)

/-- An infimum over C¹ maps. Heat for three units standardizes the derivative bounds
without increasing any of the energies. -/
theorem attain_energy [Nonempty M] (f₀ : C(M, N)) (K : ℝ)
    (flow : ∀ f : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f →
      ∃ P : HeatPath g h f, P.K = K) (reg : SpatialSmoothing g h) :
    ∃ v : C(M, N), f₀.Homotopic v ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧
      ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f₀.Homotopic w →
        mapEnergy g h v ≤ mapEnergy g h w := by
  let S := {d : ℝ | ∃ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w ∧
    f₀.Homotopic w ∧ mapEnergy g h w = d}
  obtain ⟨w, hs, hh⟩ := exists_smooth_representative (E := E) (F := F) f₀
  have hS : S.Nonempty := ⟨_, w, hs.of_le (by simp), hh, rfl⟩
  have hB : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, _, rfl⟩
    exact integral_nonneg (mapDensity_nonneg g h v)
  obtain ⟨d, hd, hlim, hdS⟩ := exists_seq_tendsto_sInf hS hB
  choose f hf hclass he using hdS
  choose P hP using fun j => flow (f j) (hf j)
  obtain ⟨C, hc⟩ := family_bound g h K (d 0)
  have hbd (j : ℕ) (t : ℝ) (ht : t ∈ Icc (2 : ℝ) 3) (x : M) : (P j).e t x ≤ C :=
    hc (P j) (hP j) ((he j).le.trans (hd (Nat.zero_le j))) t (by linarith [ht.1]) x
  let u := fun j => (P j).u 3
  have ht : (0 : ℝ) < 3 := by norm_num
  have hu (j : ℕ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u j) :=
    (P j).toFlow.smooth _ ht ((P j).life.reaches 3)
  have hb (j : ℕ) (x : M) : mapDensity g h (u j) x ≤ C := by
    rw [show u j = (P j).u 3 from rfl, ← (P j).density 3 ht.le ((P j).life.reaches _) x]
    exact hbd j 3 ⟨by norm_num, le_rfl⟩ x
  obtain ⟨σ, v, hσ, hv, hvs, hE⟩ := compact_slices g h f₀ u hu
    (fun j => (hclass j).trans ((P j).toFlow.slice_homotopic 3)) hb (reg C f P hbd)
  have hle (j : ℕ) : mapEnergy g h (u j) ≤ d j := by
    let U := (P j).toFlow
    have H := energy_antitone U.total_continuous U.total_derivative U.dissipation_nonneg
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le
    rw [U.total_eq_energy _ ht.le, U.total_eq_energy 0 le_rfl, U.initial, he j] at H
    exact H
  have hn : mapEnergy g h v ≤ sInf S :=
    le_of_tendsto_of_tendsto hE (hlim.comp hσ.tendsto_atTop)
      (Eventually.of_forall fun j => hle (σ j))
  exact ⟨v, hv, hvs, fun z hz h₀ => hn.trans (csInf_le hB ⟨z, hz, h₀, rfl⟩)⟩


omit [CompactSpace N] [Nonempty N] in
/-- A heat path from a minimizer has a harmonic time-one slice. Stationarity of
the total at an interior time suffices. -/
theorem harmonic_slice {v : C(M, N)} (P : HeatPath g h v)
    (hm : ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → v.Homotopic w →
      mapEnergy g h v ≤ mapEnergy g h w) :
    ∀ x, mapTension g h (P.u 1) x = 0 := by
  let U := P.toFlow
  have hmin : IsLocalMin U.total 1 := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    change U.total 1 ≤ U.total t
    rw [U.total_eq_energy 1 zero_le_one, U.total_eq_energy t (le_of_lt ht)]
    exact U.smooth_slice_le.trans (hm _ ((U.smooth t ht (U.life.reaches t)).of_le (by simp))
      (U.slice_homotopic t))
  have hd : U.dissipation 1 = 0 := neg_eq_zero.mp
    ((U.total_derivative 1 zero_lt_one).deriv.symm.trans hmin.deriv_eq_zero)
  have he : ⇑(U.q 1) = tensionSquared g h (P.u 1) :=
    funext (U.square 1 zero_lt_one (U.life.reaches 1))
  apply tension_zero_of_integral g h _ (by rw [← he]; exact (U.q 1).continuous)
  rw [← he]
  exact hd

/-- No convergence or identification of tensions is assumed. The curvature signs
enter through the Bochner windows in the heat input. -/
theorem exists_minimizer_of_spatial_bounds (f₀ : C(M, N)) (K : ℝ)
    (flow : ∀ f : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f →
      ∃ P : HeatPath g h f, P.K = K) (reg : SpatialSmoothing g h) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    let y := Classical.arbitrary N
    have he : f₀ = ContinuousMap.const M y := by ext x; exact isEmptyElim x
    obtain ⟨u, hu, hs, hτ, hmin⟩ := null_class_minimizer g h f₀ y
      (by rw [he])
    exact ⟨u, hu, hs, hτ, fun v hv _ => hmin v hv⟩
  | inr hM =>
    obtain ⟨v, hv, hs, hmin⟩ := attain_energy g h f₀ K flow reg
    obtain ⟨P, _⟩ := flow v (hs.of_le (by simp))
    exact ⟨P.u 1, hv.trans (P.toFlow.slice_homotopic 1),
      P.toFlow.smooth 1 zero_lt_one (P.life.reaches 1),
      harmonic_slice g h P (fun w hw h' => hmin w hw (hv.trans h')),
      fun w hw h' => P.toFlow.smooth_slice_le.trans (hmin w hw h')⟩

end RicciFlow.HarmonicMaps

end

/-! # What a short classical solution supplies -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- A classical solution on the interior with jointly continuous spatial differential
up to the ends. The values of the family off the closed interval are immaterial. -/
structure HeatArc (f : C(M, N)) (b : ℝ) where
  u : ℝ → C(M, N)
  initial : u 0 = f
  joint : ContinuousOn (fun z : ℝ × M => u z.1 z.2) (Icc 0 b ×ˢ univ)
  spatial : ContinuousOn (fun z : ℝ × TangentBundle 𝓘(ℝ, E) M =>
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (u z.1) z.2) (Icc 0 b ×ˢ univ)
  regular : ∀ p : ℝ × M, p.1 ∈ Ioo 0 b →
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun z : ℝ × M => u z.1 z.2) p
  equation : ∀ t ∈ Ioo 0 b, ∀ x,
    mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => u s x) t (1 : ℝ) = mapTension g h (u t) x

variable {g h} {f : C(M, N)} {b : ℝ} (P : HeatArc g h f b)

omit [CompactSpace M] in
/-- Take the trace in a single frame over a neighborhood, including at time zero. -/
theorem HeatArc.density_cont :
    ContinuousOn (fun z : ℝ × M => mapDensity g h (P.u z.1) z.2) (Icc 0 b ×ˢ univ) := by
  intro p hp
  let α := p.2
  let W := fun (i : Fin (Module.finrank ℝ E)) (z : ℝ × M) =>
    tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (P.u z.1) (TotalSpace.mk' E z.2 (smoothOrthoFrame g α i z.2))
  have hw (i) : ContinuousOn (W i) (Icc 0 b ×ˢ univ) :=
    P.spatial.comp (continuous_fst.prodMk
      ((smoothOrthoFrame_smooth g α i).continuous.comp continuous_snd)).continuousOn
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have hs : ContinuousOn (fun z : ℝ × M =>
      (∑ i, h.inner (W i z).1 (W i z).2 (W i z).2) / 2) (Icc 0 b ×ˢ univ) :=
    (continuousOn_finsetSum _ fun i _ => (square_continuous h).comp_continuousOn (hw i)).div_const _
  apply (hs p hp).congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto p)
    (smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓘(ℝ, E)) α))] with z hz
  exact density_frame g h (P.u z.1) z.2 _ (smoothOrthoFrame_orthonormal g α hz)


local instance arcMeasurable : MeasurableSpace M := borel M
local instance arcBorel : BorelSpace M := ⟨rfl⟩

theorem HeatArc.energy_cont :
    ContinuousOn (fun t => mapEnergy g h (P.u t)) (Icc 0 b) := by
  let i : Icc 0 b × M → ℝ × M := fun z => (z.1.val, z.2)
  have hi : Continuous i := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hm (z) : i z ∈ Icc 0 b ×ˢ (univ : Set M) := ⟨z.1.property, mem_univ _⟩
  let A : C(Icc 0 b × M, ℝ) := ⟨_, P.density_cont.comp_continuous hi hm⟩
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact continuousOn_iff_continuous_domRestrict.mpr
    ((integrateDensity (riemannianVolumeMeasure 𝓘(ℝ, E) M g)).continuous.comp A.curry.continuous)

omit [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem HeatArc.same_class (t : ℝ) (ht : t ∈ Icc 0 b) : f.Homotopic (P.u t) := by
  refine ⟨{ toContinuousMap := ⟨fun z => P.u ((z.1 : ℝ) * t) z.2, ?_⟩
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · exact P.joint.comp_continuous (((continuous_subtype_val.comp continuous_fst).mul
      continuous_const).prodMk continuous_snd) fun z =>
        ⟨⟨mul_nonneg z.1.property.1 ht.1,
          (mul_le_of_le_one_left ht.1 z.1.property.2).trans ht.2⟩, mem_univ _⟩
  · intro x
    simp [P.initial]
  · intro x
    simp

omit [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
/-- A smooth cutoff lets a local computation use the entire parameter line. -/
theorem HeatArc.around (t : ℝ) (ht : t ∈ Ioo 0 b) :
    ∃ U : ℝ → M → N,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U) ∧
        ∀ᶠ s in 𝓝 t, (P.u s : M → N) = U (s - t) := by
  obtain ⟨φ, hφ, he, hr⟩ := exists_contDiff_eventuallyEq_id_range_subset (Ioo_mem_nhds ht.1 ht.2)
  refine ⟨fun a => P.u (φ (a + t)), ?_, ?_⟩
  · have hψ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun a => φ (a + t)) :=
      contMDiff_iff_contDiff.mpr (hφ.comp (contDiff_id.add contDiff_const))
    intro p
    exact (P.regular (φ (p.1 + t), p.2) (hr (mem_range_self _))).comp p
      ((hψ.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  · filter_upwards [he] with s hs
    simp only [sub_add_cancel, hs, id_eq]

omit [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
/-- Smoothness at one time, with the velocity identified by the equation. -/
theorem HeatArc.interior_data (t : ℝ) (ht : t ∈ Ioo 0 b) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (P.u t) ∧
    (∀ x, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, F) (fun s => P.u s x) t) ∧
    Continuous (tensionSquared g h (P.u t)) := by
  obtain ⟨U, hu, he⟩ := P.around t ht
  have h0 : (P.u t : M → N) = U 0 := by simpa using he.self_of_nhds
  have hx (x : M) := velocity_shift (u := fun s => P.u s x) (c := fun a => U a x) t
    (hu.comp (contMDiff_id.prodMk contMDiff_const)) (he.mono fun s hs => congrFun hs x)
  refine ⟨by rw [h0]; exact variation_slice hu 0, fun x => (hx x).1, ?_⟩
  let W := fun x => mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ)
  have hW : ∀ x, (mapTension g h (U 0) x : F) = (W x : F) := by
    intro x
    have hh := (hx x).2
    rw [P.equation t ht, h0] at hh
    exact hh
  rw [h0]
  have hw := velocity_smooth hu 0
  have ha := contMDiffOn_univ.mp (smooth_pair h (V := W) (W := W)
    (variation_slice hu 0) hw.contMDiffOn hw.contMDiffOn)
  apply ha.continuous.congr
  intro x
  unfold tensionSquared
  have hh : mapTension g h (U 0) x = W x := hW x
  rw [hh]



/-- The energy loss is computed wholly inside the arc. -/
theorem HeatArc.energy_rate (t : ℝ) (ht : t ∈ Ioo 0 b) :
    HasDerivAt (fun s => mapEnergy g h (P.u s))
      (-(∫ x, tensionSquared g h (P.u t) x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g))) t := by
  obtain ⟨U, hu, he⟩ := P.around t ht
  have h0 : (P.u t : M → N) = U 0 := by simpa using he.self_of_nhds
  let e : ℝ → C(M, ℝ) := fun a => ⟨_, density_continuous g h
    ((variation_slice hu a).of_le (by simp))⟩
  obtain ⟨d, hd, hx⟩ := smooth_uniform_derivative (e := e) (joint_density g h hu) 0
  obtain ⟨Z, hz⟩ := first_variation g h hu
  let q : C(M, ℝ) := ⟨_, (P.interior_data t ht).2.2⟩
  have heq (x : M) : d x + q x = divergenceG g Z x := by
    have hw := (velocity_shift (u := fun s => P.u s x) (c := fun a => U a x) t
      (hu.comp (contMDiff_id.prodMk contMDiff_const)) (he.mono fun s hs => congrFun hs x)).2
    rw [P.equation t ht x, h0] at hw
    have hτ : mapTension g h (U 0) x =
        mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ) := hw
    change d x + tensionSquared g h (P.u t) x = _
    rw [(hx x).unique (density_derivative g h hu x), h0, tensionSquared]
    simpa only [← hτ] using hz x
  have hD := derivative_from_divergence g Z hd heq
  have hD' := hD
  rw [← sub_self t] at hD'
  apply (HasDerivAt.comp_sub_const t t hD').congr_of_eventuallyEq
  filter_upwards [he] with s hs
  rw [hs]
  rfl

/-- Continuity carries the interior inequality back to the initial map. -/
theorem HeatArc.energy_le (t : ℝ) (ht : t ∈ Icc 0 b) :
    mapEnergy g h (P.u t) ≤ mapEnergy g h f := by
  have ha : AntitoneOn (fun s => mapEnergy g h (P.u s)) (Icc 0 b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => -(∫ x, tensionSquared g h (P.u s) x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)))
      (convex_Icc _ _) P.energy_cont
    · rw [interior_Icc]
      exact fun s hs => (P.energy_rate s hs).hasDerivWithinAt
    · exact fun s _ => neg_nonpos.mpr (integral_nonneg (tensionSquared_nonneg g h (P.u s)))
  simpa only [P.initial] using ha (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1

/-- Starting at a class minimum, every interior slice is harmonic. -/
theorem HeatArc.harmonic_inside (t : ℝ) (ht : t ∈ Ioo 0 b)
    (hm : ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
      mapEnergy g h f ≤ mapEnergy g h w) :
    ∀ x, mapTension g h (P.u t) x = 0 := by
  have hmin : IsLocalMin (fun s => mapEnergy g h (P.u s)) t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (P.energy_le t (Ioo_subset_Icc_self ht)).trans
      (hm _ ((P.interior_data s hs).1.of_le (by simp)) (P.same_class s (Ioo_subset_Icc_self hs)))
  exact tension_zero_of_integral g h _ (P.interior_data t ht).2.2
    (neg_eq_zero.mp ((P.energy_rate t ht).deriv.symm.trans hmin.deriv_eq_zero))

end RicciFlow.HarmonicMaps

end

/-! # The spatial Bochner identity and its curvature terms -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- Polarization of the accelerations of images of geodesics. -/
def mixedAcceleration (u : M → N) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, F) (u x) :=
  (2 : ℝ)⁻¹ • (imageAcceleration g h u x (v + w) - imageAcceleration g h u x v -
    imageAcceleration g h u x w)

/-- A vector in the source tangent space for each target direction. -/
def adjointVector (u : M → N) (x : M) (a : TangentSpace 𝓘(ℝ, F) (u x)) :
    TangentSpace 𝓘(ℝ, E) x :=
  ∑ i, let v := smoothOrthoFrame g x i x
       h.inner (u x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x v) a • v

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- Sum by rows or by columns of the matrix of the differential. -/
theorem adjoint_trace (u : M → N) (x : M) {n : ℕ}
    (B : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, F) (u x)))
    (hb : ∀ i j, h.inner (u x) (B i) (B j) = if i = j then 1 else 0) :
    (∑ a, g.inner x (adjointVector g h u x (B a)) (adjointVector g h u x (B a))) =
      2 * mapDensity g h u x := by
  let V := fun i => smoothOrthoFrame g x i x
  let W := fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x (V i)
  calc
    _ = ∑ a, ∑ i, h.inner (u x) (W i) (B a) ^ 2 :=
      Finset.sum_congr rfl fun a _ => inner_sum_orthonormal g x V
        (smoothOrthoFrame_orthonormal_at_center g x) (fun i => h.inner (u x) (W i) (B a))
    _ = ∑ i, h.inner (u x) (W i) (W i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ =>
        (inner_self_eq_sum_sq_of_orthonormalBasis h (u x) B hb (W i)).symm
    _ = _ := by unfold mapDensity; exact (mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)).symm

/-- A purely spatial formula. Z is the metric dual of the one-form pairing the
tension with the differential. No heat evolution occurs in this statement. -/
def SpatialBochner : Prop :=
  ∀ (u : M → N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u →
  ∀ Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯,
    (∀ x v, g.inner x (Z x) v = h.inner (u x) (mapTension g h u x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x v)) →
  ∀ (x : M) (n : ℕ) (B : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, F) (u x))),
    (∀ i j, h.inner (u x) (B i) (B j) = if i = j then 1 else 0) →
    let V := fun i => smoothOrthoFrame g x i x
    let W := fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x (V i)
    let A := fun i j => mixedAcceleration g h u x (V i) (V j)
    let Y := fun a => adjointVector g h u x (B a)
    laplacianAt (stationaryMetricFamily g) 0 (mapDensity g h u) x =
      divergenceG g Z x - tensionSquared g h u x +
      (∑ i, ∑ j, h.inner (u x) (A i j) (A i j)) +
      (∑ a, ricciTensor g x (Y a) (Y a)) -
      ∑ i, ∑ j, h.inner (u x) (W i) (riemannOp (LeviCivita h) (u x) (W i) (W j) (W j))


/-- The lower Ricci bound is chosen once, before choosing a map or a solution. -/
theorem spatial_estimate (hk : NonpositiveSectional h) (hb : SpatialBochner g h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : M → N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u →
      ∀ Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯,
        (∀ x v, g.inner x (Z x) v = h.inner (u x) (mapTension g h u x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x v)) →
        ∀ x, divergenceG g Z x - tensionSquared g h u x ≤
          laplacianAt (stationaryMetricFamily g) 0 (mapDensity g h u) x +
          2 * K * mapDensity g h u x := by
  obtain ⟨K, hK, hr⟩ := exists_ricci_bound g
  refine ⟨K, hK, fun u hu Z hz x => ?_⟩
  obtain ⟨B, hB⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis h (u x)
  let V := fun i => smoothOrthoFrame g x i x
  let W := fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x (V i)
  let A := fun i j => mixedAcceleration g h u x (V i) (V j)
  let Y := fun a => adjointVector g h u x (B a)
  have hR : -K * (2 * mapDensity g h u x) ≤ ∑ a, ricciTensor g x (Y a) (Y a) := by
    rw [← adjoint_trace g h u x B hB, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    rw [neg_mul]
    exact (abs_le.mp (hr x (Y a))).1
  have hA : 0 ≤ ∑ i, ∑ j, h.inner (u x) (A i j) (A i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => metric_inner_self_nonneg h _ _
  have hQ : (∑ i, ∑ j,
      h.inner (u x) (W i) (riemannOp (LeviCivita h) (u x) (W i) (W j) (W j))) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => curvature_pair_nonpos h hk _ _ _
  rw [hb u hu Z hz x _ B hB]
  change _ ≤ _ - _ + (∑ i, ∑ j, h.inner (u x) (A i j) (A i j)) +
    (∑ a, ricciTensor g x (Y a) (Y a)) -
    (∑ i, ∑ j, h.inner (u x) (W i) (riemannOp (LeviCivita h) (u x) (W i) (W j) (W j))) + _
  linarith only [hR, hA, hQ]

end RicciFlow.HarmonicMaps

end

/-! # Scalar subsolutions on every shorter interval -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Analysis.Elliptic

omit [CompactSpace M] [FiniteDimensional ℝ F] in
theorem smooth_density {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (mapDensity g h u) := by
  intro α
  let V := fun (i : Fin (Module.finrank ℝ E)) x =>
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x (smoothOrthoFrame g α i x)
  have hv (i) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F (u x) (V i x)) :=
    (hu.contMDiff_tangentMap (m := ∞) (by simp)).comp (smoothOrthoFrame_smooth g α i)
  have hd (i) := contMDiffOn_univ.mp (smooth_pair h (V := V i) (W := V i) hu
    (hv i).contMDiffOn (hv i).contMDiffOn)
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => (∑ i, h.inner (u x) (V i x) (V i x)) / 2) := by
    simp only [div_eq_mul_inv]
    exact (contMDiff_finsetSum fun i _ => hd i).mul contMDiff_const
  apply hc.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓘(ℝ, E)) α] with x hx
  exact density_frame g h u x _ (smoothOrthoFrame_orthonormal g α hx)

variable {g h} {f : C(M, N)} {b : ℝ} (P : HeatArc g h f b)

/-- At an interior time, the actual density derivative is a spatial divergence
minus the tension square. The same field gives the duality needed in Bochner. -/
theorem HeatArc.flux_rate (t : ℝ) (ht : t ∈ Ioo 0 b) :
    ∃ Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯,
      (∀ x v, g.inner x (Z x) v = h.inner (P.u t x) (mapTension g h (P.u t) x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (P.u t) x v)) ∧
      ∀ x, HasDerivAt (fun s => mapDensity g h (P.u s) x)
        (divergenceG g Z x - tensionSquared g h (P.u t) x) t := by
  obtain ⟨U, hu, he⟩ := P.around t ht
  have h0 : (P.u t : M → N) = U 0 := by simpa using he.self_of_nhds
  have hτ (x : M) : mapTension g h (U 0) x =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ) := by
    have hw := (velocity_shift (u := fun s => P.u s x) (c := fun a => U a x) t
      (hu.comp (contMDiff_id.prodMk contMDiff_const)) (he.mono fun s hs => congrFun hs x)).2
    rw [P.equation t ht x, h0] at hw
    exact hw
  obtain ⟨Z, hz⟩ := smooth_flux g h (variation_slice hu 0)
    (W := fun x => mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ)) (velocity_smooth hu 0)
  refine ⟨Z, ?_, fun x => ?_⟩
  · rw [h0]
    simp_rw [hτ]
    exact hz
  have hdiv : slopeTrace g h U x + tensionSquared g h (U 0) x = divergenceG g Z x := by
    unfold tensionSquared
    nth_rw 1 [hτ]
    rw [divergence_g_eq_smoothOrthoFrame_trace, mapTension, map_sum, slopeTrace,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => directional_variation g h hu Z hz x _
  rw [h0, ← hdiv, add_sub_cancel_right]
  have hd := density_derivative g h hu x
  rw [← sub_self t] at hd
  apply (HasDerivAt.comp_sub_const t t hd).congr_of_eventuallyEq
  filter_upwards [he] with s hs
  rw [hs]

omit [CompactSpace M] in
theorem HeatArc.density_regular (p : ℝ × M) (hp : p.1 ∈ Ioo 0 b) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × M => mapDensity g h (P.u z.1) z.2) p := by
  obtain ⟨U, hu, he⟩ := P.around p.1 hp
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × M => (z.1 - p.1, z.2)) :=
    (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
  apply ((joint_density g h hu).comp hc).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto p).eventually he] with z hz
  exact congrArg (fun u => mapDensity g h u z.2) hz

variable (g h)

/-- One constant works on every closed subinterval ending strictly before b. -/
def DensityControl (K : ℝ) : Prop :=
  ∀ {f : C(M, N)} {b : ℝ} (P : HeatArc g h f b), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    ∀ d ∈ Ioo 0 b, ∀ hd : 0 ≤ d,
      IsHeatPotSubsolutionOn (RealTimeInterval.closed 0 d hd)
        (stationaryMetricFamily g) (fun _ _ => 2 * K) (fun s => mapDensity g h (P.u s))

theorem control_from_spatial (hk : NonpositiveSectional h) (hb : SpatialBochner g h) :
    ∃ K : ℝ, 0 ≤ K ∧ DensityControl g h K := by
  obtain ⟨K, hK, hest⟩ := spatial_estimate g h hk hb
  refine ⟨K, hK, ?_⟩
  intro f b P hf d hd hd₀
  have hi {t : ℝ} (ht : t ∈ Ioo 0 d) : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans hd.2⟩
  refine ⟨fun p hp => (P.density_regular p (hi hp.1)).contMDiffWithinAt,
    P.density_cont.mono (Set.prod_mono (Icc_subset_Icc_right hd.2.le) Subset.rfl),
    ?_, ?_, ?_⟩
  · intro t ht
    apply smooth_density
    rcases (show 0 ≤ t from ht.1).eq_or_lt with e | e
    · rw [← e, P.initial]
      exact hf
    · exact (P.interior_data t ⟨e, ht.2.trans_lt hd.2⟩).1
  · intro t ht x
    obtain ⟨_, _, hz⟩ := P.flux_rate t (hi ht)
    exact (hz x).differentiableAt
  · intro t ht x
    obtain ⟨Z, hZ, hz⟩ := P.flux_rate t (hi ht)
    rw [(hz x).deriv]
    exact hest _ (P.interior_data t (hi ht)).1 Z hZ x

end RicciFlow.HarmonicMaps

end

/-! # Transporting one scalar heat bound through an arbitrary subdivision -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)


open DifferentialGeometry.Integral.Measure

local instance barrierMeasurable : MeasurableSpace M := borel M
local instance barrierBorel : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
/-- Translate the scalar solution and retain the exponential already accumulated. -/
theorem shifted_heat {v : ℝ → M → ℝ}
    (hv : IsHeatOnStationary (RealTimeInterval.closed 0 1 zero_le_one) g v)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d ≤ 1) (c : ℝ) :
    IsHeatOnStationary (RealTimeInterval.closed 0 d hd) g (fun s x => c * v (a + s) x) := by
  let i := fun z : ℝ × M => (a + z.1, z.2)
  have hi : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ i :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  have hc {s : ℝ} (hs : s ∈ Icc 0 d) : a + s ∈ Icc (0 : ℝ) 1 :=
    ⟨add_nonneg ha hs.1, (add_le_add_right hs.2 a).trans had⟩
  have hr {s : ℝ} (hs : s ∈ Ioo 0 d) : a + s ∈ Ioo (0 : ℝ) 1 :=
    ⟨add_pos_of_nonneg_of_pos ha hs.1, (add_lt_add_right hs.2 a).trans_le had⟩
  refine ⟨contMDiffOn_const.mul (hv.jointSmooth.comp hi.contMDiffOn
      (fun z hz => ⟨hr hz.1, mem_univ _⟩)),
    continuousOn_const.mul (hv.jointCont.comp hi.continuous.continuousOn
      (fun z hz => ⟨hc hz.1, mem_univ _⟩)),
    fun s hs => contMDiff_const.mul (hv.sliceSmooth _ (hc hs)), ?_⟩
  intro s hs x
  have H := hv.sliceSmooth _ (hc (Ioo_subset_Icc_self hs))
  have hΔ := laplacianAt_smul (stationaryMetricFamily g) s c (f := v (a + s))
    (fun y => H.mdifferentiableAt (by simp)) (gradientFun_mdiffAt g H x)
  rw [zero_mul, add_zero]
  change HasDerivAt (fun r => c * v (a + r) x)
    (laplacianAt (stationaryMetricFamily g) s (c • v (a + s)) x) s
  rw [hΔ]
  have he := hv.equation _ (hr hs) x
  rw [zero_mul, add_zero] at he
  exact (HasDerivAt.comp_const_add a s he).const_mul c



omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
theorem barrier_bound {v : ℝ → M → ℝ} (K : ℝ)
    (hv : IsHeatOnStationary (RealTimeInterval.closed 0 1 zero_le_one) g v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Real.exp (2 * K * t) * v t x ≤ C := by
  have hC : ContinuousOn (fun z : ℝ × M => Real.exp (2 * K * z.1) * v z.1 z.2)
      (Icc 0 1 ×ˢ univ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul hv.jointCont
  obtain ⟨C, hbound⟩ := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn hC).bddAbove
  exact ⟨max 0 C, le_max_left _ _, fun t ht x =>
    le_trans (hbound ⟨(t, x), ⟨ht, mem_univ _⟩, rfl⟩) (le_max_right _ _)⟩

private theorem arc_window (w : C(M, ℝ)) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w) :
    ∃ v : ℝ → M → ℝ,
      IsHeatOnStationary (RealTimeInterval.closed 0 1 zero_le_one) g v ∧
      (∀ x, v 0 x = w x) ∧
      ∀ x, v 1 x = ∫ y, heatKernel g 1 x y * w y ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  let f : SmoothScalar g := ⟨w, hs⟩
  refine ⟨scalarHeatFlow g (smoothToLp g f),
    scalarHeatFlow_isHeatOnStationary_smoothInitial g f zero_le_one,
    scalarHeatFlow_smoothInitial_zero_apply g f, ?_⟩
  intro x
  exact (integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g f zero_lt_one x).symm

private theorem time_one_cont :
    Continuous (fun z : M × M => heatKernel g 1 z.1 z.2) := by
  let P : M × M → ℝ × M × M := fun z => (1, z)
  have hP : Continuous P := continuous_const.prodMk continuous_id
  have hm : ∀ z, P z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (M × M)) :=
    fun z => ⟨mem_Ioi.mpr zero_lt_one, mem_univ z⟩
  exact (continuousOn_heatKernel g).comp_continuous hP hm

omit [NeZero (Module.finrank ℝ E)] in
private theorem kernel_upper (k : M → M → ℝ)
    (hκ : Continuous (fun z : M × M => k z.1 z.2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : C(M, ℝ), (∀ x, 0 ≤ w x) → ∀ x,
      (∫ y, k x y * w y ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)) ≤
        B * ∫ y, w y ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  obtain ⟨A, hA⟩ := (isCompact_range hκ).bddAbove
  refine ⟨max 0 A, le_max_left _ _, fun w hp x => ?_⟩
  rw [← integral_const_mul]
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hi : Continuous (fun y : M => (x, y)) := continuous_const.prodMk continuous_id
  have hc : Continuous (k x) := hκ.comp hi
  have hle (y : M) : k x y ≤ max 0 A :=
    le_trans (show k x y ≤ A from hA ⟨(x, y), rfl⟩) (le_max_right _ _)
  exact integral_mono
    ((hc.mul w.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul w.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun y => mul_le_mul_of_nonneg_right (hle y) (hp y))

/-- One kernel bound for the fixed domain controls all the endpoint values. -/
theorem scalar_majorant :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : C(M, ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w →
      (∀ x, 0 ≤ w x) → ∃ v : ℝ → M → ℝ,
        IsHeatOnStationary (RealTimeInterval.closed 0 1 zero_le_one) g v ∧
        (∀ x, v 0 x = w x) ∧
        ∀ x, v 1 x ≤ B * ∫ y, w y ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  obtain ⟨B, hB, hle⟩ := kernel_upper g (heatKernel g 1) (time_one_cont g)
  refine ⟨B, hB, fun w hw hp => ?_⟩
  obtain ⟨v, hv, hi, hf⟩ := arc_window g w hw
  exact ⟨v, hv, hi, fun x => (hf x).le.trans (hle w hp x)⟩

end RicciFlow.HarmonicMaps

end

/-! # Short solutions suffice for comparison over a unit of time -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- A uniform time for smooth data in a density ball. For each sequence we may
choose solutions with uniform interior spatial bounds at the midpoint. -/
def ShortSmoothing : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ b : ℝ, 0 < b ∧
    ∀ w : ℕ → C(M, N), (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (w j)) →
      (∀ j x, mapDensity g h (w j) x ≤ C) →
      ∃ P : ∀ j, HeatArc g h (w j) b, SpatialBounds E F (fun j => (P j).u (b / 2))

omit [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
/-- Repeating a single datum gives a common restart time. -/
theorem uniform_restart (reg : ShortSmoothing g h) (C : ℝ) (hc : 0 ≤ C) :
    ∃ b > 0, ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w →
      (∀ x, mapDensity g h w x ≤ C) → Nonempty (HeatArc g h w b) := by
  obtain ⟨b, hb, sol⟩ := reg C hc
  refine ⟨b, hb, fun w hw hd => ?_⟩
  obtain ⟨P, _⟩ := sol (fun _ => w) (fun _ => hw) (fun _ => hd)
  exact ⟨P 0⟩

/-- A smooth starting map can be advanced to a new representative in time one.
Only its endpoint is retained. The auxiliary bound C fixes the step size. -/
theorem restart_comparison {K : ℝ} (ctl : DensityControl g h K) (reg : ShortSmoothing g h)
    (f : C(M, N)) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (v : ℝ → M → ℝ) (hv : IsHeatOnStationary (RealTimeInterval.closed 0 1 zero_le_one) g v)
    (hi : ∀ x, v 0 x = mapDensity g h f x) :
    ∃ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w ∧ f.Homotopic w ∧
      mapEnergy g h w ≤ mapEnergy g h f ∧ ∀ x, mapDensity g h w x ≤ Real.exp (2 * K) * v 1 x := by
  obtain ⟨C, hc, hbound⟩ := barrier_bound g K hv
  obtain ⟨b, hb, sol⟩ := uniform_restart g h reg C hc
  let R := fun t : ℝ => ∃ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w ∧ f.Homotopic w ∧
    mapEnergy g h w ≤ mapEnergy g h f ∧ ∀ x, mapDensity g h w x ≤ Real.exp (2 * K * t) * v t x
  have step {a d : ℝ} (ha : 0 ≤ a) (hd : d ∈ Ioo 0 b) (had : a + d ≤ 1)
      (hp : R a) : R (a + d) := by
    obtain ⟨w, hw, hh, he, hwv⟩ := hp
    obtain ⟨P⟩ := sol w hw (fun x =>
      (hwv x).trans (hbound a ⟨ha, (le_add_of_nonneg_right hd.1.le).trans had⟩ x))
    refine ⟨P.u d, (P.interior_data d hd).1, hh.trans (P.same_class d (Ioo_subset_Icc_self hd)),
      (P.energy_le d (Ioo_subset_Icc_self hd)).trans he, fun x => ?_⟩
    have hs := shifted_heat g hv ha hd.1.le had (Real.exp (2 * K * a))
    have H := density_comparison g hd.1.le _ _ (ctl P hw d hd hd.1.le) hs
      (by simpa only [P.initial, add_zero] using hwv) x
    rw [mul_add, Real.exp_add, mul_comm (Real.exp (2 * K * a)), mul_assoc]
    exact H
  have reach (n : ℕ) : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ n * (b / 2) → R t := by
    induction n with
    | zero =>
      intro t ht hle
      have ht' : t = 0 := le_antisymm (by simpa using hle) ht.1
      subst t
      exact ⟨f, hf, .refl _, le_rfl, fun x => by simp [hi]⟩
    | succ n ih =>
      intro t ht hle
      by_cases he : t ≤ n * (b / 2)
      · exact ih t ht he
      push Not at he
      rw [Nat.cast_succ, add_mul, one_mul] at hle
      have hn : 0 ≤ (n : ℝ) * (b / 2) := by positivity
      have hp := ih _ ⟨hn, he.le.trans ht.2⟩ le_rfl
      have hd : t - n * (b / 2) ∈ Ioo 0 b := ⟨sub_pos.mpr he, by linarith⟩
      simpa only [add_sub_cancel] using step hn hd (by simpa only [add_sub_cancel] using ht.2) hp
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (b / 2))
  simpa only [R, mul_one] using reach n 1 ⟨zero_le_one, le_rfl⟩
    ((div_lt_iff₀ (half_pos hb)).mp hn).le

end RicciFlow.HarmonicMaps

end

/-! # Minimization from local heat inputs -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- A single short solution for each C¹ datum, with no uniform time required. -/
def FirstArc : Prop :=
  ∀ f : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f →
    ∃ b > 0, Nonempty (HeatArc g h f b)

/-- The cap depends only on the energy budget and the fixed geometry.
The first arc allows nonsmooth initial density. -/
theorem bounded_representatives {K : ℝ} (ctl : DensityControl g h K)
    (start : FirstArc g h) (reg : ShortSmoothing g h) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f →
      mapEnergy g h f ≤ D → ∃ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w ∧
        f.Homotopic w ∧ mapEnergy g h w ≤ mapEnergy g h f ∧ ∀ x, mapDensity g h w x ≤ C := by
  obtain ⟨B, hB, hv⟩ := scalar_majorant g
  refine ⟨max 0 (Real.exp (2 * K) * (B * D)), le_max_left _ _, fun f hf hD => ?_⟩
  obtain ⟨b, hb, ⟨P⟩⟩ := start f hf
  have ht : b / 2 ∈ Ioo 0 b := ⟨half_pos hb, half_lt_self hb⟩
  have hs := (P.interior_data _ ht).1
  have he := P.energy_le _ (Ioo_subset_Icc_self ht)
  have hw := smooth_density g h hs
  obtain ⟨v, hsol, hi, hend⟩ := hv ⟨_, hw.continuous⟩ hw (mapDensity_nonneg g h _)
  obtain ⟨w, hw', hh, hle, hd⟩ := restart_comparison g h ctl reg _ hs v hsol hi
  refine ⟨w, hw', (P.same_class _ (Ioo_subset_Icc_self ht)).trans hh, hle.trans he, fun x => ?_⟩
  exact (hd x).trans (le_trans (mul_le_mul_of_nonneg_left
    ((hend x).trans (mul_le_mul_of_nonneg_left (he.trans hD) hB)) (Real.exp_pos _).le)
      (le_max_right _ _))

variable [CompactSpace N] [Nonempty N]

/-- A common final short arc supplies compactness, after the competitors have
been moved into a single density ball. -/
theorem attain_locally [Nonempty M] (f₀ : C(M, N)) {K : ℝ}
    (ctl : DensityControl g h K) (start : FirstArc g h) (reg : ShortSmoothing g h) :
    ∃ v : C(M, N), f₀.Homotopic v ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧
      ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f₀.Homotopic w →
        mapEnergy g h v ≤ mapEnergy g h w := by
  let S := {d : ℝ | ∃ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w ∧
    f₀.Homotopic w ∧ mapEnergy g h w = d}
  obtain ⟨w, hs, hh⟩ := exists_smooth_representative (E := E) (F := F) f₀
  have hS : S.Nonempty := ⟨_, w, hs.of_le (by simp), hh, rfl⟩
  have hB : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, _, rfl⟩
    exact integral_nonneg (mapDensity_nonneg g h v)
  obtain ⟨d, hd, hlim, hdS⟩ := exists_seq_tendsto_sInf hS hB
  choose f hf hclass he using hdS
  obtain ⟨C, hc, cap⟩ := bounded_representatives g h ctl start reg (d 0)
  choose w hw hh hle hb using fun j => cap (f j) (hf j) ((he j).le.trans (hd (Nat.zero_le j)))
  obtain ⟨b, hpos, solve⟩ := reg C hc
  obtain ⟨P, hj⟩ := solve w hw hb
  have ht : b / 2 ∈ Ioo 0 b := ⟨half_pos hpos, half_lt_self hpos⟩
  let u := fun j => (P j).u (b / 2)
  have hu (j : ℕ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u j) := ((P j).interior_data _ ht).1
  have hbd (j : ℕ) (x : M) : mapDensity g h (u j) x ≤ Real.exp (2 * K * (b / 2)) * C :=
    finite_time_bound g ht.1.le _ (ctl (P j) (hw j) _ ht ht.1.le)
      (by simpa only [(P j).initial] using hb j) x
  obtain ⟨σ, v, hσ, hv, hvs, hE⟩ := compact_slices g h f₀ u hu
    (fun j => ((hclass j).trans (hh j)).trans ((P j).same_class _ (Ioo_subset_Icc_self ht)))
    hbd hj
  have hlow (j : ℕ) : mapEnergy g h (u j) ≤ d j :=
    ((P j).energy_le _ (Ioo_subset_Icc_self ht)).trans ((hle j).trans (he j).le)
  have hn : mapEnergy g h v ≤ sInf S :=
    le_of_tendsto_of_tendsto hE (hlim.comp hσ.tendsto_atTop)
      (Eventually.of_forall fun j => hlow (σ j))
  exact ⟨v, hv, hvs, fun z hz h₀ => hn.trans (csInf_le hB ⟨z, hz, h₀, rfl⟩)⟩


/-- The local route to Eells–Sampson. The spatial identity and the two local
analytic hypotheses remain explicit. -/
theorem exists_minimizer_of_local_heat (f₀ : C(M, N)) (hk : NonpositiveSectional h)
    (hb : SpatialBochner g h) (start : FirstArc g h) (reg : ShortSmoothing g h) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    let y := Classical.arbitrary N
    have he : f₀ = ContinuousMap.const M y := by ext x; exact isEmptyElim x
    obtain ⟨u, hu, hs, hτ, hmin⟩ := null_class_minimizer g h f₀ y
      (by rw [he])
    exact ⟨u, hu, hs, hτ, fun v hv _ => hmin v hv⟩
  | inr hM =>
    obtain ⟨_, _, ctl⟩ := control_from_spatial g h hk hb
    obtain ⟨v, hv, hs, hmin⟩ := attain_locally g h f₀ ctl start reg
    obtain ⟨b, hp, ⟨P⟩⟩ := start v (hs.of_le (by simp))
    have ht : b / 2 ∈ Ioo 0 b := ⟨half_pos hp, half_lt_self hp⟩
    exact ⟨P.u (b / 2), hv.trans (P.same_class _ (Ioo_subset_Icc_self ht)),
      (P.interior_data _ ht).1,
      P.harmonic_inside _ ht (fun w hw h' => hmin w hw (hv.trans h')),
      fun w hw h' => (P.energy_le _ (Ioo_subset_Icc_self ht)).trans (hmin w hw h')⟩

end RicciFlow.HarmonicMaps

end

/-! # Commuting the derivatives of a smooth two-parameter variation -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space N]

omit [T2Space N] [FiniteDimensional ℝ F] in
theorem surface_velocity_smooth {f : ℝ → ℝ → N}
    (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ (Function.uncurry f)) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F).tangent ∞
      (fun z : ℝ × ℝ => TotalSpace.mk' F (f z.1 z.2) (varSnd (I := 𝓘(ℝ, F)) f z.1 z.2)) := by
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hz : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
      (zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type)) :=
    contMDiff_zeroSection ℝ _
  have he := (hf.contMDiff_tangentMap (m := ∞) (by simp)).comp
    (contMDiff_equivTangentBundleProd_symm.comp
      ((hz.comp contMDiff_fst).prodMk (h1.comp contMDiff_snd)))
  have eq (z : ℝ × ℝ) : varSnd (I := 𝓘(ℝ, F)) f z.1 z.2 =
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F) (Function.uncurry f) (z.1, z.2)
        ((0 : ℝ), (1 : ℝ)) := by
    change mfderiv _ _ (Function.uncurry f ∘ fun v => (z.1, v)) z.2 (1 : ℝ) = _
    rw [mfderiv_comp (f := fun v : ℝ => (z.1, v)) z.2 (hf.mdifferentiable (by simp) _)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id), mfderiv_prod_right]
    rfl
  simp_rw [eq]
  exact he

omit [T2Space N] [FiniteDimensional ℝ F] in
theorem surface_transverse_smooth {f : ℝ → ℝ → N}
    (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ (Function.uncurry f)) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F).tangent ∞
      (fun z : ℝ × ℝ => TotalSpace.mk' F (f z.1 z.2) (varFst (I := 𝓘(ℝ, F)) f z.1 z.2)) :=
  (surface_velocity_smooth (f := fun t s => f s t)
    (hf.comp (contMDiff_snd.prodMk contMDiff_fst))).comp (contMDiff_snd.prodMk contMDiff_fst)


omit [T2Space N] in
/-- Metric compatibility for two smooth fields along a smooth curve. -/
theorem pair_rate {c : ℝ → N} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ c)
    {V W : ∀ t, TangentSpace 𝓘(ℝ, F) (c t)}
    (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F).tangent ∞ (fun t => TotalSpace.mk' F (c t) (V t)))
    (hw : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F).tangent ∞ (fun t => TotalSpace.mk' F (c t) (W t)))
    (t : ℝ) :
    HasDerivAt (fun s => h.inner (c s) (V s) (W s))
      (h.inner (c t) (covDerivAlong h c V t) (W t) +
       h.inner (c t) (V t) (covDerivAlong h c W t)) t :=
  inner_deriv_at (by simp : (1 : ℕ∞ω) ≤ ∞) h c V W t (hc t)
    (chartRepAt_differentiableAt_of_total_contMDiffAt ((hv t).of_le (by simp)))
    (chartRepAt_differentiableAt_of_total_contMDiffAt ((hw t).of_le (by simp)))

/-- Acceleration in the second parameter paired with variation in the first. -/
def surfaceFlux (f : ℝ → ℝ → N) (s : ℝ) : ℝ :=
  h.inner (f s 0) (covSnd h f (varSnd (I := 𝓘(ℝ, F)) f) s 0) (varFst (I := 𝓘(ℝ, F)) f s 0)

/-- The mixed derivative is squared. In the second derivative of ray energy
the curvature term enters with a minus sign. -/
theorem surface_second {f : ℝ → ℝ → N}
    (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ (Function.uncurry f)) :
    let S := varFst (I := 𝓘(ℝ, F)) f
    let T := varSnd (I := 𝓘(ℝ, F)) f
    let B := covSnd h f S 0 0
    HasDerivAt (surfaceFlux h f)
      (deriv (raySlope h f) 0 - h.inner (f 0 0) B B +
        h.inner (f 0 0) (S 0 0) (riemannOp (LeviCivita h) (f 0 0) (S 0 0) (T 0 0) (T 0 0)) +
        h.inner (f 0 0) (covSnd h f T 0 0) (covFst h f S 0 0)) 0 := by
  intro S T B
  have hf' : IsSmoothVariation (I := 𝓘(ℝ, F)) f := hf.of_le (by simp)
  have hS := surface_transverse_smooth hf
  have hT := surface_velocity_smooth hf
  have ha := cov_snd_smooth h f T hT
  have hb := cov_snd_smooth h f S hS
  have hd := pair_rate h (c := f 0) (hf.comp (contMDiff_const.prodMk contMDiff_id))
    (V := covSnd h f S 0) (W := S 0)
    (hb.comp (contMDiff_const.prodMk contMDiff_id))
    (hS.comp (contMDiff_const.prodMk contMDiff_id)) 0
  have hx : deriv (raySlope h f) 0 =
      h.inner (f 0 0) (covSnd h f (covSnd h f S) 0 0) (S 0 0) +
        h.inner (f 0 0) B B := hd.deriv
  have he : covSnd h f S = covFst h f T :=
    funext fun r => funext fun t => covDerivAlong_varFst_eq_covDerivAlong_varSnd h f hf' r t
  have hc : covFst h f (covSnd h f T) 0 0 - covSnd h f (covSnd h f S) 0 0 =
      riemannOp (LeviCivita h) (f 0 0) (S 0 0) (T 0 0) (T 0 0) := by
    rw [he]
    exact cov_commute_global h f hf' T hT 0 0
  have hs := pair_rate h (c := fun s => f s 0) (hf.comp (contMDiff_id.prodMk contMDiff_const))
    (V := fun s => covSnd h f T s 0) (W := fun s => S s 0)
    (ha.comp (contMDiff_id.prodMk contMDiff_const))
    (hS.comp (contMDiff_id.prodMk contMDiff_const)) 0
  rw [hx, add_sub_cancel_right, ← hc, map_sub, h.symm _ (S 0 0) _, h.symm _ (S 0 0) _,
    add_sub_cancel]
  exact hs

end RicciFlow.HarmonicMaps

end

/-! # Geodesics launched from a parallel frame -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

open DifferentialGeometry.Geometry.Riemannian.Exponential

variable [T2Space M] [NeZero (Module.finrank ℝ E)]

omit [T2Space M] [NeZero (Module.finrank ℝ E)] in
/-- Parallel near zero and smooth everywhere, so a global variation can be used
for a purely local calculation. -/
theorem frame_along {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ c)
    (v : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) (c 0))
    (hv : ∀ i j, g.inner (c 0) (v i) (v j) = if i = j then 1 else 0) :
    ∃ P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace 𝓘(ℝ, E) (c t),
      (∀ i, P i 0 = v i) ∧
      (∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞
        (fun t => TotalSpace.mk' E (c t) (P i t))) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (∀ i, covDerivAlong g c (P i) t = 0) ∧
        ∀ i j, g.inner (c t) (P i t) (P j t) = if i = j then 1 else 0 := by
  obtain ⟨ε, he, V, hi, hs, _, hp, ho⟩ :=
    exists_smooth_parallel_frame_on_Ioo g c hc (le_refl (0 : ℝ)) v hv
  let U := Ioo (0 - ε) (0 + ε)
  have hU : IsOpen U := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ U := ⟨by linarith, by linarith⟩
  obtain ⟨χ, hχ, hz, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ)
    hU.isClosed_compl (isClosed_singleton (x := (0 : ℝ)))
    (disjoint_singleton_right.mpr (not_not.mpr h0)) (n := ⊤)
  let P := fun i t => χ t • V i t
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1 := by simpa using hz
  have eq : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, P i t = V i t := by
    filter_upwards [ht] with t h i
    simp [P, h]
  refine ⟨P, fun i => (eq.self_of_nhds i).trans (hi i), ?_, ?_⟩
  · intro i t
    by_cases h : t ∈ U
    · exact (χ.contMDiff t).smul_bundle ((hs i).contMDiffAt (hU.mem_nhds h))
    · have hzero : ∀ᶠ s in 𝓝 t, χ s = 0 :=
        hχ.filter_mono (nhds_le_nhdsSet (show t ∈ Uᶜ from h))
      apply ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : M → Type _)).comp hc)
        |>.contMDiffAt.congr_of_eventuallyEq
      filter_upwards [hzero] with s h'
      simp [P, h', zeroSection]
  · filter_upwards [hU.mem_nhds h0, eventually_eventually_nhds.mpr eq] with t ht' heq
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · rw [covDerivAlong_congr_of_eventuallyEq g c (V := P i) (W := V i)
        (heq.mono fun _ h => h i)]
      exact hp i t ht'
    · rw [heq.self_of_nhds i, heq.self_of_nhds j]
      exact ho t ht' i j

variable [CompactSpace M]

theorem launch_surface {c : ℝ → M} {P : ∀ s, TangentSpace 𝓘(ℝ, E) (c s)}
    (hp : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞ (fun s => TotalSpace.mk' E (c s) (P s))) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞
      (fun z : ℝ × ℝ => maximalGeodesic g (c z.1) (P z.1) z.2) := by
  simp_rw [← expMap_smul]
  have ht : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E).tangent ∞
      (fun z : ℝ × ℝ => TotalSpace.mk' E (c z.1) (z.2 • P z.1)) :=
    contMDiff_snd.smul_bundle (hp.comp contMDiff_fst)
  exact (exp_data g).2.1.comp ht

theorem laplacian_rays {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (x : M) :
    laplacianAt (stationaryMetricFamily g) 0 f x =
      ∑ i, deriv (deriv (f ∘ maximalGeodesic g x (smoothOrthoFrame g x i x))) 0 := by
  refine (laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal g isOpen_univ
    hf.contMDiffOn (mem_univ x) _ (smoothOrthoFrame_orthonormal_at_center g x)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  let v := smoothOrthoFrame g x i x
  let c := maximalGeodesic g x v
  obtain ⟨hc, hg, hv⟩ := launch_data g x v
  have hd := deriv2_comp_geo_on g isOpen_univ hf.contMDiffOn hc hg (t := 0) (mem_univ _)
  have he (y : M) (w : TangentSpace 𝓘(ℝ, E) y) (hy : y = x) (hw : (w : E) = (v : E)) :
      hessFun g f y w w = hessFun g f x v v := by
    subst y
    exact congrArg (fun a => hessFun g f x a a) hw
  exact ((he (c 0) _ (maximalGeodesic_zero g x v) hv).symm.trans hd.symm)

end RicciFlow.HarmonicMaps

end

/-! # The Ricci contraction in a moving frame -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)]

omit [T2Space M] [FiniteDimensional ℝ F] in
theorem adjoint_pair (u : M → N) (x : M) (a : TangentSpace 𝓘(ℝ, F) (u x))
    (w : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (adjointVector g h u x a) w =
      h.inner (u x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x w) a := by
  let v := fun i => smoothOrthoFrame g x i x
  have he := expand_orthonormal g x (by rw [Fintype.card_fin]; rfl) v
    (smoothOrthoFrame_orthonormal_at_center g x) w
  conv_rhs => rw [he]
  simp only [adjointVector, v, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [T2Space M] [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F] in
private theorem split_pair (y : N) {n : ℕ}
    (B : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, F) y))
    (hb : ∀ i j, h.inner y (B i) (B j) = if i = j then 1 else 0)
    (v w : TangentSpace 𝓘(ℝ, F) y) :
    h.inner y v w = ∑ a, h.inner y v (B a) * h.inner y w (B a) := by
  have he (i) : h.inner y w (B i) = B.repr w i := by
    conv_lhs => rw [← B.sum_repr w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hb]
    simp
  simp_rw [he]
  conv_lhs => rw [← B.sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [FiniteDimensional ℝ F] in
/-- Trace the source curvature against the differential, using a target basis
to turn the contraction into a sum of Ricci curvatures. -/
theorem source_trace (u : M → N) (x : M) {n : ℕ}
    (B : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, F) (u x)))
    (hb : ∀ i j, h.inner (u x) (B i) (B j) = if i = j then 1 else 0) :
    let v := fun i => smoothOrthoFrame g x i x
    let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x
    let R := riemannOp (LeviCivita g) x
    let Y := fun a => adjointVector g h u x (B a)
    (∑ i, ∑ j, h.inner (u x) (L (R (v j) (v i) (v i))) (L (v j))) =
      ∑ a, ricciTensor g x (Y a) (Y a) := by
  intro v L R Y
  have hr (a) := ricciTensor_eq_orthonormal_trace g x (Y a) (Y a) v
    (smoothOrthoFrame_orthonormal_at_center g x)
  simp_rw [hr]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun a i => g.inner x (R (v i) (Y a) (Y a)) (v i))]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => arg 2; ext j; rw [split_pair h (u x) B hb]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [riemannOp_inner_pair_symm]
  have hy : Y a = ∑ j, h.inner (u x) (L (v j)) (B a) • v j := rfl
  conv_rhs => arg 2; rw [hy]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, mul_comm, riemannOp_diag_symm,
    adjoint_pair g h u x (B a) (R (v j) (v i) (v i))]

end RicciFlow.HarmonicMaps

end

/-! # Measuring the difference between parallel and Jacobi fields -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M]

/-- At a double zero of one factor, only its second derivative survives. -/
theorem second_at_double_zero {f q : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)
    (h0 : f 0 = 0) (h1 : deriv f 0 = 0) :
    deriv (deriv (fun t => f t * q t)) 0 = deriv (deriv f) 0 * q 0 := by
  have hd (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) : Differentiable ℝ (deriv u) :=
    ((contDiff_infty_iff_deriv.mp hu).2).differentiable (by simp)
  have h := hf.differentiable (by simp)
  have k := hq.differentiable (by simp)
  have eq : deriv (fun t => f t * q t) = fun t => deriv f t * q t + f t * deriv q t :=
    funext fun t => deriv_fun_mul (h t) (k t)
  rw [eq, deriv_fun_add ((hd f hf 0).fun_mul (k 0)) ((h 0).fun_mul (hd q hq 0)),
    deriv_fun_mul (hd f hf 0) (k 0), deriv_fun_mul (h 0) (hd q hq 0), h0, h1]
  ring

theorem second_trace {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    deriv (deriv (fun t => ∑ i, f i t)) 0 = ∑ i, deriv (deriv (f i)) 0 := by
  have he : deriv (fun t => ∑ i, f i t) = fun t => ∑ i, deriv (f i) t :=
    funext fun _ => deriv_fun_sum fun i _ => (hf i).differentiable (by simp) _
  rw [he]
  exact deriv_fun_sum fun i _ =>
    (contDiff_infty_iff_deriv.mp (hf i)).2.differentiable (by simp) _


/-- The coefficient of a Jacobi field in a parallel direction has its
curvature acceleration even when that direction is parallel only near zero. -/
theorem jacobi_coordinate {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ c)
    {P J : ∀ t, TangentSpace 𝓘(ℝ, E) (c t)}
    (hp : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞ (fun t => TotalSpace.mk' E (c t) (P t)))
    (hj : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞ (fun t => TotalSpace.mk' E (c t) (J t)))
    (hd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞
      (fun t => TotalSpace.mk' E (c t) (covDerivAlong g c J t)))
    (hP : ∀ᶠ t in 𝓝 (0 : ℝ), covDerivAlong g c P t = 0)
    (hJ : covDerivAlong g c J 0 = 0) (ha : IsJacobiAt g c J 0) :
    let q := fun t => g.inner (c t) (P t) (J t)
    let v := curveVelocity (I := 𝓘(ℝ, E)) c 0
    deriv q 0 = 0 ∧ deriv (deriv q) 0 =
      -g.inner (c 0) (P 0) (riemannOp (LeviCivita g) (c 0) (J 0) v v) := by
  intro q v
  have he : deriv q =ᶠ[𝓝 (0 : ℝ)] fun t => g.inner (c t) (P t) (covDerivAlong g c J t) := by
    filter_upwards [hP] with t ht
    rw [show deriv q t = _ from (pair_rate g hc hp hj t).deriv, ht, map_zero,
      zero_apply, zero_add]
  refine ⟨by rw [he.self_of_nhds]; dsimp only; rw [hJ, map_zero], ?_⟩
  rw [he.deriv_eq, (pair_rate g hc hp hd 0).deriv, hP.self_of_nhds, map_zero,
    zero_apply, zero_add, eq_neg_of_add_eq_zero_left ha, map_neg]

end RicciFlow.HarmonicMaps

end

/-! # The cost of replacing a parallel field by a Jacobi field -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)]

def stretchPair (u : M → N) (x : M) (V W : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  h.inner (u x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x V) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x W)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
theorem smooth_stretch {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ c)
    {V W : ∀ t, TangentSpace 𝓘(ℝ, E) (c t)}
    (hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞ (fun t => TotalSpace.mk' E (c t) (V t)))
    (hw : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞ (fun t => TotalSpace.mk' E (c t) (W t))) :
    ContDiff ℝ ∞ (fun t => stretchPair h u (c t) (V t) (W t)) := by
  have ht := hu.contMDiff_tangentMap (m := ∞) (by simp)
  apply contMDiff_iff_contDiff.mp
  apply contMDiffOn_univ.mp
  exact smooth_pair h (hu.comp hc)
    (V := fun t => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (c t) (V t))
    (W := fun t => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (c t) (W t))
    (ht.comp hv).contMDiffOn (ht.comp hw).contMDiffOn

omit [T2Space M] [FiniteDimensional ℝ F] in
theorem resolve_stretch (u : M → N) (x : M)
    (P : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) x)
    (ho : ∀ i j, g.inner x (P i) (P j) = if i = j then 1 else 0)
    (V W : TangentSpace 𝓘(ℝ, E) x) :
    (∑ k, g.inner x (P k) V * stretchPair h u x (P k) W) = stretchPair h u x V W := by
  have he := expand_orthonormal g x (by rw [Fintype.card_fin]; rfl) P ho V
  conv_rhs => arg 4; rw [he]
  simp only [stretchPair, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

omit [T2Space M] [FiniteDimensional ℝ F] in
theorem stretch_difference (u : M → N) (x : M)
    (P : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) x)
    (ho : ∀ i j, g.inner x (P i) (P j) = if i = j then 1 else 0)
    (J : TangentSpace 𝓘(ℝ, E) x) (j : Fin (Module.finrank ℝ E)) :
    stretchPair h u x J J / 2 - stretchPair h u x (P j) (P j) / 2 =
      ∑ k, (g.inner x (P k) J - (if k = j then 1 else 0)) *
        ((stretchPair h u x (P k) J + stretchPair h u x (P k) (P j)) / 2) := by
  simp only [← ho, ← mul_div_assoc, sub_mul, mul_add, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, resolve_stretch g h u x P ho]
  have he : stretchPair h u x J (P j) = stretchPair h u x (P j) J := h.symm _ _ _
  rw [he]
  ring


omit [FiniteDimensional ℝ F] in
/-- Correct one summand of the energy trace, along one ray. -/
theorem jacobi_correction {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ c)
    (P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace 𝓘(ℝ, E) (c t))
    (hp : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞
      (fun t => TotalSpace.mk' E (c t) (P i t)))
    (ho : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ i, covDerivAlong g c (P i) t = 0) ∧
      ∀ i j, g.inner (c t) (P i t) (P j t) = if i = j then 1 else 0)
    (j : Fin (Module.finrank ℝ E)) (J : ∀ t, TangentSpace 𝓘(ℝ, E) (c t))
    (hj : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞ (fun t => TotalSpace.mk' E (c t) (J t)))
    (hd : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞
      (fun t => TotalSpace.mk' E (c t) (covDerivAlong g c J t)))
    (h0 : J 0 = P j 0) (hJ : covDerivAlong g c J 0 = 0) (ha : IsJacobiAt g c J 0) :
    let e := fun V : ∀ t, TangentSpace 𝓘(ℝ, E) (c t) =>
      fun t => stretchPair h u (c t) (V t) (V t) / 2
    let v := curveVelocity (I := 𝓘(ℝ, E)) c 0
    deriv (deriv (e J)) 0 = deriv (deriv (e (P j))) 0 -
      stretchPair h u (c 0) (riemannOp (LeviCivita g) (c 0) (J 0) v v) (J 0) := by
  intro e v
  let R := riemannOp (LeviCivita g) (c 0) (J 0) v v
  let f := fun k t => g.inner (c t) (P k t) (J t) - (if k = j then 1 else 0)
  let q := fun k t => (stretchPair h u (c t) (P k t) (J t) +
    stretchPair h u (c t) (P k t) (P j t)) / 2
  have hf (k) : ContDiff ℝ ∞ (f k) :=
    (contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp (smooth_pair g hc
      (V := P k) (W := J) (hp k).contMDiffOn hj.contMDiffOn))).sub contDiff_const
  have hq (k) : ContDiff ℝ ∞ (q k) :=
    ((smooth_stretch h hu hc (hp k) hj).add
      (smooth_stretch h hu hc (hp k) (hp j))).div_const _
  have hO := ho.self_of_nhds.2
  have ht (k) : deriv (deriv (fun t => f k t * q k t)) 0 =
      -(g.inner (c 0) (P k 0) R * stretchPair h u (c 0) (P k 0) (J 0)) := by
    obtain ⟨h₁, h₂⟩ := jacobi_coordinate g hc (hp k) hj hd (ho.mono fun _ b => b.1 k) hJ ha
    have hz : f k 0 = 0 := by simp only [f, h0, hO, sub_self]
    have he : deriv (f k) = deriv (fun t => g.inner (c t) (P k t) (J t)) :=
      deriv_sub_const_fun _
    rw [second_at_double_zero (hf k) (hq k) hz (by rw [he]; exact h₁), he, h₂, neg_mul]
    unfold q R
    rw [← h0, add_self_div_two]
  have he : (fun t => e J t - e (P j) t) =ᶠ[𝓝 (0 : ℝ)] fun t => ∑ k, f k t * q k t :=
    ho.mono fun t b => stretch_difference g h u (c t) (fun i => P i t) b.2 (J t) j
  have hs := he.deriv.deriv_eq
  have hE : ContDiff ℝ ∞ (e J) := (smooth_stretch h hu hc hj hj).div_const _
  have hP : ContDiff ℝ ∞ (e (P j)) := (smooth_stretch h hu hc (hp j) (hp j)).div_const _
  have hu' : deriv (fun t => e J t - e (P j) t) = fun t => deriv (e J) t - deriv (e (P j)) t :=
    funext fun t => deriv_fun_sub (hE.differentiable (by simp) t) (hP.differentiable (by simp) t)
  rw [hu', deriv_fun_sub ((contDiff_infty_iff_deriv.mp hE).2.differentiable (by simp) _)
    ((contDiff_infty_iff_deriv.mp hP).2.differentiable (by simp) _),
    second_trace (fun k t => f k t * q k t) (fun k => (hf k).mul (hq k))] at hs
  simp only [ht, Finset.sum_neg_distrib,
    resolve_stretch g h u (c 0) (fun k => P k 0) hO] at hs
  exact sub_eq_iff_eq_add.mp hs |>.trans (by rw [add_comm]; rfl)

end RicciFlow.HarmonicMaps

end

/-! # Polarization and the mixed derivative -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- Test a mixed derivative against any smooth target field. The
transverse direction needs zero covariant derivative only at the origin. -/
theorem transverse_pair {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (X : Cₛ^∞⟮𝓘(ℝ, F); F, (TangentSpace 𝓘(ℝ, F) : N → Type _)⟯)
    (Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hz : ∀ y w, g.inner y (Z y) w =
      h.inner (u y) (X (u y)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u y w))
    {f : ℝ → ℝ → M}
    (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (Function.uncurry f))
    (hs : covSnd g f (varFst (I := 𝓘(ℝ, E)) f) 0 0 = 0) :
    let k := fun s t => u (f s t)
    let x := f 0 0
    let v := varSnd (I := 𝓘(ℝ, E)) f 0 0
    let w := varFst (I := 𝓘(ℝ, E)) f 0 0
    let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x
    h.inner (u x) (X (u x)) (covSnd h k (varFst (I := 𝓘(ℝ, F)) k) 0 0) =
      g.inner x ((LeviCivita g).toFun Z.toFun x v) w -
      h.inner (u x) ((LeviCivita h).toFun X.toFun (u x) (L v)) (L w) := by
  intro k x v w L
  let S := varFst (I := 𝓘(ℝ, E)) f 0
  let W := varFst (I := 𝓘(ℝ, F)) k 0
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ (f 0) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hk : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ (Function.uncurry k) := hu.comp hf
  have hw (t) : W t = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (f 0 t) (S t) :=
    image_velocity hu (c := fun s => f s t) (hf.comp (contMDiff_id.prodMk contMDiff_const)) 0
  have dg := pair_rate g hc (V := fun t => Z (f 0 t)) (W := S) (Z.contMDiff.comp hc)
    ((surface_transverse_smooth hf).comp (contMDiff_const.prodMk contMDiff_id)) 0
  have dh := pair_rate h (c := k 0) (hu.comp hc) (V := fun t => X (k 0 t)) (W := W)
    (X.contMDiff.comp (hu.comp hc))
    ((surface_transverse_smooth hk).comp (contMDiff_const.prodMk contMDiff_id)) 0
  have he (t) : g.inner (f 0 t) (Z (f 0 t)) (S t) = h.inner (k 0 t) (X (k 0 t)) (W t) := by
    rw [hw, hz]
  have eq := dg.unique (dh.congr_of_eventuallyEq (Eventually.of_forall he))
  change covDerivAlong g (f 0) S 0 = 0 at hs
  rw [hs, map_zero, add_zero, covDerivAlong_restrict_eq_leviCivita g (f 0) (fun y => Z y)
    0 hc (Z.contMDiff.mdifferentiable (by simp) _),
    covDerivAlong_restrict_eq_leviCivita h (k 0) (fun y => X y) 0 (hu.comp hc)
    (X.contMDiff.mdifferentiable (by simp) _), hw] at eq
  have ht : mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (k 0) 0 (1 : ℝ) = L v :=
    image_velocity hu hc 0
  rw [ht] at eq
  rw [eq_sub_iff_add_eq, add_comm]
  exact eq.symm


theorem mixed_at_origin {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    {f : ℝ → ℝ → M}
    (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (Function.uncurry f))
    (hs : covSnd g f (varFst (I := 𝓘(ℝ, E)) f) 0 0 = 0) :
    let k := fun s t => u (f s t)
    let x := f 0 0
    let v := varSnd (I := 𝓘(ℝ, E)) f 0 0
    let w := varFst (I := 𝓘(ℝ, E)) f 0 0
    covSnd h k (varFst (I := 𝓘(ℝ, F)) k) 0 0 = mixedAcceleration g h u x v w := by
  intro k x v w
  let B := covSnd h k (varFst (I := 𝓘(ℝ, F)) k) 0 0
  let b := B - mixedAcceleration g h u x v w
  obtain ⟨X, _, hx⟩ :=
    CovariantDerivative.exists_contMDiffSection_eventuallyEq_tangentConstAt
      (I := 𝓘(ℝ, F)) (u x) b
  obtain ⟨Z, hz⟩ := smooth_flux g h hu (W := fun y => X (u y)) (X.contMDiff.comp hu)
  let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x
  let A := fun p q => g.inner x ((LeviCivita g).toFun Z.toFun x p) q -
    h.inner (u x) ((LeviCivita h).toFun X.toFun (u x) (L p)) (L q)
  have diag (p) : h.inner (u x) (X (u x)) (imageAcceleration g h u x p) = A p p :=
    acceleration_pair g h hu X Z hz x p
  have ha : h.inner (u x) (X (u x)) B = A v w := transverse_pair g h hu X Z hz hf hs
  let r := fun s t => f t s
  have hr : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (Function.uncurry r) :=
    hf.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hk : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ (Function.uncurry k) := hu.comp hf
  have ht : covSnd g r (varFst (I := 𝓘(ℝ, E)) r) 0 0 = 0 :=
    (covDerivAlong_varFst_eq_covDerivAlong_varSnd g f (hf.of_le (by simp)) 0 0).symm.trans hs
  have hb : h.inner (u x) (X (u x)) B = A w v := by
    have he : B = covFst h k (varSnd (I := 𝓘(ℝ, F)) k) 0 0 :=
      covDerivAlong_varFst_eq_covDerivAlong_varSnd h k (hk.of_le (by simp)) 0 0
    rw [he]
    exact transverse_pair g h hu X Z hz hr ht
  have hadd : A (v + w) (v + w) = A v v + A w w + A v w + A w v := by
    simp only [A, map_add, add_apply]
    ring
  have he : h.inner (u x) b b = 0 := by
    conv_lhs => arg 1; rw [← hx]
    change h.inner (u x) (X (u x)) (B - mixedAcceleration g h u x v w) = 0
    rw [map_sub, mixedAcceleration, map_smul, smul_eq_mul, map_sub, map_sub,
      diag, diag, diag, hadd, ← ha, ← hb]
    ring
  by_contra hne
  exact (h.pos (u x) b (sub_ne_zero.mpr hne)).ne' he

end RicciFlow.HarmonicMaps

end

/-! # Data on the two axes of a variation -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

theorem axis_velocity (x : M) (v : TangentSpace 𝓘(ℝ, E) x)
    {c : ℝ → M} (hc : c = maximalGeodesic g x v) :
    (curveVelocity (I := 𝓘(ℝ, E)) c 0 : E) = (v : E) := by
  subst c
  exact (launch_data g x v).2.2

omit [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem axis_acceleration (u : M → N) (x : M) (v : TangentSpace 𝓘(ℝ, E) x)
    {c : ℝ → M} (hc : c = maximalGeodesic g x v) :
    (covDerivAlong h (u ∘ c) (curveVelocity (I := 𝓘(ℝ, F)) (u ∘ c)) 0 : F) =
      (imageAcceleration g h u x v : F) := by
  subst c
  have he (y : N) (a : TangentSpace 𝓘(ℝ, F) y) (hy : y = u x) :
      (a : F) = ((hy ▸ a : TangentSpace 𝓘(ℝ, F) (u x)) : F) := by
    subst y
    rfl
  exact he _ _ (congrArg u (maximalGeodesic_zero g x v))

/-- Identify all terms in the derivative of the flux at the crossing. -/
theorem crossing_rate {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x)
    {f : ℝ → ℝ → M}
    (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (Function.uncurry f))
    (hv : f 0 = maximalGeodesic g x v)
    (hw : (fun s => f s 0) = maximalGeodesic g x w)
    (hs : covSnd g f (varFst (I := 𝓘(ℝ, E)) f) 0 0 = 0) :
    let k := fun s t => u (f s t)
    let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u x
    let B := mixedAcceleration g h u x v w
    HasDerivAt (surfaceFlux h k)
      (deriv (raySlope h k) 0 - h.inner (u x) B B +
        h.inner (u x) (L w) (riemannOp (LeviCivita h) (u x) (L w) (L v) (L v)) +
        h.inner (u x) (imageAcceleration g h u x v) (imageAcceleration g h u x w)) 0 := by
  intro k L B
  have hk : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ (Function.uncurry k) := hu.comp hf
  have hy : f 0 0 = x := (congrFun hv 0).trans (maximalGeodesic_zero g x v)
  let H := fun (y : M) (a b : E) (p q : F) =>
    let T := mixedAcceleration g h u y a b
    let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u y
    deriv (raySlope h k) 0 - h.inner (u y) T T +
      h.inner (u y) (D b) (riemannOp (LeviCivita h) (u y) (D b) (D a) (D a)) +
      h.inner (u y) p q
  have he := surface_second h hk
  have h₁ : varFst (I := 𝓘(ℝ, F)) k 0 0 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (f 0 0) (varFst (I := 𝓘(ℝ, E)) f 0 0) :=
    image_velocity hu (c := fun s => f s 0) (hf.comp (contMDiff_id.prodMk contMDiff_const)) 0
  have h₂ : varSnd (I := 𝓘(ℝ, F)) k 0 0 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (f 0 0) (varSnd (I := 𝓘(ℝ, E)) f 0 0) :=
    image_velocity hu (c := f 0) (hf.comp (contMDiff_const.prodMk contMDiff_id)) 0
  have hm : covSnd h k (varFst (I := 𝓘(ℝ, F)) k) 0 0 =
      mixedAcceleration g h u (f 0 0) (varSnd (I := 𝓘(ℝ, E)) f 0 0)
        (varFst (I := 𝓘(ℝ, E)) f 0 0) := mixed_at_origin g h hu hf hs
  dsimp only at he
  rw [hm, h₁, h₂] at he
  have hh : HasDerivAt (surfaceFlux h k)
      (H (f 0 0) (curveVelocity (I := 𝓘(ℝ, E)) (f 0) 0)
        (curveVelocity (I := 𝓘(ℝ, E)) (fun s => f s 0) 0)
        (covDerivAlong h (u ∘ f 0) (curveVelocity (I := 𝓘(ℝ, F)) (u ∘ f 0)) 0)
        (covDerivAlong h (u ∘ (fun s => f s 0))
          (curveVelocity (I := 𝓘(ℝ, F)) (u ∘ (fun s => f s 0))) 0)) 0 := he
  rw [axis_velocity g x v hv, axis_velocity g x w hw,
    axis_acceleration g h u x v hv, axis_acceleration g h u x w hw, hy] at hh
  exact hh

end RicciFlow.HarmonicMaps

end

/-! # The second derivative along a geodesic pencil -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

theorem corrected_ray {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x)
    {f : ℝ → ℝ → M}
    (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (Function.uncurry f))
    (hg : ∀ s, IsGeodesic g (f s))
    (hv : f 0 = maximalGeodesic g x v)
    (hw : (fun s => f s 0) = maximalGeodesic g x w)
    (hs : covSnd g f (varFst (I := 𝓘(ℝ, E)) f) 0 0 = 0)
    {c : ℝ → M} (hc : c = f 0)
    (P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace 𝓘(ℝ, E) (c t))
    (hp : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞
      (fun t => TotalSpace.mk' E (c t) (P i t)))
    (ho : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ i, covDerivAlong g c (P i) t = 0) ∧
      ∀ i j, g.inner (c t) (P i t) (P j t) = if i = j then 1 else 0)
    (j : Fin (Module.finrank ℝ E)) (hj : (P j 0 : E) = (w : E)) :
    deriv (raySlope h (fun s t => u (f s t))) 0 =
      deriv (deriv (fun t => stretchPair h u (c t) (P j t) (P j t) / 2)) 0 -
      stretchPair h u x (riemannOp (LeviCivita g) x w v v) w := by
  subst c
  let J := varFst (I := 𝓘(ℝ, E)) f 0
  let k := fun s t => u (f s t)
  have hk : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ (Function.uncurry k) := hu.comp hf
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ (f 0) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hj₀ : (J 0 : E) = (w : E) := axis_velocity g x w hw
  have hv₀ := axis_velocity g x v hv
  have hx : f 0 0 = x := (congrFun hv 0).trans (maximalGeodesic_zero g x v)
  have he : rayEnergy h k = fun t => stretchPair h u (f 0 t) (J t) (J t) / 2 := by
    funext t
    have hW : varFst (I := 𝓘(ℝ, F)) k 0 t =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (f 0 t) (J t) :=
      image_velocity hu (c := fun s => f s t) (hf.comp (contMDiff_id.prodMk contMDiff_const)) 0
    rw [rayEnergy, hW]
    rfl
  have hd : raySlope h k = deriv (rayEnergy h k) :=
    funext fun t => (ray_derivative h (f := k) (hk.of_le (by simp)) t).deriv.symm
  have hJ := surface_transverse_smooth hf
  have hD := cov_snd_smooth g f (varFst (I := 𝓘(ℝ, E)) f) hJ
  have ha : IsJacobiAt g (f 0) J 0 :=
    isJacobiAlong_varFst_of_isGeodesic g f (hf.of_le (by simp)) hg 0
  have hh := jacobi_correction g h hu hc P hp ho j J
    (hJ.comp (contMDiff_const.prodMk contMDiff_id))
    (hD.comp (contMDiff_const.prodMk contMDiff_id)) (hj₀.trans hj.symm) hs ha
  let H := fun (y : M) (a b : E) =>
    stretchPair h u y (riemannOp (LeviCivita g) y b a a) b
  have hr : H (f 0 0) (curveVelocity (I := 𝓘(ℝ, E)) (f 0) 0) (J 0) = H x v w := by
    rw [hj₀, hv₀, hx]
  rw [hd, he]
  exact hh.trans (congrArg (_ - ·) hr)

end RicciFlow.HarmonicMaps

end

/-! # Varying the foot of the geodesic -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

theorem launch_parallel {c : ℝ → M} {P : ∀ s, TangentSpace 𝓘(ℝ, E) (c s)}
    (hp : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞ (fun s => TotalSpace.mk' E (c s) (P s)))
    (h0 : covDerivAlong g c P 0 = 0) :
    let f := fun s => maximalGeodesic g (c s) (P s)
    covSnd g f (varFst (I := 𝓘(ℝ, E)) f) 0 0 = 0 := by
  intro f
  have hf : IsSmoothVariation (I := 𝓘(ℝ, E)) f := (launch_surface g hp).of_le (by simp)
  have ht (d : ℝ → M) (V : ∀ s, TangentSpace 𝓘(ℝ, E) (d s))
      (hd : d = c) (hv : ∀ s, (V s : E) = (P s : E)) :
      covDerivAlong g d V 0 = 0 := by
    subst d
    have he : V = P := funext hv
    rw [he, h0]
  refine (covDerivAlong_varFst_eq_covDerivAlong_varSnd g f hf 0 0).trans ?_
  exact ht (fun s => f s 0) (fun s => varSnd (I := 𝓘(ℝ, E)) f s 0)
    (funext fun s => maximalGeodesic_zero g _ _) (fun s => (launch_data g _ _).2.2)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] in
theorem launch_flux {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ c)
    (P : ∀ s, TangentSpace 𝓘(ℝ, E) (c s)) (s : ℝ) :
    surfaceFlux h (fun r t => u (maximalGeodesic g (c r) (P r) t)) s =
      h.inner (u (c s)) (imageAcceleration g h u (c s) (P s))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (c s) (curveVelocity (I := 𝓘(ℝ, E)) c s)) := by
  let f := fun r => maximalGeodesic g (c r) (P r)
  let k := fun r t => u (f r t)
  have he : (fun r => k r 0) = u ∘ c :=
    funext fun r => congrArg u (maximalGeodesic_zero g _ _)
  have hv : (varFst (I := 𝓘(ℝ, F)) k s 0 : F) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u (c s) (curveVelocity (I := 𝓘(ℝ, E)) c s) : F) := by
    refine Eq.trans (congrArg (fun d : ℝ → N =>
      (curveVelocity (I := 𝓘(ℝ, F)) d s : F)) he) ?_
    exact image_velocity hu hc s
  have ha : (covSnd h k (varSnd (I := 𝓘(ℝ, F)) k) s 0 : F) =
      (imageAcceleration g h u (c s) (P s) : F) :=
    axis_acceleration g h u (c s) (P s) rfl
  let H := fun (y : N) (a b : F) => h.inner y a b
  change H (k s 0) (covSnd h k (varSnd (I := 𝓘(ℝ, F)) k) s 0)
    (varFst (I := 𝓘(ℝ, F)) k s 0) = _
  rw [ha, hv, show k s 0 = u (c s) from congrFun he s]


theorem flux_trace {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (Z : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hz : ∀ y w, g.inner y (Z y) w =
      h.inner (u y) (mapTension g h u y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) u y w))
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x)
    {c : ℝ → M} (he : c = maximalGeodesic g x v)
    (P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace 𝓘(ℝ, E) (c t))
    (ho : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, g.inner (c t) (P i t) (P j t) =
      if i = j then 1 else 0) :
    HasDerivAt
      (fun s => ∑ i, surfaceFlux h (fun r t => u (maximalGeodesic g (c r) (P i r) t)) s)
      (g.inner x ((LeviCivita g).toFun Z.toFun x v) v) 0 := by
  subst c
  let c := maximalGeodesic g x v
  obtain ⟨hc, hg, hv⟩ := launch_data g x v
  have hd := source_derivative g Z hc hg
  let D := fun (y : M) (a : E) => g.inner y ((LeviCivita g).toFun Z.toFun y a) a
  have hd' : HasDerivAt (fun s => g.inner (c s) (Z (c s)) (curveVelocity (I := 𝓘(ℝ, E)) c s))
      (D (c 0) (curveVelocity (I := 𝓘(ℝ, E)) c 0)) 0 := hd
  have hx : c 0 = x := maximalGeodesic_zero g x v
  rw [axis_velocity g x v (show c = _ from rfl), hx] at hd'
  apply hd'.congr_of_eventuallyEq
  filter_upwards [ho] with s hs
  rw [hz, tension_frame g h hu (c s) (fun i => P i s) hs, map_sum, sum_apply]
  exact Finset.sum_congr rfl fun i _ => launch_flux g h hu hc (P i) s

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ F] in
theorem density_trace {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ c)
    (P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace 𝓘(ℝ, E) (c t))
    (hp : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞
      (fun t => TotalSpace.mk' E (c t) (P i t)))
    (ho : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, g.inner (c t) (P i t) (P j t) =
      if i = j then 1 else 0) :
    deriv (deriv (mapDensity g h u ∘ c)) 0 =
      ∑ j, deriv (deriv (fun t => stretchPair h u (c t) (P j t) (P j t) / 2)) 0 := by
  let e := fun j t => stretchPair h u (c t) (P j t) (P j t) / 2
  have he : mapDensity g h u ∘ c =ᶠ[𝓝 (0 : ℝ)] fun t => ∑ j, e j t := by
    filter_upwards [ho] with t ht
    rw [Function.comp_apply, density_frame g h u (c t) (fun j => P j t) ht, Finset.sum_div]
    rfl
  exact he.deriv.deriv_eq.trans (second_trace e fun j =>
    (smooth_stretch h hu hc (hp j) (hp j)).div_const _)

end RicciFlow.HarmonicMaps

end

/-! # Tracing the two-parameter formula -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Analysis.Elliptic

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

theorem ray_frames (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    let c := maximalGeodesic g x v
    ∃ P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace 𝓘(ℝ, E) (c t),
      (∀ i, (P i 0 : E) = (smoothOrthoFrame g x i x : E)) ∧
      (∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E).tangent ∞
        (fun t => TotalSpace.mk' E (c t) (P i t))) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (∀ i, covDerivAlong g c (P i) t = 0) ∧
        ∀ i j, g.inner (c t) (P i t) (P j t) = if i = j then 1 else 0 := by
  intro c
  have hx : c 0 = x := maximalGeodesic_zero g x v
  let V := fun i => smoothOrthoFrame g x i (c 0)
  have ho : ∀ i j, g.inner (c 0) (V i) (V j) = if i = j then 1 else 0 := by
    unfold V
    rw [hx]
    exact smoothOrthoFrame_orthonormal_at_center g x
  obtain ⟨P, he, hs, hp⟩ := frame_along g (launch_data g x v).1 V ho
  refine ⟨P, fun i => ?_, hs, hp⟩
  exact (he i : (P i 0 : E) = _).trans
    (congrArg (fun y => (smoothOrthoFrame g x i y : E)) hx)

theorem trace_balance {ι : Type*} [Fintype ι]
    (D : ι → ℝ) (H R A Q T : ι → ι → ℝ)
    (he : ∀ j, D j = ∑ i, (H i j - R i j - A i j + Q j i + T i j)) :
    (∑ i, ∑ j, H i j) = (∑ j, D j) - (∑ i, ∑ j, T i j) +
      (∑ i, ∑ j, A i j) + (∑ i, ∑ j, R i j) - ∑ i, ∑ j, Q i j := by
  rw [show (∑ j, D j) = _ from Finset.sum_congr rfl (fun j _ => he j), Finset.sum_comm
    (f := fun j i => H i j - R i j - A i j + Q j i + T i j)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => Q j i)]
  ring


/-- The spatial Bochner identity, including both curvature contractions
and the squared norm of the polarized second derivative. -/
theorem spatial_bochner : SpatialBochner g h := by
  intro u hu Z hz x n B hb V W A Y
  let c := fun i => maximalGeodesic g x (V i)
  choose P hP hp ho using fun i => ray_frames g x (V i)
  let f := fun j i s => maximalGeodesic g (c j s) (P j i s)
  let k := fun j i s t => u (f j i s t)
  have hf (j i) : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ (Function.uncurry (f j i)) :=
    launch_surface g (hp j i)
  have hv (j i) : f j i 0 = c i := by
    let launch := fun (y : M) (a : E) => maximalGeodesic g y a
    exact congrArg₂ launch (maximalGeodesic_zero g x (V j)) (hP j i)
  have hw (j i) : (fun s => f j i s 0) = c j := funext fun _ => maximalGeodesic_zero g _ _
  have hs (j i) : covSnd g (f j i) (varFst (I := 𝓘(ℝ, E)) (f j i)) 0 0 = 0 :=
    launch_parallel g (hp j i) ((ho j).self_of_nhds.1 i)
  let H := fun i j => deriv (deriv
    (fun t => stretchPair h u (c i t) (P i j t) (P i j t) / 2)) 0
  let R := fun i j => stretchPair h u x
    (riemannOp (LeviCivita g) x (V j) (V i) (V i)) (V j)
  let D := fun j => g.inner x ((LeviCivita g).toFun Z.toFun x (V j)) (V j)
  let S := fun i j => h.inner (u x) (A i j) (A i j)
  let Q := fun i j => h.inner (u x) (W i)
    (riemannOp (LeviCivita h) (u x) (W i) (W j) (W j))
  let T := fun i j => h.inner (u x) (imageAcceleration g h u x (V i))
    (imageAcceleration g h u x (V j))
  have hd (j i) : HasDerivAt (surfaceFlux h (k j i))
      (H i j - R i j - S i j + Q j i + T i j) 0 := by
    have he : deriv (raySlope h (k j i)) 0 = H i j - R i j :=
      corrected_ray g h hu x (V i) (V j) (hf j i) (fun s => (launch_data g _ _).2.1)
        (hv j i) (hw j i) (hs j i) (c := c i) (hv j i).symm (P i) (hp i) (ho i) j (hP i j)
    rw [← he]
    exact crossing_rate g h hu x (V i) (V j) (hf j i) (hv j i) (hw j i) (hs j i)
  have hD (j) : D j = ∑ i, (H i j - R i j - S i j + Q j i + T i j) := by
    have hsum : HasDerivAt (fun s => ∑ i, surfaceFlux h (k j i) s)
        (∑ i, (H i j - R i j - S i j + Q j i + T i j)) 0 :=
      HasDerivAt.fun_sum fun i _ => hd j i
    exact (flux_trace g h hu Z hz x (V j) (c := c j) rfl (P j)
      ((ho j).mono fun _ z => z.2)).unique hsum
  have hH : laplacianAt (stationaryMetricFamily g) 0 (mapDensity g h u) x =
      ∑ i, ∑ j, H i j := by
    rw [laplacian_rays g (smooth_density g h hu)]
    exact Finset.sum_congr rfl fun i _ =>
      density_trace g h hu (launch_data g x (V i)).1 (P i) (hp i) ((ho i).mono fun _ z => z.2)
  have hT : tensionSquared g h u x = ∑ i, ∑ j, T i j := by
    simp only [tensionSquared, mapTension, map_sum, sum_apply]
    exact Finset.sum_comm
  have hR : (∑ a, ricciTensor g x (Y a) (Y a)) = ∑ i, ∑ j, R i j :=
    (source_trace g h u x B hb).symm
  rw [hH, divergence_g_eq_smoothOrthoFrame_trace, hT, hR]
  exact trace_balance D H R S Q T hD

end RicciFlow.HarmonicMaps

end

/-! # One short smoothing hypothesis for smooth competition -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- The density inequality on every short solution now follows from curvature. -/
theorem density_control (hk : NonpositiveSectional h) :
    ∃ K : ℝ, 0 ≤ K ∧ DensityControl g h K := by
  exact control_from_spatial g h hk (spatial_bochner g h)

/-- Starting with a smooth competitor avoids the preliminary arc. -/
theorem bounded_smooth {K : ℝ} (ctl : DensityControl g h K) (reg : ShortSmoothing g h) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
      mapEnergy g h f ≤ D → ∃ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w ∧
        f.Homotopic w ∧ mapEnergy g h w ≤ mapEnergy g h f ∧ ∀ x, mapDensity g h w x ≤ C := by
  obtain ⟨B, hB, hv⟩ := scalar_majorant g
  refine ⟨max 0 (Real.exp (2 * K) * (B * D)), le_max_left _ _, fun f hf hD => ?_⟩
  have hw := smooth_density g h hf
  obtain ⟨v, hsol, hi, hend⟩ := hv ⟨_, hw.continuous⟩ hw (mapDensity_nonneg g h _)
  obtain ⟨w, hw', hh, hle, hd⟩ := restart_comparison g h ctl reg _ hf v hsol hi
  refine ⟨w, hw', hh, hle, fun x => ?_⟩
  exact (hd x).trans (le_trans (mul_le_mul_of_nonneg_left
    ((hend x).trans (mul_le_mul_of_nonneg_left hD hB)) (Real.exp_pos _).le)
      (le_max_right _ _))

variable [CompactSpace N] [Nonempty N]

/-- Take the infimum over smooth competitors from the beginning. -/
theorem attain_smooth [Nonempty M] (f₀ : C(M, N)) {K : ℝ}
    (ctl : DensityControl g h K) (reg : ShortSmoothing g h) :
    ∃ v : C(M, N), f₀.Homotopic v ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧
      ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w → f₀.Homotopic w →
        mapEnergy g h v ≤ mapEnergy g h w := by
  let S := {d : ℝ | ∃ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w ∧
    f₀.Homotopic w ∧ mapEnergy g h w = d}
  obtain ⟨w, hs, hh⟩ := exists_smooth_representative (E := E) (F := F) f₀
  have hS : S.Nonempty := ⟨_, w, hs, hh, rfl⟩
  have hB : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, _, rfl⟩
    exact integral_nonneg (mapDensity_nonneg g h v)
  obtain ⟨d, hd, hlim, hdS⟩ := exists_seq_tendsto_sInf hS hB
  choose f hf hclass he using hdS
  obtain ⟨C, hc, cap⟩ := bounded_smooth g h ctl reg (d 0)
  choose w hw hh hle hb using fun j => cap (f j) (hf j) ((he j).le.trans (hd (Nat.zero_le j)))
  obtain ⟨b, hpos, solve⟩ := reg C hc
  obtain ⟨P, hj⟩ := solve w hw hb
  have ht : b / 2 ∈ Ioo 0 b := ⟨half_pos hpos, half_lt_self hpos⟩
  let u := fun j => (P j).u (b / 2)
  have hu (j : ℕ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u j) := ((P j).interior_data _ ht).1
  have hbd (j : ℕ) (x : M) : mapDensity g h (u j) x ≤ Real.exp (2 * K * (b / 2)) * C :=
    finite_time_bound g ht.1.le _ (ctl (P j) (hw j) _ ht ht.1.le)
      (by simpa only [(P j).initial] using hb j) x
  obtain ⟨σ, v, hσ, hv, hvs, hE⟩ := compact_slices g h f₀ u hu
    (fun j => ((hclass j).trans (hh j)).trans ((P j).same_class _ (Ioo_subset_Icc_self ht)))
    hbd hj
  have hlow (j : ℕ) : mapEnergy g h (u j) ≤ d j :=
    ((P j).energy_le _ (Ioo_subset_Icc_self ht)).trans ((hle j).trans (he j).le)
  have hn : mapEnergy g h v ≤ sInf S :=
    le_of_tendsto_of_tendsto hE (hlim.comp hσ.tendsto_atTop)
      (Eventually.of_forall fun j => hlow (σ j))
  exact ⟨v, hv, hvs, fun z hz h₀ => hn.trans (csInf_le hB ⟨z, hz, h₀, rfl⟩)⟩

/-- Existence with smooth competition requires only the smooth-data short arcs
with uniform midpoint estimates. There is no target dimension restriction. -/
theorem exists_smooth_minimizer (f₀ : C(M, N)) (hk : NonpositiveSectional h)
    (reg : ShortSmoothing g h) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    let y := Classical.arbitrary N
    have he : f₀ = ContinuousMap.const M y := by ext x; exact isEmptyElim x
    obtain ⟨u, hu, hs, hτ, hmin⟩ := null_class_minimizer g h f₀ y
      (by rw [he])
    exact ⟨u, hu, hs, hτ, fun v hv _ => hmin v (hv.of_le (by simp))⟩
  | inr hM =>
    obtain ⟨_, _, ctl⟩ := density_control g h hk
    obtain ⟨v, hv, hs, hmin⟩ := attain_smooth g h f₀ ctl reg
    obtain ⟨C, hc⟩ := (isCompact_range (smooth_density g h hs).continuous).bddAbove
    obtain ⟨b, hp, sol⟩ := uniform_restart g h reg (max 0 C) (le_max_left _ _)
    obtain ⟨P⟩ := sol v hs fun x => (hc (mem_range_self x)).trans (le_max_right _ _)
    have ht : b / 2 ∈ Ioo 0 b := ⟨half_pos hp, half_lt_self hp⟩
    have hlocal : IsLocalMin (fun s => mapEnergy g h (P.u s)) (b / 2) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s h'
      exact (P.energy_le _ (Ioo_subset_Icc_self ht)).trans (hmin _ (P.interior_data s h').1
        (hv.trans (P.same_class s (Ioo_subset_Icc_self h'))))
    have htau := tension_zero_of_integral g h _ (P.interior_data _ ht).2.2
      (neg_eq_zero.mp ((P.energy_rate _ ht).deriv.symm.trans hlocal.deriv_eq_zero))
    exact ⟨P.u (b / 2), hv.trans (P.same_class _ (Ioo_subset_Icc_self ht)),
      (P.interior_data _ ht).1, htau,
      fun w hw h' => (P.energy_le _ (Ioo_subset_Icc_self ht)).trans (hmin w hw h')⟩

/-- For C¹ competition one preliminary arc for each competitor suffices. -/
theorem exists_minimizer_of_short_heat (f₀ : C(M, N)) (hk : NonpositiveSectional h)
    (start : FirstArc g h) (reg : ShortSmoothing g h) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v := by
  obtain ⟨u, hh, hu, ht, hm⟩ := exists_smooth_minimizer g h f₀ hk reg
  refine ⟨u, hh, hu, ht, fun v hv h' => ?_⟩
  obtain ⟨b, hb, ⟨P⟩⟩ := start v hv
  have hs : b / 2 ∈ Ioo 0 b := ⟨half_pos hb, half_lt_self hb⟩
  exact (hm _ (P.interior_data _ hs).1
    (h'.trans (P.same_class _ (Ioo_subset_Icc_self hs)))).trans
      (P.energy_le _ (Ioo_subset_Icc_self hs))

end RicciFlow.HarmonicMaps

end

/-! # Smooth approximation of values and first derivatives -/
noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap Function
open scoped Topology ContDiff Convolution

namespace RicciFlow.HarmonicMaps

variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

theorem average_limit {q : A → B} (hq : Continuous q) (φ : ℕ → ContDiffBump (0 : A))
    (ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (x : A) :
    Tendsto (fun p : ℕ × A => ((φ p.1).normed volume ⋆[lsmul ℝ ℝ, volume] q) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (q x)) := by
  exact ContDiffBump.convolution_tendsto_right (μ := volume) (ι := ℕ × A)
    (l := atTop ×ˢ 𝓝 x) (k := Prod.snd) (x₀ := x) (φ := fun p => φ p.1) (g := fun _ => q)
    (ht.comp tendsto_fst) (Eventually.of_forall fun _ => hq.aestronglyMeasurable)
    ((hq.tendsto x).comp tendsto_snd) tendsto_snd

omit [CompleteSpace B] in
theorem average_derivative {q : A → B} (hq : ContDiff ℝ 1 q) (hk : HasCompactSupport q)
    (φ : ContDiffBump (0 : A)) :
    fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] q) =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ q) := by
  funext y
  let L : ℝ →L[ℝ] B →L[ℝ] B := lsmul ℝ ℝ
  have he : L.precompR A = lsmul ℝ ℝ := by ext; rfl
  have h := (hk.hasFDerivAt_convolution_right (μ := volume) L
    (φ.continuous_normed (μ := volume)).locallyIntegrable hq y).fderiv
  rw [he] at h
  exact h

/-- Let the observation point move as the mollifier shrinks. -/
theorem moving_average {q : A → B} (hq : ContDiff ℝ 1 q) (hk : HasCompactSupport q) :
    ∃ w : ℕ → A → B, (∀ j, ContDiff ℝ ∞ (w j)) ∧
      ∀ x : A, Tendsto (fun p : ℕ × A => w p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (q x)) ∧
        Tendsto (fun p : ℕ × A => fderiv ℝ (w p.1) p.2)
          (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ q x)) := by
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let φ := fun n => (⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩ :
    ContDiffBump (0 : A))
  let μ : Measure A := volume
  let L : ℝ →L[ℝ] B →L[ℝ] B := lsmul ℝ ℝ
  let w := fun j => (φ j).normed μ ⋆[L, μ] q
  have ht : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Continuous (fderiv ℝ q) := hq.continuous_fderiv one_ne_zero
  refine ⟨w, fun j => ?_, fun x => ⟨?_, ?_⟩⟩
  · exact ((φ j).hasCompactSupport_normed (μ := μ)).contDiff_convolution_left L
      (φ j).contDiff_normed hq.continuous.locallyIntegrable
  · exact average_limit hq.continuous φ ht x
  · have he (j) : fderiv ℝ (w j) = ((φ j).normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ q) :=
      average_derivative hq hk (φ j)
    simp only [he]
    exact average_limit hd φ ht x

end RicciFlow.HarmonicMaps

end

/-! # A compactly supported extension and a compactness lemma -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

theorem uniform_eventually {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {P : ℕ → X → Prop} (h : ∀ x, ∀ᶠ p : ℕ × X in atTop ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ j in atTop, ∀ x, P j x := by
  have he : {p : ℕ × X | P p.1 p.2} ∈ (atTop : Filter ℕ) ×ˢ 𝓝ˢ (univ : Set X) :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun x _ => h x
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp he
  exact (show ∀ᶠ j in (atTop : Filter ℕ), j ∈ s from hs).mono fun j hj x =>
    hst (show (j, x) ∈ s ×ˢ t from
    ⟨hj, subset_of_mem_nhdsSet ht (mem_univ _)⟩)

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Cut off inside the source tube. Agreement on the embedded source
already gives equality of the restricted differentials. -/
theorem cutoff_extension {K U : Set A} (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    {v : A → B} (hv : ContDiffOn ℝ 1 v U) :
    ∃ q : A → B, ContDiff ℝ 1 q ∧ HasCompactSupport q ∧ EqOn q v K := by
  obtain ⟨V, hV, hkv, hcl, hc⟩ := exists_open_between_and_isCompact_closure hk ho hs
  obtain ⟨χ, hχ, _, hd, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    hV hk.isClosed hkv
  let q := fun y => χ y • v y
  have sub : tsupport q ⊆ closure V := by
    apply closure_mono
    rw [← hd]
    intro x hx
    exact fun hz => hx (by simp [q, show χ x = 0 from hz])
  refine ⟨q, contDiff_iff_contDiffAt.mpr fun y => ?_,
    hc.of_isClosed_subset (isClosed_tsupport _) sub, fun y hy => ?_⟩
  · by_cases hy : y ∈ closure V
    · exact hχ.contDiffAt.smul (hv.contDiffAt (ho.mem_nhds (hcl hy)))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@sub y) hy))
  · simp [q, (he y).mp hy]

end RicciFlow.HarmonicMaps

end

/-! # The differential of a moving approximation -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)]

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem moving_tangent {q : A → B} {w : ℕ → A → B}
    (ht : ∀ x : A, Tendsto (fun p : ℕ × A => w p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (q x)) ∧
      Tendsto (fun p : ℕ × A => fderiv ℝ (w p.1) p.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ q x)))
    {X : Type*} [TopologicalSpace X] {v : X → TangentBundle 𝓘(ℝ, A) A} (hv : Continuous v)
    (x : X) :
    Tendsto (fun p : ℕ × X => tangentMap 𝓘(ℝ, A) 𝓘(ℝ, B) (w p.1) (v p.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (tangentMap 𝓘(ℝ, A) 𝓘(ℝ, B) q (v x))) := by
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 x
  have hV := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, A)).continuous.comp hv
  have hy : Tendsto (fun p : ℕ × X => (p.1, (v p.2).1)) L (atTop ×ˢ 𝓝 (v x).1) :=
    tendsto_fst.prodMk ((hV.fst.tendsto x).comp tendsto_snd)
  have ha : Tendsto (fun p : ℕ × X => ((v p.2).2 : A)) L (𝓝 ((v x).2 : A)) :=
    (hV.snd.tendsto x).comp tendsto_snd
  have hb := (ht (v x).1).1.comp hy
  have hc := (ht (v x).1).2.comp hy
  have hd := (continuous_fst.clm_apply continuous_snd : Continuous
    (fun z : (A →L[ℝ] B) × A => z.1 z.2)).tendsto (fderiv ℝ q (v x).1, (v x).2)
  have he := hd.comp (hc.prodMk_nhds ha)
  have hf := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, B)).symm.continuous.tendsto _).comp
    (hb.prodMk_nhds he)
  simp only [tangentMap, mfderiv_eq_fderiv]
  exact hf


omit [T2Space M] [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ E] in
theorem moving_retraction {q : A → B} {w : ℕ → A → B} (hq : ContDiff ℝ 1 q)
    (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (ht : ∀ x : A, Tendsto (fun p : ℕ × A => w p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (q x)) ∧
      Tendsto (fun p : ℕ × A => fderiv ℝ (w p.1) p.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ q x)))
    {a : M → A} (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ a)
    {V : Set B} (ho : IsOpen V) {r : B → N} (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V)
    (hv : ∀ x, q (a x) ∈ V)
    (v : M → TangentBundle 𝓘(ℝ, E) M) (hc : Continuous v) (x : M) :
    Tendsto (fun p : ℕ × M => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (r ∘ w p.1 ∘ a) (v p.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (r ∘ q ∘ a) (v x))) := by
  let b := tangentMap 𝓘(ℝ, E) 𝓘(ℝ, A) a ∘ v
  have hb : Continuous b := (ha.continuous_tangentMap (by simp)).comp hc
  have he (f : A → B) (hf : ContDiff ℝ 1 f) (y : M) (hy : f (a (v y).1) ∈ V) :
      tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (r ∘ f ∘ a) (v y) =
        tangentMap 𝓘(ℝ, B) 𝓘(ℝ, F) r (tangentMap 𝓘(ℝ, A) 𝓘(ℝ, B) f (b y)) := by
    have df := (contMDiff_iff_contDiff.mpr hf).mdifferentiable one_ne_zero (a (v y).1)
    have dr := (hr.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp)
    have da := ha.mdifferentiable (by simp) (v y).1
    rw [tangentMap_comp_at _ dr (df.comp _ da), tangentMap_comp_at _ df da]
    rfl
  have hh := moving_tangent ht hb x
  rw [he q hq x (hv _)]
  have hm := tangent_continuous_on ho hr (tangentMap 𝓘(ℝ, A) 𝓘(ℝ, B) q (b x)) (hv _)
  apply (hm.tendsto.comp hh).congr'
  have hy : Tendsto (fun p : ℕ × M => (p.1, (b p.2).1)) (atTop ×ˢ 𝓝 x)
      (atTop ×ˢ 𝓝 (b x).1) :=
    tendsto_fst.prodMk (((FiberBundle.continuous_proj A (TangentSpace 𝓘(ℝ, A))).comp
      hb).tendsto x |>.comp tendsto_snd)
  filter_upwards [((ht (b x).1).1.comp hy).eventually (ho.mem_nhds (hv _))] with p hp
  exact (he (w p.1) ((hw p.1).of_le (by simp)) p.2 hp).symm

omit [FiniteDimensional ℝ F] in
theorem moving_density {u : ℕ → M → N} {f : M → N}
    (ht : ∀ (v : M → TangentBundle 𝓘(ℝ, E) M), Continuous v → ∀ x,
      Tendsto (fun p : ℕ × M => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (u p.1) (v p.2))
        (atTop ×ˢ 𝓝 x) (𝓝 (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) f (v x)))) (x : M) :
    Tendsto (fun p : ℕ × M => mapDensity g h (u p.1) p.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (mapDensity g h f x)) := by
  let v := fun i y => TotalSpace.mk' E y (smoothOrthoFrame g x i y)
  let e := fun (w : M → N) y =>
    (∑ i, let b := tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) w (v i y)
          h.inner b.1 b.2 b.2) / 2
  have he : Tendsto (fun p : ℕ × M => e (u p.1) p.2) (atTop ×ˢ 𝓝 x) (𝓝 (e f x)) := by
    apply Tendsto.div_const
    apply tendsto_finsetSum
    intro i _
    exact ((square_continuous h).tendsto _).comp
      (ht (v i) (smoothOrthoFrame_smooth g x i).continuous x)
  apply he.congr'
  filter_upwards [tendsto_snd.eventually
    (smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓘(ℝ, E)) x)] with p hp
  exact (density_frame g h _ _ _ (smoothOrthoFrame_orthonormal g x hp)).symm

end RicciFlow.HarmonicMaps

end

/-! # Approximate a C¹ competitor without losing energy -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

theorem compact_uniform {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace Y] {f : X → Y} (hf : Continuous f) {u : ℕ → X → Y}
    (ht : ∀ x, Tendsto (fun p : ℕ × X => u p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoUniformly u f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  apply uniform_eventually
  intro x
  have he := ((hf.tendsto x).comp tendsto_snd).dist (ht x)
  exact he.eventually (gt_mem_nhds (by simpa using hε))

variable [CompactSpace N] [Nonempty N]

/-- Retraction of mollified maps stays in the class, with uniform
convergence of energy densities on the whole source. -/
theorem smooth_competitors (f : C(M, N)) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f) :
    ∃ u : ℕ → C(M, N), (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u j)) ∧
      (∀ j, f.Homotopic (u j)) ∧
      TendstoUniformly (fun j => mapDensity g h (u j)) (mapDensity g h f) atTop := by
  rcases isEmpty_or_nonempty M with hm | hm
  · exact ⟨fun _ => f, fun _ x => isEmptyElim x, fun _ => ContinuousMap.Homotopic.refl _,
      Metric.tendstoUniformly_iff.mpr fun _ _ => Eventually.of_forall fun _ x => isEmptyElim x⟩
  obtain ⟨m, a, b, U, ha, _, _, ho, hu, hbs, hba⟩ :=
    exists_compact_embedding_and_retraction (E := E) (M := M)
  obtain ⟨n, e, r, V, he, _, _, hv, hV, hr, hre⟩ :=
    exists_compact_embedding_and_retraction (E := F) (M := N)
  let G := e ∘ f ∘ b
  have hg : ContDiffOn ℝ 1 G U :=
    contMDiffOn_iff_contDiffOn.mp (((he.of_le (by simp)).comp hf).comp_contMDiffOn
      (hbs.of_le (by simp)))
  obtain ⟨q, hq, hK, heq⟩ := cutoff_extension (isCompact_range ha.continuous) ho hu hg
  have hi (x) : q (a x) = e (f x) := by
    rw [heq (mem_range_self _)]
    simp only [G, Function.comp_apply, hba]
  have hid : r ∘ q ∘ a = f := funext fun x => by simp only [Function.comp_apply, hi, hre]
  obtain ⟨w, hw, ht⟩ := moving_average hq hK
  have hc : TendstoUniformly (fun j => w j ∘ a) (e ∘ f) atTop := by
    apply compact_uniform (he.continuous.comp f.continuous)
    intro x
    have he' := (ht (a x)).1.comp
      (tendsto_fst.prodMk ((ha.continuous.tendsto x).comp tendsto_snd) :
        Tendsto (fun p : ℕ × M => (p.1, a p.2)) (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (a x)))
    rw [hi] at he'
    exact he'
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_range he.continuous).exists_thickening_subset_open hv hV
  obtain ⟨l, hl⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.mp hc δ hδ)
  have hnear (j : ℕ) (x : M) : dist (w (j + l) (a x)) (e (f x)) < δ :=
    (dist_comm _ _).trans_lt (hl _ (Nat.le_add_left l j) x)
  have hm (j x) : w (j + l) (a x) ∈ V :=
    hsub (Metric.mem_thickening_iff.mpr ⟨_, mem_range_self (f x), hnear j x⟩)
  have hs (j : ℕ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (r ∘ w (j + l) ∘ a) := fun x =>
    (hr.contMDiffAt (hv.mem_nhds (hm j x))).comp x
      (((contMDiff_iff_contDiff.mpr (hw _)).comp ha).contMDiffAt)
  let u : ℕ → C(M, N) := fun j => ⟨_, (hs j).continuous⟩
  refine ⟨u, hs, fun j => homotopic_of_tube he.continuous hr.continuousOn hre hδ hsub
    f (u j) (w (j + l) ∘ a) ((hw _).continuous.comp ha.continuous) (fun _ => rfl) (hnear j), ?_⟩
  have hn (x : M) : q (a x) ∈ V := by rw [hi]; exact hV (mem_range_self _)
  have he' := moving_density g h (u := fun j => r ∘ w j ∘ a) (f := r ∘ q ∘ a)
    (moving_retraction hq hw ht ha hv hr hn)
  rw [hid] at he'
  have ht' := compact_uniform (u := fun j => mapDensity g h (r ∘ w j ∘ a))
    (density_continuous g h hf) he'
  exact Metric.tendstoUniformly_iff.mpr fun ε hε =>
    (tendsto_add_atTop_nat l).eventually (Metric.tendstoUniformly_iff.mp ht' ε hε)

end RicciFlow.HarmonicMaps

end

/-! # Smooth competition suffices for the full minimum -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [CompactSpace N] [Nonempty N]

local instance energyMeasurable : MeasurableSpace M := borel M
local instance energyBorel : BorelSpace M := ⟨rfl⟩

/-- Smooth maps in the same class approximate the energy of a C¹ map. -/
theorem approximate_energy (f : C(M, N)) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f) :
    ∃ u : ℕ → C(M, N), (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u j)) ∧
      (∀ j, f.Homotopic (u j)) ∧
      Tendsto (fun j => mapEnergy g h (u j)) atTop (𝓝 (mapEnergy g h f)) := by
  obtain ⟨u, hu, hh, ht⟩ := smooth_competitors g h f hf
  let d : ℕ → C(M, ℝ) := fun j =>
    ⟨_, density_continuous g h ((hu j).of_le (by simp))⟩
  let e : C(M, ℝ) := ⟨_, density_continuous g h hf⟩
  have hd : Tendsto d atTop (𝓝 e) := ContinuousMap.tendsto_iff_tendstoUniformly.mpr ht
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact ⟨u, hu, hh,
    ((integrateDensity (riemannianVolumeMeasure 𝓘(ℝ, E) M g)).continuous.tendsto
      e).comp hd⟩

theorem compare_of_smooth (f₀ u : C(M, N))
    (hm : ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w → f₀.Homotopic w →
      mapEnergy g h u ≤ mapEnergy g h w)
    (f : C(M, N)) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f) (hh : f₀.Homotopic f) :
    mapEnergy g h u ≤ mapEnergy g h f := by
  obtain ⟨w, hw, he, ht⟩ := approximate_energy g h f hf
  exact ge_of_tendsto ht (Eventually.of_forall fun j => hm _ (hw j) (hh.trans (he j)))

/-- The only heat hypothesis concerns smooth starting maps. -/
theorem exists_minimizer_of_smoothing (f₀ : C(M, N)) (hk : NonpositiveSectional h)
    (reg : ShortSmoothing g h) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v := by
  obtain ⟨u, hh, hu, ht, hm⟩ := exists_smooth_minimizer g h f₀ hk reg
  exact ⟨u, hh, hu, ht, compare_of_smooth g h f₀ u hm⟩


/-- For a given smooth harmonic map no heat existence is required. -/
theorem harmonic_minimum_c1 [NeZero (Module.finrank ℝ F)] (hk : NonpositiveSectional h)
    {u : C(M, N)} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (ht : ∀ x, mapTension g h u x = 0)
    (v : C(M, N)) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v) (hh : u.Homotopic v) :
    mapEnergy g h u ≤ mapEnergy g h v := by
  exact compare_of_smooth g h u u (fun _ hw h' =>
    smooth_minimum g h hk hu ht hw h') v hv hh

end RicciFlow.HarmonicMaps

end

/-! # Second derivatives along rays -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A time velocity in the model space is the ordinary derivative. -/
theorem model_speed (c : ℝ → B) (t : ℝ) :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, B) c t (1 : ℝ) : B) = deriv c t := by
  rw [mfderiv_eq_fderiv]
  rfl

/-- The two terms in the second derivative of a smooth composition. -/
theorem twice_curve {P : B → B} {c : ℝ → B} (hc : ContDiff ℝ ∞ c)
    (hp : ContDiffAt ℝ ∞ P (c 0)) :
    deriv (deriv (P ∘ c)) 0 = fderiv ℝ (fderiv ℝ P) (c 0) (deriv c 0) (deriv c 0) +
      fderiv ℝ P (c 0) (deriv (deriv c) 0) := by
  have h1 := hc.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv c) :=
    ((hc.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := (1 : ℝ)))).differentiable (by simp)
  have hh := (hp.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt (by simp)
  have hd := (hh.hasFDerivAt.comp_hasDerivAt 0 (h1 0).hasDerivAt).clm_apply
    (h2 0).hasDerivAt
  apply HasDerivAt.deriv
  apply hd.congr_of_eventuallyEq
  filter_upwards [hc.continuous.continuousAt
    ((hp.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))]
    with t ht
  change ContDiffAt ℝ 1 P (c t) at ht
  exact ((ContDiffAt.differentiableAt ht (by simp)).hasFDerivAt.comp_hasDerivAt t
    (h1 t).hasDerivAt).deriv

/-- Test an acceleration against a continuous linear functional. -/
theorem linear_acceleration {c : ℝ → B} (hc : ContDiff ℝ ∞ c) (l : B →L[ℝ] ℝ) :
    deriv (deriv (l ∘ c)) 0 = l (deriv (deriv c) 0) := by
  have eq : deriv (l ∘ c) = l ∘ deriv c := funext fun t =>
    (l.hasFDerivAt.comp_hasDerivAt t (hc.differentiable (by simp) t).hasDerivAt).deriv
  rw [eq]
  have h2 : Differentiable ℝ (deriv c) :=
    ((hc.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := (1 : ℝ)))).differentiable (by simp)
  exact (l.hasFDerivAt.comp_hasDerivAt 0 (h2 0).hasDerivAt).deriv


/-- Twice differentiate the last variable of a smooth family, then set it to zero. -/
theorem smooth_acceleration {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {k : A → ℝ → B} {p : A} (hk : ContDiffAt ℝ ∞ (Function.uncurry k) (p, 0)) :
    ContDiffAt ℝ ∞ (fun z => deriv (deriv (k z)) 0) p := by
  have aux {f : A → ℝ → B} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (p, 0)) :
      ContDiffAt ℝ ∞ (Function.uncurry (fun z => deriv (f z))) (p, 0) := by
    let L := ContinuousLinearMap.inr ℝ A ℝ
    have hs := (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply (contDiffAt_const (c := L 1))
    apply hs.congr_of_eventuallyEq
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hz
    have h : HasDerivAt (fun t : ℝ => (z.1,t)) (L 1) z.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2 h).deriv
  exact (aux (aux hk)).comp p (contDiffAt_id.prodMk contDiffAt_const)

end RicciFlow.HarmonicMaps

end

/-! # The target Hessian without coordinates -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


section

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N]

/-- Write a differential into a vector space in its ordinary linear coordinates. -/
def pushVector (e : N → B) (y : N) : TangentSpace 𝓘(ℝ, F) y →L[ℝ] B :=
  mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) e y

end

/-- Evaluate the Euclidean acceleration on one target geodesic. -/
def bending (e : N → B) (y : N) (v : F) : B :=
  deriv (deriv (e ∘ maximalGeodesic h y v)) 0

/-- Separate the Hessian of a scalar observation from the curve acceleration. -/
theorem observed_acceleration {f : N → ℝ} (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f)
    {c : ℝ → N} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ c) :
    let v := curveVelocity (I := 𝓘(ℝ, F)) c
    deriv (deriv (f ∘ c)) 0 =
      h.inner (c 0) ((LeviCivita h).toFun (gradFun h f) (c 0) (v 0)) (v 0) +
      h.inner (c 0) (gradFun h f (c 0)) (covDerivAlong h c v 0) := by
  have h2 := (hc.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt (x := 0)
  have hx := gradFun_contMDiff_total h hf
  have hd := inner_deriv_at (by norm_num : (1 : ℕ∞ω) ≤ 2) h c (fun r => gradFun h f (c r))
    (fun r => mfderiv 𝓘(ℝ) 𝓘(ℝ, F) c r (1 : ℝ)) 0 h2
    (chartRepAt_differentiableAt_of_total_contMDiffAt
      ((hx.comp hc).of_le (by simp)).contMDiffAt)
    (differentiableAt_chartRepAt_curveVelocity h2)
  rw [covDerivAlong_restrict_eq_leviCivita h c (gradFun h f) 0 hc
    (hx.mdifferentiable (by simp) _)] at hd
  refine HasDerivAt.deriv (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  rw [← model_speed, image_velocity hf hc]
  exact (inner_gradFun h f (c t) _).symm

variable [NeZero (Module.finrank ℝ F)] [CompactSpace N]

/-- Each observation of the bending is the covariant Hessian on that vector. -/
theorem bending_test {e : N → B} (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (l : B →L[ℝ] ℝ) (y : N) (v : F) :
    l (bending h e y v) =
      h.inner y ((LeviCivita h).toFun (gradFun h (l ∘ e)) y v) v := by
  let c := maximalGeodesic h y v
  obtain ⟨hc, hg, hv⟩ := launch_data h y v
  have h2 := (hc.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt (x := 0)
  have hf := (contMDiff_iff_contDiff.mpr (l.contDiff (n := ∞))).comp he
  have eq := observed_acceleration h hf hc
  dsimp only at eq
  erw [covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 h c 0 h2 (hg 0),
    map_zero, add_zero] at eq
  let H := fun (x : N) (w : F) => h.inner x ((LeviCivita h).toFun (gradFun h (l ∘ e)) x w) w
  refine (linear_acceleration (contMDiff_iff_contDiff.mp (he.comp hc)) l).symm.trans (eq.trans ?_)
  change H (c 0) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) c 0 (1 : ℝ)) = H y v
  exact congrArg₂ H (maximalGeodesic_zero h y v) hv


/-- Degree two homogeneity holds even when the embedding changes lengths. -/
theorem bending_scale {e : N → B} (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (y : N) (v : F) (t : ℝ) : bending h e y (t • v) = t ^ 2 • bending h e y v := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro l
  rw [map_smul, bending_test h he, bending_test h he]
  change h.inner y ((LeviCivita h).toFun (gradFun h (l ∘ e)) y
    (t • (v : TangentSpace 𝓘(ℝ, F) y))) (t • (v : TangentSpace 𝓘(ℝ, F) y)) = _
  erw [map_smul, map_smul, map_smul, smul_apply, sq, mul_smul]

/-- The full second order chain rule, with the acceleration in its correct fiber. -/
theorem embedded_acceleration {e : N → B} (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    {c : ℝ → N} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ c) :
    let v := curveVelocity (I := 𝓘(ℝ, F)) c
    deriv (deriv (e ∘ c)) 0 = bending h e (c 0) (v 0) +
      pushVector (F := F) e (c 0) (covDerivAlong h c v 0) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro l
  have hf := (contMDiff_iff_contDiff.mpr (l.contDiff (n := ∞))).comp he
  erw [map_add, bending_test h he, ← linear_acceleration (contMDiff_iff_contDiff.mp (he.comp hc))]
  refine (observed_acceleration h hf hc).trans (congrArg (_ + ·) ?_)
  rw [inner_gradFun, mfderiv_comp _ (l.hasMFDerivAt.mdifferentiableAt)
    (he.mdifferentiable (by simp) _), l.hasMFDerivAt.mfderiv]
  rfl

end RicciFlow.HarmonicMaps

end

/-! # The force throughout the tube -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


variable {V : Set B} {e : N → B} {r : B → N}

open DifferentialGeometry.Geometry.Riemannian.Exponential

omit [FiniteDimensional ℝ F] in
/-- The differential of the retraction is smooth in the point and the vector. -/
theorem retract_lift (ho : IsOpen V) (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V)
    (p : B × B) (hp : p.1 ∈ V) :
    ContMDiffAt 𝓘(ℝ, B × B) 𝓘(ℝ, F).tangent ∞
      (fun z : B × B => TotalSpace.mk' F (r z.1) (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) r z.1 z.2)) p := by
  let k := (tangentBundleModelSpaceDiffeomorph 𝓘(ℝ, B) ⊤).symm
  have hk : ContMDiffAt 𝓘(ℝ, B × B) 𝓘(ℝ, B).tangent ∞ (fun z : B × B => k z) p := by
    let I := (𝓘(ℝ, B).prod 𝓘(ℝ, B))
    have hi := I.contMDiffOn_symm (n := ∞)
    rw [I.range_eq_univ] at hi
    exact k.contMDiff.contMDiffAt.comp p (hi.contMDiffAt (by simp))
  have hu := ho.uniqueMDiffOn (I := 𝓘(ℝ, B))
  have hc := hr.contMDiffOn_tangentMapWithin (by simp : ∞ + 1 ≤ ∞) hu
  have hn := (ho.preimage (FiberBundle.continuous_proj B (TangentSpace 𝓘(ℝ, B)))).mem_nhds
    (show k p ∈ (fun z : TangentBundle 𝓘(ℝ, B) B => z.1) ⁻¹' V from hp)
  apply ((hc.contMDiffAt hn).comp p hk).congr_of_eventuallyEq
  filter_upwards [hk.continuousAt hn] with q hq
  exact (tangentMapWithin_eq_tangentMap (p := k q) (hu _ hq)
    ((hr.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp))).symm

/-- Correct the ordinary Laplacian by the negative Hessian in the lifted direction. -/
def tubeForce (e : N → B) (r : B → N) (z a : B) : B :=
  -bending h e (r z) (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) r z a)

variable [NeZero (Module.finrank ℝ F)] [CompactSpace N]

/-- Smoothness uses joint dependence on geodesic initial data, twice differentiated
in the time variable. No regularity of the retraction outside the tube is needed. -/
theorem tube_force_smooth (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (p : B × B) (hp : p.1 ∈ V) :
    ContDiffAt ℝ ∞ (Function.uncurry (tubeForce h e r)) p := by
  let k := fun (z : B × B) => e ∘ maximalGeodesic h (r z.1) (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) r z.1 z.2)
  suffices ContDiffAt ℝ ∞ (Function.uncurry k) (p, 0) from (smooth_acceleration this).neg
  have hf := contMDiffAt_iff_contDiffAt.mpr
    (contDiffAt_fst (𝕜 := ℝ) (p := (p, (0 : ℝ))) (n := ∞))
  have hs := contMDiffAt_iff_contDiffAt.mpr
    (contDiffAt_snd (𝕜 := ℝ) (p := (p, (0 : ℝ))) (n := ∞))
  have hd := (retract_lift ho hr p hp).comp (p, (0 : ℝ)) hf
  have hv : ContMDiffAt 𝓘(ℝ, (B × B) × ℝ) 𝓘(ℝ, F).tangent ∞
      (fun z : (B × B) × ℝ => TotalSpace.mk' F (r z.1.1)
        (z.2 • mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) r z.1.1 z.1.2)) (p, 0) :=
    hs.smul_bundle (V := TangentSpace 𝓘(ℝ, F) (M := N)) hd
  unfold Function.uncurry k
  simp_rw [Function.comp_apply, ← expMap_smul]
  exact contMDiffAt_iff_contDiffAt.mp ((he.comp (exp_data h).2.1).contMDiffAt.comp _ hv)

/-- The force is quadratic on every line in the derivative variable. -/
theorem tube_force_scale (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e) (z a : B) (t : ℝ) :
    tubeForce h e r z (t • a) = t ^ 2 • tubeForce h e r z a := by
  unfold tubeForce
  erw [map_smul, bending_scale h he, smul_neg]

end RicciFlow.HarmonicMaps

end

/-! # The defect on projected data -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)


variable {V : Set B} {e : N → B} {r : B → N}

open DifferentialGeometry.Geometry.Riemannian.Exponential

/-- The right side of the heat equation for the difference from the projection,
before taking the trace. -/
def defectTerm (P : B → B) (Q : B → B → B) (p : B × B) : B :=
  Q p.1 p.2 - fderiv ℝ P p.1 (Q p.1 p.2) + fderiv ℝ (fderiv ℝ P) p.1 p.2 p.2

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem projection_smooth (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (z : B) (hz : z ∈ V) :
    ContDiffAt ℝ ∞ (e ∘ r) z :=
  contMDiffAt_iff_contDiffAt.mp (he.contMDiffAt.comp z (hr.contMDiffAt (ho.mem_nhds hz)))

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- The velocity after projection is the embedding of the retracted velocity. -/
theorem projection_speed (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (z : B) (hz : z ∈ V) (a : B) :
    fderiv ℝ (e ∘ r) z a =
      pushVector (F := F) e (r z) (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) r z a) := by
  have eq := mfderiv_comp z (he.mdifferentiable (by simp) (r z))
    ((hr.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at eq
  exact DFunLike.congr_fun eq a


/-- Differentiating the left inverse removes the retraction from the force. -/
theorem force_embedded (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (hv : range e ⊆ V)
    (hid : ∀ y, r (e y) = y) (y : N) (v : F) :
    tubeForce h e r (e y) (pushVector (F := F) e y v) = -bending h e y v := by
  have hd := (hr.contMDiffAt (ho.mem_nhds (hv (mem_range_self y)))).mdifferentiableAt (by simp)
  have eq := mfderiv_comp y hd (he.mdifferentiable (by simp) y)
  let A := fun (f : N → N) => (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) f y v : F)
  have hi : A (r ∘ e) = v := by
    rw [show r ∘ e = id from funext hid]
    unfold A
    rw [mfderiv_id]
    rfl
  have hw : (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, F) r (e y) (pushVector (F := F) e y v) : F) = v :=
    (congrArg (fun T => (T v : F)) eq.symm).trans hi
  exact congrArg Neg.neg (congrArg₂ (bending h e) (hid y) hw)

variable [NeZero (Module.finrank ℝ F)] [CompactSpace N]

/-- Differentiate the fixed curve twice. Its acceleration cancels the force. -/
theorem defect_embedded (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (hv : range e ⊆ V)
    (hid : ∀ y, r (e y) = y) (y : N) (v : F) :
    defectTerm (e ∘ r) (tubeForce h e r) (e y, pushVector (F := F) e y v) = 0 := by
  let c := maximalGeodesic h y v
  obtain ⟨hc, _, hv0⟩ := launch_data h y v
  have h0 : (e ∘ c) 0 = e y := congrArg e (maximalGeodesic_zero h y v)
  have h1 : deriv (e ∘ c) 0 = pushVector (F := F) e y v := by
    rw [← model_speed, image_velocity he hc]
    exact congrArg₂ (fun (q : N) (w : F) => pushVector (F := F) e q w)
      (maximalGeodesic_zero h y v) hv0
  have hp := projection_smooth ho he hr _ (hv (mem_range_self y))
  have eq := twice_curve (contMDiff_iff_contDiff.mp (he.comp hc)) (P := e ∘ r) (by rwa [h0])
  rw [show (e ∘ r) ∘ (e ∘ c) = e ∘ c from funext fun t => congrArg e (hid (c t)),
    h0, h1] at eq
  unfold defectTerm
  dsimp only
  rw [force_embedded h ho he hr hv hid, map_neg]
  rw [sub_neg_eq_add, add_assoc, add_comm (fderiv ℝ (e ∘ r) (e y) _)]
  exact neg_add_eq_zero.mpr eq


/-- For every ambient pair, the defect vanishes at its projected pair. -/
theorem defect_projected (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (hv : range e ⊆ V)
    (hid : ∀ y, r (e y) = y) (z : B) (hz : z ∈ V) (a : B) :
    defectTerm (e ∘ r) (tubeForce h e r) ((e ∘ r) z, fderiv ℝ (e ∘ r) z a) = 0 := by
  rw [projection_speed ho he hr z hz]
  exact defect_embedded h ho he hr hv hid _ _

end RicciFlow.HarmonicMaps

end

/-! # A compact estimate for the squared error -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

variable {V : Set B} {P : B → B} {Q : B → B → B}

/-- Use compactness of the original pairs and their projections. There is no
convexity requirement on the tube, even between the two points being compared. -/
theorem defect_control (hp : ∀ z ∈ V, ContDiffAt ℝ ∞ P z) (hv : MapsTo P V V)
    (hq : ∀ p : B × B, p.1 ∈ V → ContDiffAt ℝ ∞ (Function.uncurry Q) p)
    (he : ∀ z ∈ V, ∀ a, defectTerm P Q (P z, fderiv ℝ P z a) = 0)
    {S : Set (B × B)} (hs : IsCompact S) (hm : ∀ p ∈ S, p.1 ∈ V) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ S, ‖defectTerm P Q p‖ ≤
      L * max ‖p.1 - P p.1‖ ‖p.2 - fderiv ℝ P p.1 p.2‖ := by
  let k := fun p : B × B => (P p.1, fderiv ℝ P p.1 p.2)
  have hk (p : B × B) (h : p.1 ∈ V) : ContDiffAt ℝ ∞ k p := by
    have h1 := hp _ h
    have h2 := h1.fderiv_right (by simp : ∞ + 1 ≤ ∞)
    exact (h1.comp p contDiffAt_fst).prodMk
      ((h2.comp p contDiffAt_fst).clm_apply contDiffAt_snd)
  have ht := hs.union (hs.image_of_continuousOn (f := k) fun p h =>
    (hk _ (hm _ h)).continuousAt.continuousWithinAt)
  have hd : LocallyLipschitzOn (S ∪ k '' S) (defectTerm P Q) := by
    intro p h
    have hz : p.1 ∈ V := by
      rcases h with h | ⟨q, hq', rfl⟩
      · exact hm _ h
      · exact hv (hm _ hq')
    have h1 := (hp _ hz).fderiv_right (by simp : ∞ + 1 ≤ ∞)
    have h2 := h1.fderiv_right (by simp : ∞ + 1 ≤ ∞)
    have hf : ContDiffAt ℝ ∞ (defectTerm P Q) p :=
      ((hq p hz).sub ((h1.comp p contDiffAt_fst).clm_apply (hq p hz))).add
        (((h2.comp p contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd)
    obtain ⟨L, T, hT, hL⟩ := (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨L, T, mem_nhdsWithin_of_mem_nhds hT, hL⟩
  obtain ⟨L, hL⟩ := hd.exists_lipschitzOnWith_of_compact ht
  refine ⟨L, L.coe_nonneg, fun p h => ?_⟩
  have hb := hL.norm_sub_le (Or.inl h) (Or.inr (mem_image_of_mem k h))
  rw [show defectTerm P Q (k p) = 0 from he _ (hm _ h) _, sub_zero, Prod.norm_def] at hb
  exact hb

/-- Complete the square in the derivative error. -/
theorem absorb_gradient {w v R : B} {L : ℝ} (hl : 0 ≤ L)
    (hR : ‖R‖ ≤ L * max ‖w‖ ‖v‖) :
    2 * inner ℝ w R ≤ 2 * ‖v‖ ^ 2 + (2 * L + L ^ 2) * ‖w‖ ^ 2 := by
  have hu := hR.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))) hl)
  have hi := (real_inner_le_norm w R).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  nlinarith [sq_nonneg (L * ‖w‖ - ‖v‖), sq_nonneg ‖v‖]

/-- An ambient scalar function vanishing exactly on the fixed set. -/
def barrier (P : B → B) (z : B) : ℝ := inner ℝ (z - P z) (z - P z)

/-- Its differential, kept linear to commute with the trace. -/
def barrierRate (P : B → B) (z : B) : B →L[ℝ] ℝ :=
  (2 : ℝ) • (innerSL ℝ (z - P z)).comp (ContinuousLinearMap.id ℝ B - fderiv ℝ P z)

theorem barrier_derivative {c : ℝ → B} {t : ℝ} {v : B} (hc : HasDerivAt c v t)
    (hp : ContDiffAt ℝ ∞ P (c t)) :
    HasDerivAt (barrier P ∘ c) (barrierRate P (c t) v) t := by
  have hd := hc.sub ((hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hc)
  have h := hd.inner ℝ hd
  rw [real_inner_comm _ (v - _), ← two_mul] at h
  exact h


theorem barrier_second {c : ℝ → B} (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ (P ∘ c)) :
    let w := c - P ∘ c
    deriv (deriv (barrier P ∘ c)) 0 =
      2 * ‖deriv w 0‖ ^ 2 + 2 * inner ℝ (w 0) (deriv (deriv w) 0) := by
  let w := c - P ∘ c
  have h : ContDiff ℝ ∞ w := hc.sub hd
  have h1 := h.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv w) :=
    ((h.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := (1 : ℝ)))).differentiable (by simp)
  have eq : deriv (barrier P ∘ c) = fun s => 2 * inner ℝ (w s) (deriv w s) := by
    funext s
    have he := ((h1 s).hasDerivAt.inner ℝ (h1 s).hasDerivAt).deriv
    rw [real_inner_comm _ (deriv w s), ← two_mul] at he
    exact he
  rw [eq, (((h1 0).hasDerivAt.inner ℝ (h2 0).hasDerivAt).const_mul 2).deriv,
    real_inner_self_eq_norm_sq, mul_add, add_comm]

/-- The time rate from a single direction costs at most the second spatial
derivative and a bounded multiple of the barrier itself. -/
theorem barrier_ray {c : ℝ → B} (hc : ContDiff ℝ ∞ c) (hp : ∀ t, ContDiffAt ℝ ∞ P (c t))
    {L : ℝ} (hl : 0 ≤ L) (hR : ‖defectTerm P Q (c 0, deriv c 0)‖ ≤
      L * max ‖c 0 - P (c 0)‖ ‖deriv c 0 - fderiv ℝ P (c 0) (deriv c 0)‖) :
    barrierRate P (c 0) (deriv (deriv c) 0 + Q (c 0) (deriv c 0)) ≤
      deriv (deriv (barrier P ∘ c)) 0 + (2 * L + L ^ 2) * barrier P (c 0) := by
  have hd : ContDiff ℝ ∞ (P ∘ c) := contDiff_iff_contDiffAt.mpr fun t =>
    (hp t).comp t hc.contDiffAt
  have d (k : ℝ → B) (hk : ContDiff ℝ ∞ k) : Differentiable ℝ (deriv k) :=
    ((hk.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := (1 : ℝ)))).differentiable (by simp)
  have hw : deriv (c - P ∘ c) = deriv c - deriv (P ∘ c) :=
    funext fun t => deriv_sub (hc.differentiable (by simp) t) (hd.differentiable (by simp) t)
  have hi := absorb_gradient hl hR
  rw [barrier_second hc hd]
  rw [hw, deriv_sub (d c hc 0) (d _ hd 0), twice_curve hc (hp 0), Pi.sub_apply,
    ((hp 0).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (hc.differentiable (by simp) 0).hasDerivAt |>.deriv]
  change 2 * inner ℝ (c 0 - P (c 0))
    (deriv (deriv c) 0 + Q (c 0) (deriv c 0) -
      fderiv ℝ P (c 0) (deriv (deriv c) 0 + Q (c 0) (deriv c 0))) ≤ _
  unfold defectTerm at hi
  rw [barrier, real_inner_self_eq_norm_sq]
  simp only [Pi.sub_apply, Function.comp_apply, map_add, inner_sub_right,
    inner_add_right] at hi ⊢
  linarith only [hi]

end RicciFlow.HarmonicMaps

end

/-! # Heat in a vector space over a closed source -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

variable {V : Set B} {P : B → B} {Q : B → B → B}

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)


/-- The trace of the squared differential, without a factor of one half. -/
def flatTrace (u : M → B) (x : M) : ℝ :=
  ∑ i, ‖pushVector (F := E) u x (smoothOrthoFrame g x i x)‖ ^ 2

/-- Ordinary heat plus a quadratic term in each orthonormal direction. Time outside
the closed interval can be filled by repeating the initial map. -/
structure AmbientArc (V : Set B) (Q : B → B → B) (f : C(M, B)) (b : ℝ) where
  u : ℝ → C(M, B)
  initial : u 0 = f
  inside : ∀ t x, u t x ∈ V
  slices : ∀ t, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (u t)
  joint : ContinuousOn (fun z : ℝ × M => u z.1 z.2) (Icc 0 b ×ˢ univ)
  spatial : ContinuousOn (fun z : ℝ × TangentBundle 𝓘(ℝ, E) M =>
    pushVector (F := E) (u z.1) z.2.1 z.2.2) (Icc 0 b ×ˢ univ)
  regular : ∀ p : ℝ × M, p.1 ∈ Ioo 0 b →
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, B) ∞ (fun z : ℝ × M => u z.1 z.2) p
  equation : ∀ t ∈ Ioo 0 b, ∀ x, deriv (fun s => u s x) t =
    ∑ i, let c := u t ∘ maximalGeodesic g x (smoothOrthoFrame g x i x)
         deriv (deriv c) 0 + Q (c 0) (deriv c 0)

variable [NeZero (Module.finrank ℝ E)] [T2Space M]

omit [T2Space M] in
/-- Work in any orthonormal basis, including the one from a nearby center. -/
theorem flat_trace_frame (u : M → B) (x : M)
    (A : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) x)
    (ha : ∀ i j, g.inner x (A i) (A j) = if i = j then 1 else 0) :
    flatTrace g u x = ∑ i, ‖pushVector (F := E) u x (A i)‖ ^ 2 := by
  let L := pushVector (F := E) u x
  let D := ((innerSL ℝ).comp L).flip.comp L
  have ht := orthonormal_basis_bilin_trace g x D (fun i => smoothOrthoFrame g x i x)
    (smoothOrthoFrame_orthonormal_at_center g x)
  unfold flatTrace
  simp_rw [← real_inner_self_eq_norm_sq]
  exact ht.trans (orthonormal_basis_bilin_trace g x D A ha).symm

variable {g} {f : C(M, B)} {b : ℝ} (Y : AmbientArc g V Q f b)

/-- The centered frames need not vary continuously with the center. Freeze the
center locally before applying joint continuity of the spatial derivative. -/
theorem AmbientArc.trace_cont :
    ContinuousOn (fun p : ℝ × M => flatTrace g (Y.u p.1) p.2) (Icc 0 b ×ˢ univ) := by
  intro p hp
  let W := fun (i : Fin (Module.finrank ℝ E)) (z : ℝ × M) =>
    pushVector (F := E) (Y.u z.1) z.2 (smoothOrthoFrame g p.2 i z.2)
  have hw (i) : ContinuousOn (W i) (Icc 0 b ×ˢ univ) :=
    Y.spatial.comp (continuous_fst.prodMk
      ((smoothOrthoFrame_smooth g p.2 i).continuous.comp continuous_snd)).continuousOn
      (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have hs : ContinuousOn (fun z => ∑ i, ‖W i z‖ ^ 2) (Icc 0 b ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ => (hw i).norm.pow 2
  apply (hs p hp).congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto p)
    (smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓘(ℝ, E)) p.2))] with z hz
  exact flat_trace_frame g (Y.u z.1) z.2 _ (smoothOrthoFrame_orthonormal g p.2 hz)

variable [CompactSpace M]

/-- On one closed slab the values and directional derivatives lie in a single
compact set inside the domain of the equation. -/
theorem AmbientArc.pair_compact [FiniteDimensional ℝ B] :
    ∃ S : Set (B × B), IsCompact S ∧ (∀ p ∈ S, p.1 ∈ V) ∧
    ∀ t ∈ Icc 0 b, ∀ x i, let c := Y.u t ∘ maximalGeodesic g x (smoothOrthoFrame g x i x)
                          (c 0, deriv c 0) ∈ S := by
  have hk := (isCompact_Icc (a := 0) (b := b)).prod (isCompact_univ (X := M))
  obtain ⟨D, hd⟩ := hk.exists_bound_of_continuousOn Y.trace_cont
  let T := (fun p : ℝ × M => Y.u p.1 p.2) '' (Icc 0 b ×ˢ univ)
  refine ⟨T ×ˢ Metric.closedBall 0 (Real.sqrt D),
    (hk.image_of_continuousOn Y.joint).prod (isCompact_closedBall _ _), ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, hq⟩ := hp.1
    exact hq ▸ Y.inside q.1 q.2
  intro t ht x i
  let v := smoothOrthoFrame g x i x
  let c := maximalGeodesic g x v
  have h0 : c 0 = x := maximalGeodesic_zero g x v
  obtain ⟨hc, _, hv⟩ := launch_data g x v
  have he : deriv (Y.u t ∘ c) 0 = pushVector (F := E) (Y.u t) x v := by
    rw [← model_speed, image_velocity (Y.slices t) hc]
    exact congrArg₂ (fun (q : M) (w : E) => pushVector (F := E) (Y.u t) q w) h0 hv
  refine ⟨⟨(t, c 0), ⟨ht, mem_univ _⟩, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖deriv (Y.u t ∘ c) 0‖ ≤ _
  rw [he]
  apply Real.le_sqrt_of_sq_le
  have hu : flatTrace g (Y.u t) x ≤ D :=
    (le_abs_self _).trans (hd (t, x) ⟨ht, mem_univ _⟩)
  exact le_trans (Finset.single_le_sum (f := fun j =>
    ‖pushVector (F := E) (Y.u t) x (smoothOrthoFrame g x j x)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hu

end RicciFlow.HarmonicMaps

end

/-! # Invariance by scalar comparison -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

variable {V : Set B} {P : B → B} {Q : B → B → B}

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {g} {f : C(M, B)} {b : ℝ} (Y : AmbientArc g V Q f b)

/-- Fixed-point error is smooth wherever the projection is. -/
theorem barrier_smooth {z : B} (hp : ContDiffAt ℝ ∞ P z) :
    ContDiffAt ℝ ∞ (barrier P) z :=
  (contDiffAt_id.sub hp).inner ℝ (contDiffAt_id.sub hp)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- Sum the scalar inequalities in one frame. -/
theorem AmbientArc.barrier_inequality (hp : ∀ z ∈ V, ContDiffAt ℝ ∞ P z)
    {L : ℝ} (hl : 0 ≤ L) (t : ℝ) (ht : t ∈ Ioo 0 b) (x : M)
    (hR : ∀ i, let c := Y.u t ∘ maximalGeodesic g x (smoothOrthoFrame g x i x)
               ‖defectTerm P Q (c 0, deriv c 0)‖ ≤
                 L * max ‖c 0 - P (c 0)‖ ‖deriv c 0 - fderiv ℝ P (c 0) (deriv c 0)‖) :
    deriv (fun s => barrier P (Y.u s x)) t ≤
      laplacianAt (stationaryMetricFamily g) 0 (barrier P ∘ Y.u t) x +
        Module.finrank ℝ E * (2 * L + L ^ 2) * barrier P (Y.u t x) := by
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (barrier P ∘ Y.u t) := fun y =>
    (contMDiffAt_iff_contDiffAt.mpr (barrier_smooth (hp _ (Y.inside t y)))).comp y
      (Y.slices t).contMDiffAt
  have hf : ContDiffAt ℝ ∞ (fun s => Y.u s x) t :=
    contMDiffAt_iff_contDiffAt.mp ((Y.regular (t, x) ht).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const))
  have hd := barrier_derivative (hf.differentiableAt (by simp)).hasDerivAt (hp _ (Y.inside t x))
  erw [hd.deriv, Y.equation t ht x, map_sum, laplacian_rays g hw]
  rw [mul_assoc (Module.finrank ℝ E : ℝ)]
  have he (A : ℝ) : (Module.finrank ℝ E : ℝ) * A =
      ∑ _i : Fin (Module.finrank ℝ E), A := by simp
  rw [he, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let v := smoothOrthoFrame g x i x
  let c := maximalGeodesic g x v
  have hc := contMDiff_iff_contDiff.mp ((Y.slices t).comp (launch_data g x v).1)
  have hh := barrier_ray hc (P := P) (Q := Q) (fun s => hp _ (Y.inside t (c s))) hl (hR i)
  rw [show (Y.u t ∘ c) 0 = Y.u t x from congrArg (Y.u t) (maximalGeodesic_zero g x v)] at hh
  dsimp only
  rw [Function.comp_apply, maximalGeodesic_zero]
  exact hh

/-- An arbitrary smooth projection suffices. The constant need only work for
this one solution, and the comparison starts from zero. -/
theorem AmbientArc.fixed [FiniteDimensional ℝ B] (hb : 0 < b)
    (hp : ∀ z ∈ V, ContDiffAt ℝ ∞ P z) (hv : MapsTo P V V)
    (hq : ∀ p : B × B, p.1 ∈ V → ContDiffAt ℝ ∞ (Function.uncurry Q) p)
    (he : ∀ z ∈ V, ∀ a, defectTerm P Q (P z, fderiv ℝ P z a) = 0)
    (h0 : ∀ x, P (f x) = f x) (t : ℝ) (ht : t ∈ Icc 0 b) (x : M) :
    P (Y.u t x) = Y.u t x := by
  obtain ⟨S, hs, hm, hc⟩ := Y.pair_compact
  obtain ⟨L, hl, hL⟩ := defect_control hp hv hq he hs hm
  let C := (Module.finrank ℝ E : ℝ) * (2 * L + L ^ 2)
  let w := fun s => barrier P ∘ Y.u s
  have hw : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc 0 b ×ˢ univ) :=
    fun p h => (barrier_smooth (hp _ (Y.inside p.1 p.2))).continuousAt.comp_continuousWithinAt
      (f := fun z : ℝ × M => Y.u z.1 z.2)
      (Y.joint p h)
  have hinit (y : M) : w 0 y ≤ 0 := by simp [w, barrier, Y.initial, h0]
  have small (d : ℝ) (hd : d ∈ Ioo 0 b) : w d x = 0 := by
    have hi {s : ℝ} (h : s ∈ Ioo 0 d) : s ∈ Ioo 0 b := ⟨h.1, h.2.trans hd.2⟩
    have sub : IsHeatPotSubsolutionOn (RealTimeInterval.closed 0 d hd.1.le)
        (stationaryMetricFamily g) (fun _ _ => 2 * (C / 2)) w := by
      refine ⟨fun p h => ?_, hw.mono (Set.prod_mono (Icc_subset_Icc_right hd.2.le) Subset.rfl),
        fun s _ y => ?_, fun s h y => ?_, fun s h y => ?_⟩
      · exact ((contMDiffAt_iff_contDiffAt.mpr (barrier_smooth (hp _ (Y.inside p.1 p.2)))).comp
          p (Y.regular p (hi h.1))).contMDiffWithinAt
      · exact (contMDiffAt_iff_contDiffAt.mpr (barrier_smooth (hp _ (Y.inside s y)))).comp y
          (Y.slices s).contMDiffAt
      · have hf : ContDiffAt ℝ ∞ (fun a => Y.u a y) s :=
          contMDiffAt_iff_contDiffAt.mp ((Y.regular (s, y) (hi h)).comp s
            (contMDiffAt_id.prodMk contMDiffAt_const))
        exact ((barrier_smooth (hp _ (Y.inside s y))).comp s hf).differentiableAt (by simp)
      · rw [show 2 * (C / 2) = C by ring]
        exact Y.barrier_inequality hp hl s (hi h) y (fun i =>
          hL _ (hc s ⟨h.1.le, (hi h).2.le⟩ y i))
    have h := finite_time_bound g hd.1.le w sub hinit x
    rw [mul_zero] at h
    exact le_antisymm h (real_inner_self_nonneg)
  have : (𝓝[Ioo 0 b] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hb.ne])
  have ha : ContinuousOn (fun s => w s x) (Icc 0 b) :=
    hw.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h, mem_univ _⟩)
  have hz : w t x = 0 := tendsto_nhds_unique ((ha t ht).mono Ioo_subset_Icc_self)
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun d hd => (small d hd).symm))
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hz)).symm

end RicciFlow.HarmonicMaps

end

/-! # Reading the intrinsic equation from ambient heat -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

variable [NeZero (Module.finrank ℝ F)] [CompactSpace N]

variable {V : Set B} {e : N → B} {r : B → N}

open DifferentialGeometry.Geometry.Riemannian.Exponential

/-- In one source direction the force removes exactly the bending, leaving the
embedded covariant acceleration. -/
theorem corrected_acceleration (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (hv : range e ⊆ V)
    (hid : ∀ y, r (e y) = y)
    {u : M → N} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    let c := (e ∘ u) ∘ maximalGeodesic g x v
    deriv (deriv c) 0 + tubeForce h e r (c 0) (deriv c 0) =
      pushVector (F := F) e (u x) (imageAcceleration g h u x v) := by
  let k := u ∘ maximalGeodesic g x v
  have hk : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ k := hu.comp (launch_data g x v).1
  let A := curveVelocity (I := 𝓘(ℝ, F)) k
  have eq : deriv (e ∘ k) 0 = pushVector (F := F) e (k 0) (A 0) := by
    rw [← model_speed, image_velocity he hk]
    rfl
  change deriv (deriv (e ∘ k)) 0 + tubeForce h e r (e (k 0)) (deriv (e ∘ k) 0) = _
  erw [eq, force_embedded h ho he hr hv hid (k 0) (A 0), embedded_acceleration h he hk]
  rw [add_comm, neg_add_cancel_left]
  exact congrArg₂ (fun (y : N) (w : F) => pushVector (F := F) e y w)
    (congrArg u (maximalGeodesic_zero g x v)) (axis_acceleration g h u x v rfl)

variable {g h} {f : C(M, B)} {b : ℝ} (Y : AmbientArc g V (tubeForce h e r) f b)

/-- Only on the interior do we differentiate the identity between the two maps. -/
theorem AmbientArc.intrinsic (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (hv : range e ⊆ V)
    (hid : ∀ y, r (e y) = y)
    (hi : ∀ y, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) e y))
    {u : ℝ → C(M, N)} (hu : ∀ t, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u t))
    (hw : ∀ p : ℝ × M, p.1 ∈ Ioo 0 b →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun z : ℝ × M => u z.1 z.2) p)
    (hy : ∀ t ∈ Ioo 0 b, (Y.u t : M → B) = e ∘ u t)
    (t : ℝ) (ht : t ∈ Ioo 0 b) (x : M) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => u s x) t (1 : ℝ) = mapTension g h (u t) x := by
  have hc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F) ∞ (fun s => u s x) t :=
    (hw (t, x) ht).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  have heq : (fun s => Y.u s x) =ᶠ[𝓝 t] e ∘ (fun s => u s x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact congrFun (hy s hs) x
  have eq := Y.equation t ht x
  rw [heq.deriv_eq, ← model_speed, mfderiv_comp t (he.mdifferentiable (by simp) _)
    (hc.mdifferentiableAt (by simp)), hy t ht] at eq
  apply hi (u t x)
  unfold mapTension
  rw [map_sum]
  refine eq.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact corrected_acceleration g h ho he hr hv hid (hu t) x _


/-- Reconstruct a heat arc, including continuity of the full tangent map at
both ends. The formula for its midpoint is retained for derivative estimates. -/
theorem AmbientArc.readback [FiniteDimensional ℝ B]
    (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (hv : range e ⊆ V)
    (hid : ∀ y, r (e y) = y)
    (hi : ∀ y, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) e y))
    (hb : 0 < b) {w : C(M, N)} (hf : (f : M → B) = e ∘ w) :
    ∃ A : HeatArc g h w b, ∀ t, (A.u t : M → N) = r ∘ Y.u t := by
  have hu (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (r ∘ Y.u t) := fun x =>
    (hr.contMDiffAt (ho.mem_nhds (Y.inside t x))).comp x (Y.slices t).contMDiffAt
  let u : ℝ → C(M, N) := fun t => ⟨_, (hu t).continuous⟩
  have hw (p : ℝ × M) (ht : p.1 ∈ Ioo 0 b) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun q : ℝ × M => u q.1 q.2) p :=
    (hr.contMDiffAt (ho.mem_nhds (Y.inside p.1 p.2))).comp p (Y.regular p ht)
  have hy (t) (ht : t ∈ Ioo 0 b) : (Y.u t : M → B) = e ∘ u t := by
    refine funext fun x => (Y.fixed hb (projection_smooth ho he hr)
      (fun z _ => hv (mem_range_self (r z))) (tube_force_smooth h ho he hr)
      (defect_projected h ho he hr hv hid) ?_ t (Ioo_subset_Icc_self ht) x).symm
    intro y
    simp [hf, hid]
  refine ⟨⟨u, ?_, ?_, ?_, hw, Y.intrinsic ho he hr hv hid hi hu hw hy⟩, fun _ => rfl⟩
  · ext x
    change r (Y.u 0 x) = w x
    rw [Y.initial, hf, Function.comp_apply, hid]
  · exact hr.continuousOn.comp Y.joint (fun _ _ => Y.inside _ _)
  · let T := fun z : ℝ × TangentBundle 𝓘(ℝ, E) M => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, B) (Y.u z.1) z.2
    have ha : ContinuousOn T (Icc 0 b ×ˢ univ) := by
      have ha : ContinuousOn (fun z : ℝ × TangentBundle 𝓘(ℝ, E) M => Y.u z.1 z.2.1)
          (Icc 0 b ×ˢ univ) := Y.joint.comp (continuous_fst.prodMk
        ((FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) (M := M))).comp
          continuous_snd)).continuousOn (fun _ hz => ⟨hz.1, mem_univ _⟩)
      exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, B)).symm.continuous.comp_continuousOn
        (ha.prodMk Y.spatial)
    have heq (z : ℝ × TangentBundle 𝓘(ℝ, E) M) :
        tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (u z.1) z.2 = tangentMap 𝓘(ℝ, B) 𝓘(ℝ, F) r (T z) :=
      tangentMap_comp_at z.2
        ((hr.contMDiffAt (ho.mem_nhds (Y.inside z.1 z.2.1))).mdifferentiableAt (by simp))
        ((Y.slices z.1).mdifferentiable (by simp) _)
    simp_rw [heq]
    exact fun z hz => (tangent_continuous_on ho hr (T z)
      (Y.inside z.1 z.2.1)).comp_continuousWithinAt (ha z hz)

end RicciFlow.HarmonicMaps

end

/-! # One time for a whole density ball -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

variable [CompactSpace N]

variable {V : Set B} {e : N → B} {r : B → N}

open DifferentialGeometry.Geometry.Riemannian.Exponential

/-- Measure expansion on the compact unit tangent bundle and then rescale. -/
theorem embedding_bound (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (y : N) (v : TangentSpace 𝓘(ℝ, F) y),
      ‖pushVector (F := F) e y v‖ ^ 2 ≤ D * h.inner y v v := by
  let A := fun p : MetricUnitTangent h => pushVector (F := F) e p.val.1 p.val.2
  have hc : Continuous A := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, B)).continuous.snd.comp
    ((he.continuous_tangentMap (by simp)).comp continuous_subtype_val)
  obtain ⟨D, hd⟩ := (metricUnit_compact h).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨D ^ 2, sq_nonneg _, fun y v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hp := h.pos y v hv
  let s := Real.sqrt (h.inner y v v)
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hss : s ^ 2 = h.inner y v v := Real.sq_sqrt hp.le
  have hut : h.inner y (s⁻¹ • v) (s⁻¹ • v) = 1 := by
    rw [metric_smul2, ← hss]
    field_simp
  let p : MetricUnitTangent h := ⟨⟨y, s⁻¹ • v⟩, hut⟩
  have hb : ‖pushVector (F := F) e y (s⁻¹ • v)‖ ≤ D := hd p (mem_univ _)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs,
    inv_mul_le_iff₀ hs] at hb
  rw [← hss, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb _

/-- The embedded trace is bounded by twice the density times the squared
expansion constant. This step comes before choosing the lifetime. -/
theorem flat_trace_bound (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (C : ℝ) (hc : 0 ≤ C) : ∃ D : ℝ, 0 ≤ D ∧ ∀ u : M → N,
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u → ∀ x, mapDensity g h u x ≤ C →
      flatTrace g (e ∘ u) x ≤ D := by
  obtain ⟨D, hd, hD⟩ := embedding_bound h he
  refine ⟨D * (2 * C), by positivity, fun u hu x hx => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show 2 * mapDensity g h u x ≤ 2 * C by gcongr) hd)
  unfold mapDensity
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold pushVector
  rw [mfderiv_comp x (he.mdifferentiable (by simp) _) (hu.mdifferentiable (by simp) x)]
  exact hD (u x) _

end RicciFlow.HarmonicMaps

end

/-! # Transfer of all spatial derivatives -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]


variable {V : Set B} {e : N → B} {r : B → N}

open DifferentialGeometry.Geometry.Riemannian.Exponential

/-- Only the ambient output itself is differentiated, in fixed source plots. -/
def AmbientBounds (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (u : ℕ → C(M, B)) : Prop :=
  ∀ (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) (_ : IsOpen U)
    (a : EuclideanSpace ℝ (Fin m) → M),
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ a U →
    ∀ (k : ℕ) (K : Set (EuclideanSpace ℝ (Fin m))), IsCompact K → K ⊆ U →
      ∃ D : ℝ, ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ k (u j ∘ a) x‖ ≤ D

/-- Replace finitely many separate bounds by one number at least one. -/
theorem finite_envelope {α : Type*} (q : ℕ → α → ℝ)
    (hq : ∀ i, ∃ C : ℝ, ∀ x, q i x ≤ C) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ k, ∀ x, q i x ≤ C := by
  induction k with
  | zero =>
    obtain ⟨C, h⟩ := hq 0
    refine ⟨max 1 C, le_max_left _ _, fun i hi x => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi]
    exact le_max_of_le_right (h _)
  | succ k ih =>
    obtain ⟨A, ha, hA⟩ := ih
    obtain ⟨C, h⟩ := hq (k + 1)
    refine ⟨max A C, ha.trans (le_max_left _ _), fun i hi x => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact le_max_of_le_right (h _)
    · exact le_max_of_le_left (hA i (Nat.le_of_lt_succ hi) x)

/-- Chain rule estimates on open sets. Both the plot and the target observation
may lack any smooth extension across their boundaries. -/
theorem compose_bounds {A D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {U K : Set A} (hu : IsOpen U) (hk : K ⊆ U)
    (ho : IsOpen V) {T : Set B} (ht : IsCompact T) (hv : T ⊆ V)
    {ψ : B → D} (hh : ContDiffOn ℝ ∞ ψ V)
    {u : ℕ → A → B} (hs : ∀ j, ContDiffOn ℝ ∞ (u j) U)
    (hm : ∀ j, MapsTo (u j) U T)
    (hb : ∀ i : ℕ, ∃ C : ℝ, ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ i (u j) x‖ ≤ C) (k : ℕ) :
    ∃ C : ℝ, ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ k (ψ ∘ u j) x‖ ≤ C := by
  have hf (i : ℕ) : ContinuousOn (iteratedFDeriv ℝ i ψ) T := fun x hx =>
    ((hh.contDiffAt (ho.mem_nhds (hv hx))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  obtain ⟨C, _, hC⟩ := finite_envelope (fun i (y : T) => ‖iteratedFDeriv ℝ i ψ y.val‖)
    (fun i => by
      obtain ⟨d, hd⟩ := ht.exists_bound_of_continuousOn (hf i)
      exact ⟨d, fun y => hd _ y.property⟩) k
  obtain ⟨R, hr', hR⟩ := finite_envelope
    (fun i (p : ℕ × K) => ‖iteratedFDeriv ℝ i (u p.1) p.2.val‖) (fun i => by
      obtain ⟨d, hd⟩ := hb i
      exact ⟨d, fun p => hd _ _ p.2.property⟩) k
  refine ⟨(k.factorial : ℝ) * C * R ^ k, fun j x hx => ?_⟩
  have hy := hm j (hk hx)
  rw [← iteratedFDerivWithin_of_isOpen k hu (hk hx)]
  refine norm_iteratedFDerivWithin_comp_le hh (hs j) (by simp) ho.uniqueDiffOn hu.uniqueDiffOn
    (fun _ h => hv (hm j h)) (hk hx) ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i ho (hv hy)]
    exact hC i hi ⟨_, hy⟩
  · intro i hi hi'
    rw [iteratedFDerivWithin_of_isOpen i hu (hk hx)]
    exact (hR i hi' (j, ⟨x, hx⟩)).trans (le_self_pow₀ hr' (by omega))

variable [CompactSpace N]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- Retraction restores every smooth observation of the intrinsic slice. -/
theorem ambient_to_spatial (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (hv : range e ⊆ V)
    {Y : ℕ → C(M, B)} {u : ℕ → C(M, N)} (hs : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (Y j))
    (hy : ∀ j x, Y j x ∈ range e) (hu : ∀ j, (u j : M → N) = r ∘ Y j)
    (hb : AmbientBounds E Y) : SpatialBounds E F u := by
  intro m n U hU a φ ha hφ k K hK hk
  have hh := contMDiffOn_iff_contDiffOn.mp (hφ.comp_contMDiffOn hr)
  have hf (j) := contMDiffOn_iff_contDiffOn.mp ((hs j).comp_contMDiffOn ha)
  obtain ⟨C, hC⟩ := compose_bounds hU hk ho (isCompact_range he.continuous) hv hh hf
    (fun j x _ => hy j (a x)) (fun i => hb m U hU a ha i K hK hk) k
  refine ⟨C, fun j x hx => ?_⟩
  rw [hu j]
  exact hC j x hx

end RicciFlow.HarmonicMaps

end

/-! # Cutting off only in the value variable -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

variable {V : Set B} {P : B → B} {Q : B → B → B}

/-- Globalize the coefficients without changing their exact homogeneity.
The two nested compact neighborhoods leave room for the extension by zero. -/
theorem quadratic_cutoff [FiniteDimensional ℝ B]
    (ho : IsOpen V) {K : Set B} (hk : IsCompact K) (hv : K ⊆ V)
    (hq : ∀ p : B × B, p.1 ∈ V → ContDiffAt ℝ ∞ (Function.uncurry Q) p)
    (hd : ∀ z ∈ V, ∀ a, ∀ t : ℝ, Q z (t • a) = t ^ 2 • Q z a) :
    ∃ R : B → B → B, ContDiff ℝ ∞ (Function.uncurry R) ∧
      (∀ z a, ∀ t : ℝ, R z (t • a) = t ^ 2 • R z a) ∧
      (∃ T : Set B, IsCompact T ∧ ∀ z ∉ T, ∀ a, R z a = 0) ∧
      ∃ W : Set B, IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ ∀ z ∈ W, R z = Q z := by
  obtain ⟨T, ht, hi, ht'⟩ := exists_compact_between hk ho hv
  obtain ⟨S, hs, hj, hs'⟩ := exists_compact_between hk isOpen_interior hi
  obtain ⟨χ, hχ, _, hu, hh⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hs.isClosed hs'
  let R := fun z a => χ z • Q z a
  have hz (z : B) (h : z ∉ T) (a : B) : R z a = 0 := by
    have hn : z ∉ Function.support χ := by rw [hu]; exact fun h' => h (interior_subset h')
    simp [R, Function.notMem_support.mp hn]
  refine ⟨R, contDiff_iff_contDiffAt.mpr (fun p => ?_), ?_, ⟨T, ht, hz⟩,
    interior S, isOpen_interior, hj, interior_subset.trans (hs'.trans
      (interior_subset.trans ht')), ?_⟩
  · by_cases h : p.1 ∈ T
    · exact (hχ.contDiffAt.comp p contDiffAt_fst).smul (hq p (ht' h))
    · apply (contDiffAt_const (c := (0 : B))).congr_of_eventuallyEq
      filter_upwards [(ht.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
        (show p ∈ Prod.fst ⁻¹' Tᶜ from h)] with q hq'
      exact hz _ hq' _
  · intro z a t
    by_cases h : z ∈ T
    · unfold R
      rw [hd _ (ht' h), smul_comm]
    · rw [hz _ h, hz _ h, smul_zero]
  · intro z h
    funext a
    simp [R, (hh z).mp (interior_subset h)]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

omit [InnerProductSpace ℝ B] in
/-- A closed set inside an open one cannot be left if every initial segment
inside the open set is confined to the closed one. No modulus of continuity
uniform over the initial maps is required. -/
theorem no_first_exit {b : ℝ} {K W : Set B} (hk : IsClosed K) (ho : IsOpen W) (hv : K ⊆ W)
    {u : ℝ → X → B} (hu : ContinuousOn (Function.uncurry u) (Icc 0 b ×ˢ univ))
    (h0 : ∀ x, u 0 x ∈ K)
    (hs : ∀ d ∈ Ioc 0 b, (∀ t ∈ Icc 0 d, ∀ x, u t x ∈ W) → ∀ x, u d x ∈ K) :
    ∀ t ∈ Icc 0 b, ∀ x, u t x ∈ W := by
  intro t ht x
  by_contra hx
  let A := (Icc 0 b ×ˢ univ) ∩ (Function.uncurry u) ⁻¹' Wᶜ
  have ha : IsCompact A := ((isCompact_Icc.prod isCompact_univ).of_isClosed_subset
    (hu.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) ho.isClosed_compl)
    inter_subset_left)
  obtain ⟨⟨d, y⟩, ⟨⟨hd, _⟩, hy⟩, hmin⟩ := ha.exists_isMinOn
    ⟨(t, x), ⟨ht, mem_univ _⟩, hx⟩ continuous_fst.continuousOn
  change u d y ∉ W at hy
  have hpos : 0 < d := hd.1.lt_of_ne fun e =>
    hy (by change 0 = d at e; rw [← e]; exact hv (h0 y))
  have good (s) (h : s ∈ Ico 0 d) (z) : u s z ∈ W := by
    by_contra h'
    exact h.2.not_ge (hmin (show (s, z) ∈ A from
      ⟨⟨⟨h.1, h.2.le.trans hd.2⟩, mem_univ _⟩, h'⟩))
  have hc : ContinuousOn (fun s => u s y) (Icc 0 b) :=
    hu.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h, mem_univ _⟩)
  have : (𝓝[Ioo 0 d] d).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hpos.ne]; exact ⟨hpos.le, le_rfl⟩)
  apply hy
  apply hv
  refine hk.mem_of_tendsto ((hc d hd).mono (s := Ioo 0 d)
    (fun _ h => ⟨h.1.le, h.2.le.trans hd.2⟩)) ?_
  filter_upwards [eventually_mem_nhdsWithin] with s h
  exact hs s ⟨h.1, h.2.le.trans hd.2⟩ (fun a h' => good a ⟨h'.1, h'.2.trans_lt h.2⟩) y

end RicciFlow.HarmonicMaps

end

/-! # First exit from the region of agreement -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

variable {V : Set B} {P : B → B} {Q : B → B → B}

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)


variable {g} {f : C(M, B)} {b : ℝ} {R : B → B → B}
  (Y : AmbientArc g univ R f b)

/-- On a shorter slab replace the equation by one agreeing along the solution.
Only values outside this slab need to be redefined. -/
theorem AmbientArc.restrict_force {d : ℝ} (hd : d ∈ Icc 0 b)
    (hv : ∀ t ∈ Icc 0 d, ∀ x, Y.u t x ∈ V)
    (hq : ∀ t ∈ Icc 0 d, ∀ x, R (Y.u t x) = Q (Y.u t x)) :
    ∃ Z : AmbientArc g V Q f d, ∀ t ∈ Icc 0 d, Z.u t = Y.u t := by
  classical
  let v := fun t => if t ∈ Icc 0 d then Y.u t else Y.u 0
  have he (t) (h : t ∈ Icc 0 d) : v t = Y.u t := by simp only [v, h, ↓reduceIte]
  have hi {t} (h : t ∈ Ioo 0 d) : t ∈ Ioo 0 b := ⟨h.1, h.2.trans_le hd.2⟩
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.1⟩
  have hm : Icc 0 d ⊆ Icc 0 b := Icc_subset_Icc_right hd.2
  refine ⟨⟨v, (he _ h0).trans Y.initial, ?_, ?_, ?_, ?_, ?_, ?_⟩, he⟩
  · intro t x
    unfold v
    split
    · exact hv _ ‹_› _
    · exact hv _ h0 _
  · intro t
    unfold v
    split <;> exact Y.slices _
  · apply (Y.joint.mono (Set.prod_mono hm Subset.rfl)).congr
    intro p hp
    exact congrArg (fun a : C(M, B) => a p.2) (he _ hp.1)
  · apply (Y.spatial.mono (Set.prod_mono hm Subset.rfl)).congr
    intro p hp
    dsimp only
    rw [he _ hp.1]
  · intro p hp
    apply (Y.regular p (hi hp)).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds hp] with q h
    exact congrArg (fun a : C(M, B) => a q.2) (he _ (Ioo_subset_Icc_self h))
  · intro t ht x
    have eq : (fun s => v s x) =ᶠ[𝓝 t] fun s => Y.u s x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s h
      exact congrArg (fun a : C(M, B) => a x) (he _ (Ioo_subset_Icc_self h))
    rw [eq.deriv_eq, Y.equation t (hi ht), he _ (Ioo_subset_Icc_self ht)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [Function.comp_apply]
    rw [hq _ (Ioo_subset_Icc_self ht)]

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- A global cutoff solution remains in the region of agreement, so it solves
the original equation throughout the very same interval. -/
theorem AmbientArc.remove_cutoff [FiniteDimensional ℝ B] (hb : 0 < b)
    (hp : ∀ z ∈ V, ContDiffAt ℝ ∞ P z) (hv : MapsTo P V V)
    (hq : ∀ p : B × B, p.1 ∈ V → ContDiffAt ℝ ∞ (Function.uncurry Q) p)
    (he : ∀ z ∈ V, ∀ a, defectTerm P Q (P z, fderiv ℝ P z a) = 0)
    {W : Set B} (ho : IsOpen W) (hw : W ⊆ V) (ha : ∀ z ∈ W, R z = Q z)
    {K : Set B} (hk : IsClosed K) (hi : K ⊆ W) (hm : ∀ z, P z ∈ K)
    (h0 : ∀ x, P (f x) = f x) :
    ∃ Z : AmbientArc g V Q f b, ∀ t ∈ Icc 0 b, Z.u t = Y.u t := by
  have hinit (x) : Y.u 0 x ∈ K := by rw [Y.initial, ← h0 x]; exact hm _
  have inside : ∀ t ∈ Icc 0 b, ∀ x, Y.u t x ∈ W := by
    refine no_first_exit (u := fun s => Y.u s) hk ho hi Y.joint hinit ?_
    intro d hd hh x
    obtain ⟨Z, hz⟩ := Y.restrict_force ⟨hd.1.le, hd.2⟩
      (fun t ht y => hw (hh t ht y)) (fun t ht y => ha _ (hh t ht y))
    have h : d ∈ Icc 0 d := ⟨hd.1.le, le_rfl⟩
    rw [← hz _ h, ← Z.fixed hd.1 hp hv hq he h0 d h x]
    exact hm _
  exact Y.restrict_force ⟨hb.le, le_rfl⟩ (fun t ht x => hw (inside t ht x))
    (fun t ht x => ha _ (inside t ht x))

end RicciFlow.HarmonicMaps

end

/-! # Reduction of short smoothing to vector-valued heat -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- Local analysis on a vector space. The smooth force has compact support
in the value variable and is
homogeneous of degree two in the velocity. No projection or metric on a target
manifold occurs. The time precedes the sequence and all higher derivative bounds. -/
def EuclideanSmoothing : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
    ∀ Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
    ContDiff ℝ ∞ (Function.uncurry Q) →
    (∀ z a, ∀ t : ℝ, Q z (t • a) = t ^ 2 • Q z a) →
    (∃ T : Set (EuclideanSpace ℝ (Fin n)), IsCompact T ∧ ∀ z ∉ T, ∀ a, Q z a = 0) →
    ∀ D : ℝ, 0 ≤ D → ∃ b : ℝ, 0 < b ∧
      ∀ f : ℕ → C(M, EuclideanSpace ℝ (Fin n)),
      (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (f j)) →
      (∀ j x, f j x ∈ K) → (∀ j x, flatTrace g (f j) x ≤ D) →
      ∃ Y : ∀ j, AmbientArc g univ Q (f j) b, AmbientBounds E (fun j => (Y j).u (b / 2))

variable [CompactSpace N]

omit [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- In dimension zero there is no parabolic input. Every slice is locally constant. -/
theorem discrete_smoothing (hF : Module.finrank ℝ F = 0) : ShortSmoothing g h := by
  have : Subsingleton F := Module.finrank_zero_iff.mp hF
  intro C _hc
  refine ⟨1, zero_lt_one, fun w hw _ => ?_⟩
  have ha (j : ℕ) : ∃ A : HeatArc g h (w j) 1, ∀ t, A.u t = w j := by
    refine ⟨⟨fun _ => w j, rfl, ((w j).continuous.comp continuous_snd).continuousOn,
      (((hw j).continuous_tangentMap (by simp)).comp continuous_snd).continuousOn,
      fun _ _ => ((hw j).comp contMDiff_snd).contMDiffAt, ?_⟩, fun _ => rfl⟩
    intro t _ x
    exact Subsingleton.elim (α := F) _ _
  choose A hA using ha
  refine ⟨A, ?_⟩
  intro m n U ho a e ha he k K _ hk
  by_cases h0 : k = 0
  · obtain ⟨D, hd⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuous.continuousOn
    refine ⟨D, fun j x _ => ?_⟩
    rw [h0, norm_iteratedFDeriv_zero]
    exact hd _ (mem_univ _)
  refine ⟨0, fun j x hx => ?_⟩
  dsimp only
  rw [hA]
  let y := w j (a x)
  let c := chartAt F y
  have hc : c.source ∈ 𝓝 y := c.open_source.mem_nhds (mem_chart_source F y)
  have hd := (w j).continuous.continuousAt.comp (ha.continuousOn.continuousAt
    (ho.mem_nhds (hk hx)))
  have eq : e ∘ w j ∘ a =ᶠ[𝓝 x] fun _ => e y := by
    filter_upwards [hd hc] with z hz
    exact congrArg e (c.injOn hz (mem_chart_source F y) (Subsingleton.elim _ _))
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_of_ne h0]
  simp

variable [Nonempty N]

/-- The entire manifold-target part of the short-time argument. -/
theorem short_smoothing_of_euclidean (solver : EuclideanSmoothing g) : ShortSmoothing g h := by
  by_cases hF : Module.finrank ℝ F = 0
  · exact discrete_smoothing g h hF
  have : NeZero (Module.finrank ℝ F) := ⟨hF⟩
  obtain ⟨n, e, r, V, he, _, hi, ho, hv, hr, hid⟩ :=
    exists_compact_embedding_and_retraction (E := F) (M := N)
  intro C hc
  obtain ⟨D, hd, hD⟩ := flat_trace_bound g h he C hc
  have hk := isCompact_range he.continuous
  obtain ⟨R, hR, hscale, hsup, W, hw', hW, hwv, hq⟩ :=
    quadratic_cutoff ho hk hv (tube_force_smooth h ho he hr)
      (fun z _ a t => tube_force_scale h he z a t)
  obtain ⟨b, hb, sol⟩ := solver n (range e) hk R hR hscale hsup D hd
  refine ⟨b, hb, fun w hw hC => ?_⟩
  let f : ℕ → C(M, EuclideanSpace ℝ (Fin n)) := fun j =>
    ⟨e ∘ w j, he.continuous.comp (w j).continuous⟩
  obtain ⟨Z, hZ⟩ := sol f (fun j => he.comp (hw j)) (fun _ _ => mem_range_self _)
    (fun j x => hD _ (hw j) x (hC j x))
  choose Y hy using fun j => (Z j).remove_cutoff hb (projection_smooth ho he hr)
    (fun z _ => hv (mem_range_self (r z))) (tube_force_smooth h ho he hr)
    (defect_projected h ho he hr hv hid) hw' hwv hq hk.isClosed hW
    (fun z => mem_range_self (r z)) (fun y => congrArg e (hid (w j y)))
  have hY : AmbientBounds E (fun j => (Y j).u (b / 2)) := by
    have hm : b / 2 ∈ Icc 0 b := ⟨by linarith, by linarith⟩
    simp_rw [fun j => hy j _ hm]
    exact hZ
  choose A hA using fun j => (Y j).readback ho he hr hv hid hi hb (w := w j) rfl
  refine ⟨A, ambient_to_spatial ho he hr hv (fun j => (Y j).slices (b / 2)) ?_
    (fun j => hA j (b / 2)) hY⟩
  intro j x
  refine ⟨r ((Y j).u (b / 2) x), ?_⟩
  exact (Y j).fixed hb (projection_smooth ho he hr) (fun z _ => hv (mem_range_self (r z)))
    (tube_force_smooth h ho he hr) (defect_projected h ho he hr hv hid)
    (fun y => congrArg e (hid (w j y))) _ ⟨by linarith, by linarith⟩ x

local instance euclideanMeasurable : MeasurableSpace M := borel M
local instance euclideanBorel : BorelSpace M := ⟨rfl⟩

/-- Existence and comparison with every C¹ competitor from vector-valued local heat. -/
theorem exists_minimizer_of_euclidean (f₀ : C(M, N)) (hk : NonpositiveSectional h)
    (solver : EuclideanSmoothing g) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v :=
  exists_minimizer_of_smoothing g h f₀ hk (short_smoothing_of_euclidean g h solver)

end RicciFlow.HarmonicMaps

end

/-! # Two positive shifts of a signed heat solution -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator


open DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic

/-- Multiply the two differential Harnack inequalities by the positive solutions.
Adding cancels the time derivative before any estimate of that derivative. -/
theorem paired_harnack {p q S a d R : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hu : S / p ^ 2 - a * (d / p) ≤ R)
    (hv : S / q ^ 2 - a * (-d / q) ≤ R) :
    S ≤ R * (p * q) := by
  have h1 : S / p - a * d ≤ R * p := by
    convert mul_le_mul_of_nonneg_right hu hp.le using 1
    field_simp
  have h2 : S / q - a * (-d) ≤ R * q := by
    convert mul_le_mul_of_nonneg_right hv hq.le using 1
    field_simp
  have h3 : S * ((p + q) / (p * q)) ≤ R * (p + q) := by
    rw [show S * ((p + q) / (p * q)) = S / p + S / q by field_simp; ring]
    linarith only [h1, h2]
  apply le_of_mul_le_mul_right _ (show 0 < (p + q) / (p * q) by positivity)
  convert h3 using 1
  field_simp


variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)


/-- Both signs can be compared to constants on the same slab. -/
theorem heat_constant {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    IsHeatOnStationary (RealTimeInterval.closed 0 T hT) g (fun _ _ => c) := by
  refine ⟨contMDiffOn_const, continuousOn_const, fun _ _ => contMDiff_const, ?_⟩
  intro t ht y
  unfold laplacianAt
  rw [laplacian_const, zero_mul, add_zero]
  exact hasDerivAt_const t c

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- The gradient of the given heat solution is bounded by the product of
the distances to two constant barriers. -/
theorem signed_gradient {K : ℝ} (hk : 0 ≤ K)
    (hr : ∀ x v, -K * g.inner x v v ≤ ricciTensor g x v v)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → M → ℝ}
    (hu : IsHeatOnStationary (RealTimeInterval.closed 0 T hT) g u)
    (hs : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    {A : ℝ} (ha : ∀ t ∈ Icc 0 T, ∀ x, |u t x| < A)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M) :
    g.inner x (gradientFun g (u t) x) (gradientFun g (u t) x) ≤
      Real.exp (4 * K * t) * (Module.finrank ℝ E : ℝ) / (2 * t) * (A ^ 2 - u t x ^ 2) := by
  let D := RealTimeInterval.closed 0 T hT
  have hi : t ∈ D.regular := ht
  have hc : Icc 0 t ⊆ D.carrier := Icc_subset_Icc_right ht.2.le
  have ho : Ioo 0 t ⊆ D.regular := Ioo_subset_Ioo_right ht.2.le
  have hm (c : ℝ) : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun _ : ℝ × M => c) (Icc 0 T ×ˢ univ) := contMDiffOn_const
  have hp (s : ℝ) (h : s ∈ D.carrier) (y : M) : 0 < u s y - (-A) :=
    sub_pos.mpr (abs_lt.mp (ha s h y)).1
  have hq (s : ℝ) (h : s ∈ D.carrier) (y : M) : 0 < A - u s y :=
    sub_pos.mpr (abs_lt.mp (ha s h y)).2
  have h1 := heat_solution_hamilton_differential_harnack_of_ricci_lower_bound_on g hk hr _
    (hu.sub (heat_constant g hT (-A))) (hs.sub (hm (-A))) hp hi ht.1 hc ho x
  have h2 := heat_solution_hamilton_differential_harnack_of_ricci_lower_bound_on g hk hr _
    ((heat_constant g hT A).sub hu) ((hm A).sub hs) hq hi ht.1 hc ho x
  have hf := (hu.sliceSmooth t (D.regular_subset hi)).mdifferentiable (by simp) x
  rw [gradientFun_sub g hf mdifferentiableAt_const, gradientFun_const, sub_zero,
    deriv_sub_const] at h1
  have hn (v : TangentSpace 𝓘(ℝ, E) x) : g.inner x (-v) (-v) = g.inner x v v := by
    simp
  rw [gradientFun_sub g mdifferentiableAt_const hf, gradientFun_const, zero_sub,
    hn, deriv_const_sub] at h2
  rw [show A ^ 2 - u t x ^ 2 = (u t x - -A) * (A - u t x) by ring]
  exact paired_harnack (hp _ (D.regular_subset hi) x) (hq _ (D.regular_subset hi) x) h1 h2


/-- The maximum principle and a limit remove the strict inequalities needed for
positive solutions. In particular the estimate also includes zero initial data. -/
theorem gradient_from_initial {K : ℝ} (hk : 0 ≤ K)
    (hr : ∀ x v, -K * g.inner x v v ≤ ricciTensor g x v v)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → M → ℝ}
    (hu : IsHeatOnStationary (RealTimeInterval.closed 0 T hT) g u)
    (hs : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    {A : ℝ} (ha : ∀ x, |u 0 x| ≤ A) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M) :
    |u t x| ≤ A ∧
    g.inner x (gradientFun g (u t) x) (gradientFun g (u t) x) ≤
      Real.exp (4 * K * t) * (Module.finrank ℝ E : ℝ) / (2 * t) * (A ^ 2 - u t x ^ 2) := by
  have hmax (s) (hz : s ∈ Icc 0 T) (y) : |u s y| ≤ A :=
    abs_le.mpr ⟨heat_comparison _ hT _ _ (heat_constant g hT (-A)) hu
        (fun z => (abs_le.mp (ha z)).1) s hz y,
      heat_comparison _ hT _ _ hu (heat_constant g hT A)
        (fun z => (abs_le.mp (ha z)).2) s hz y⟩
  refine ⟨hmax _ (Ioo_subset_Icc_self ht) x, ?_⟩
  let R := Real.exp (4 * K * t) * (Module.finrank ℝ E : ℝ) / (2 * t)
  have hc : Continuous (fun B : ℝ => R * (B ^ 2 - u t x ^ 2)) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (x := A) (s := Ioi A))
  filter_upwards [self_mem_nhdsWithin] with B hB
  exact signed_gradient g hk hr hT hu hs (A := B)
    (fun s hz y => (hmax s hz y).trans_lt hB) ht x

end RicciFlow.HarmonicMaps

end

/-! # The first heat gain and its integrable singularity -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator


open DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

local instance gainMeasurable : MeasurableSpace M := borel M
local instance gainBorel : BorelSpace M := ⟨rfl⟩

/-- Pointwise size of the gradient of the genuine scalar heat solution. -/
def heatSlope (f : SmoothScalar g) (t : ℝ) (x : M) : ℝ :=
  let u := scalarHeatFlow g (smoothToLp g f)
  let v := gradientFun g (u t) x
  Real.sqrt (g.inner x v v)

/-- For all smooth initial data, with no derivative bound on them, heat contracts
the uniform norm and gains one spatial derivative at cost at most C / √t. -/
theorem first_heat_gain :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : SmoothScalar g) (A : ℝ), (∀ y, |f.toFun y| ≤ A) →
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, |scalarHeatFlow g (smoothToLp g f) t x| ≤ A ∧
        heatSlope g f t x ≤ C * A / Real.sqrt t := by
  obtain ⟨K, hk, hr⟩ := exists_ricci_bound g
  have hb (x) (v) : -K * g.inner x v v ≤ ricciTensor g x v v := by
    rw [neg_mul]
    exact (abs_le.mp (hr x v)).1
  let D := Real.exp (4 * K) * (Module.finrank ℝ E : ℝ) / 2
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨Real.sqrt D, Real.sqrt_nonneg _, fun f A ha t ht x => ?_⟩
  have hp : 0 < t := ht.1
  have ha0 : 0 ≤ A := (abs_nonneg _).trans (ha x)
  obtain ⟨hm, hg⟩ := gradient_from_initial g hk hb (by norm_num : (0 : ℝ) ≤ 2)
    (scalarHeatFlow_isHeatOnStationary_smoothInitial g f (by norm_num))
    (scalarHeatFlow_smoothInitial_contMDiffOn_closed g f (by norm_num))
    (A := A) (fun y => by rw [scalarHeatFlow_smoothInitial_zero_apply]; exact ha y)
    (t := t) ⟨ht.1, ht.2.trans_lt (by norm_num)⟩ x
  refine ⟨hm, Real.sqrt_le_iff.mpr ⟨by positivity, hg.trans ?_⟩⟩
  rw [div_pow, mul_pow, Real.sq_sqrt hd, Real.sq_sqrt hp.le]
  have hc : Real.exp (4 * K * t) * (Module.finrank ℝ E : ℝ) / (2 * t) ≤ D / t := by
    unfold D
    rw [show ∀ a : ℝ, a / 2 / t = a / (2 * t) by intro a; ring]
    gcongr Real.exp ?_ * _ / _
    exact mul_le_of_le_one_right (by positivity) ht.2
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity))
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg A)).trans_eq (div_mul_eq_mul_div _ _ _)


/-- A square-root singularity is integrable with an explicit small-time factor.
Measurability and the bound are required only on the open interval. -/
theorem integrate_gain {T B : ℝ} (ht : 0 ≤ T) {w : ℝ → ℝ}
    (hm : AEStronglyMeasurable w (volume.restrict (Ioo 0 T)))
    (hw : ∀ t ∈ Ioo 0 T, ‖w t‖ ≤ B / Real.sqrt t) :
    IntervalIntegrable w volume 0 T ∧ (∫ t in (0 : ℝ)..T, w t) ≤ 2 * B * Real.sqrt T := by
  let k := fun s : ℝ => B * s ^ (-(1 / 2 : ℝ))
  have hi : IntervalIntegrable k volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul B
  have hb (s : ℝ) (hs : s ∈ Ioo 0 T) : ‖w s‖ ≤ k s := by
    unfold k
    rw [Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact hw s hs
  have hu : IntervalIntegrable w volume 0 T := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
    exact Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hi)
      hm ((ae_restrict_mem measurableSet_Ioo).mono hb)
  refine ⟨hu, le_trans (intervalIntegral.integral_mono_on_of_le_Ioo ht hu hi
    (fun t h => (le_abs_self _).trans (hb _ h))) ?_⟩
  unfold k
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Real.sqrt_zero]
  exact le_of_eq (by ring)

/-- A family of smooth inputs may vary with the elapsed heat time. At a fixed
source point the integral of the gradient sizes is small uniformly in the family,
provided these sizes are measurable. -/
theorem integrated_heat_gain :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ), T ∈ Icc (0 : ℝ) 1 →
      ∀ (f : ℝ → SmoothScalar g) (A : ℝ), (∀ s ∈ Ioo 0 T, ∀ y, |(f s).toFun y| ≤ A) →
      ∀ x, let w := fun t => heatSlope g (f t) t x
           AEStronglyMeasurable w (volume.restrict (Ioo 0 T)) →
           IntervalIntegrable w volume 0 T ∧ (∫ t in (0 : ℝ)..T, w t) ≤ C * A * Real.sqrt T := by
  obtain ⟨C, hc, hC⟩ := first_heat_gain g
  refine ⟨2 * C, by positivity, fun T ht f A ha x hm => ?_⟩
  rw [mul_assoc 2 C]
  apply integrate_gain ht.1 hm
  intro s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ heatSlope g (f s) s x from Real.sqrt_nonneg _)]
  exact (hC (f s) A (ha _ hs) s ⟨hs.1, hs.2.le.trans ht.2⟩ x).2

end RicciFlow.HarmonicMaps

end

/-! # Smoothing a time-dependent family -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Operator


open DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)


/-- Compare lengths in one tangent space without choosing coordinates. -/
theorem length_gap (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    |Real.sqrt (g.inner x v v) - Real.sqrt (g.inner x w w)| ≤
      Real.sqrt (g.inner x (v - w) (v - w)) := by
  have hp := sqrt_inner_add_le g x (v - w) w
  have hm := sqrt_inner_add_le g x (w - v) v
  rw [sub_add_cancel] at hp hm
  rw [show g.inner x (w - v) (w - v) = g.inner x (v - w) (v - w) by
    simp; ring] at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

local instance familyMeasurable : MeasurableSpace M := borel M
local instance familyBorel : BorelSpace M := ⟨rfl⟩

/-- Applying the heat estimate to the difference of the actual solutions
controls the change of their gradient sizes in terms of the uniform distance. -/
theorem heat_slope_stability :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f k : SmoothScalar g, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
      |heatSlope g f t x - heatSlope g k t x| ≤
        Real.sqrt (C / t * ‖f.toContinuousMap - k.toContinuousMap‖ ^ 2) := by
  obtain ⟨K, hk, hr⟩ := exists_ricci_bound g
  have hb (x) (v) : -K * g.inner x v v ≤ ricciTensor g x v v := by
    rw [neg_mul]
    exact (abs_le.mp (hr x v)).1
  let D := Real.exp (4 * K) * (Module.finrank ℝ E : ℝ) / 2
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D, hd, fun f k t ht x => ?_⟩
  have hT : (0 : ℝ) ≤ 2 := by norm_num
  have h (a : SmoothScalar g) := scalarHeatFlow_isHeatOnStationary_smoothInitial g a hT
  have hs (a : SmoothScalar g) := scalarHeatFlow_smoothInitial_contMDiffOn_closed g a
    (by norm_num : (0 : ℝ) < 2)
  have hi : t ∈ Ioo (0 : ℝ) 2 := ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
  have hg := (gradient_from_initial g hk hb hT ((h f).sub (h k)) ((hs f).sub (hs k))
    (A := ‖f.toContinuousMap - k.toContinuousMap‖) (fun y => by
      rw [scalarHeatFlow_smoothInitial_zero_apply, scalarHeatFlow_smoothInitial_zero_apply]
      exact ContinuousMap.norm_coe_le_norm (f.toContinuousMap - k.toContinuousMap) y) hi x).2
  have hm (a : SmoothScalar g) :=
    ((h a).sliceSmooth t (Ioo_subset_Icc_self hi)).mdifferentiable (by simp) x
  rw [gradientFun_sub g (hm f) (hm k)] at hg
  refine (length_gap g _ _ _).trans (Real.sqrt_le_sqrt (hg.trans ?_))
  have hp : 0 < t := ht.1
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold D
  rw [show ∀ a : ℝ, a / 2 / t = a / (2 * t) by intro a; ring]
  gcongr Real.exp ?_ * _ / _
  exact mul_le_of_le_one_right (by positivity) ht.2

/-- For a fixed input use the smoothness of the gradient square only at
positive times. -/
theorem heat_slope_continuous (f : SmoothScalar g) (x : M) :
    ContinuousOn (fun t => heatSlope g f t x) (Ioo 0 2) := by
  let D := RealTimeInterval.closed 0 2 (by norm_num)
  let u := scalarHeatFlow g (smoothToLp g f)
  have hu := scalarHeatFlow_isHeatOnStationary_smoothInitial g f (by norm_num : (0 : ℝ) ≤ 2)
  have hs := normGradSqFun_contMDiffOn (D := D) g u hu.jointSmooth
  simp only [heatSlope, gradient_eq_gradFun]
  exact (hs.continuousOn.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
    (fun _ h => ⟨h, mem_univ _⟩)).sqrt


/-- Split the change into a change of input at fixed heat time and a change
of heat time with the input frozen. Uniform continuity in the spatial variable
is encoded by the continuous-map norm. -/
theorem moving_heat_slope {T : ℝ} (ht : T ≤ 1) {f : ℝ → SmoothScalar g}
    (hf : ContinuousOn (fun s => (f s).toContinuousMap) (Ioo 0 T)) (x : M) :
    ContinuousOn (fun t => heatSlope g (f t) t x) (Ioo 0 T) := by
  obtain ⟨C, _, hc⟩ := heat_slope_stability g
  intro t h
  have hp : 0 < t := h.1
  have hi : t ∈ Ioo (0 : ℝ) 2 := ⟨hp, h.2.trans_le (ht.trans (by norm_num))⟩
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hf t h)
  have h2 : Tendsto (fun s => C / s) (𝓝[Ioo 0 T] t) (𝓝 (C / t)) :=
    tendsto_const_nhds.div (continuousWithinAt_id) hp.ne'
  have h3 := (h2.mul (h1.pow 2)).sqrt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Real.sqrt_zero] at h3
  have diff : Tendsto (fun s => heatSlope g (f s) s x - heatSlope g (f t) s x)
      (𝓝[Ioo 0 T] t) (𝓝 0) := by
    apply squeeze_zero_norm' _ h3
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hc _ _ s ⟨hs.1, hs.2.le.trans ht⟩ x
  have fixed := (heat_slope_continuous g (f t) x).continuousAt (isOpen_Ioo.mem_nhds hi)
  have hu := diff.add (fixed.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo 0 T)))
  simp only [sub_add_cancel, zero_add] at hu
  exact hu

/-- The integrable gradient estimate for a continuously varying family of
smooth functions. No uniform bound on derivatives of the inputs is assumed. -/
theorem continuous_heat_gain :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ), T ∈ Icc (0 : ℝ) 1 →
      ∀ (f : ℝ → SmoothScalar g) (A : ℝ),
      ContinuousOn (fun s => (f s).toContinuousMap) (Ioo 0 T) →
      (∀ s ∈ Ioo 0 T, ∀ y, |(f s).toFun y| ≤ A) →
      ∀ x, let w := fun t => heatSlope g (f t) t x
           IntervalIntegrable w volume 0 T ∧ (∫ t in (0 : ℝ)..T, w t) ≤ C * A * Real.sqrt T := by
  obtain ⟨C, hc, hC⟩ := integrated_heat_gain g
  exact ⟨C, hc, fun T ht f A hf hA x =>
    hC T ht f A hA x ((moving_heat_slope g ht.2 hf x).aestronglyMeasurable measurableSet_Ioo)⟩

end RicciFlow.HarmonicMaps

end

/-! # Heat on continuous scalar data -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

local instance averageMeasurable : MeasurableSpace M := borel M
local instance averageBorel : BorelSpace M := ⟨rfl⟩

/-- Heat at a positive elapsed time, defined by the kernel integral. -/
def heatAverage (t : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  ∫ y, heatKernel g t x y * f y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g

private theorem heatRow {t : ℝ} (ht : 0 < t) (x : M) :
    Continuous (fun y => heatKernel g t x y) :=
  (continuousOn_heatKernel g).comp_continuous
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    (fun _ => ⟨ht, mem_univ _⟩)

/-- Mass one and positivity suffice, even for disconnected sources. -/
theorem heat_average_bound {t : ℝ} (ht : 0 < t) {f : M → ℝ} {A : ℝ}
    (ha : ∀ y, |f y| ≤ A) (x : M) : |heatAverage g t f x| ≤ A := by
  have hi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (heatRow g ht x) (HasCompactSupport.of_compactSpace _)
  unfold heatAverage
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const A) (ae_of_all _ fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg g ht x y)]
    exact mul_le_mul_of_nonneg_left (ha y) (heatKernel_nonneg g ht x y)
  · rw [integral_mul_const, integral_heatKernel g ht, one_mul]

/-- Linearity on continuous inputs. Both integrands are integrable. -/
theorem heat_average_sub {t : ℝ} (ht : 0 < t) {f k : M → ℝ}
    (hf : Continuous f) (hk : Continuous k) :
    heatAverage g t (f - k) = heatAverage g t f - heatAverage g t k := by
  funext x
  have hi (a : M → ℝ) (ha : Continuous a) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((heatRow g ht x).mul ha) (HasCompactSupport.of_compactSpace _)
  simp only [heatAverage, Pi.sub_apply, mul_sub]
  exact integral_sub (hi f hf) (hi k hk)

/-- An equality of smooth representatives for positive times. The equality
between a continuous input and its L² representative is only almost everywhere. -/
theorem heat_average_slice {t : ℝ} (ht : 0 < t) {f : M → ℝ} (hf : Continuous f) :
    ∃ u : SmoothScalar g, u.toFun = heatAverage g t f ∧
      ∀ s : ℝ, 0 < s → scalarHeatFlow g (smoothToLp g u) s = heatAverage g (s + t) f := by
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have h : MemLp f 2 μ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F := h.toLp f
  have eq (r : ℝ) (hr : 0 < r) : scalarHeatFlow g F r = heatAverage g r f := by
    funext x
    rw [← integral_heatKernel_mul_eq_scalarHeatFlow g F hr x]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with y hy
    exact congrArg (heatKernel g r x y * ·) hy
  have hu (r : ℝ) (hr : 0 < r) :
      ∃ a : SmoothScalar g, a.toFun = heatAverage g r f ∧
        smoothToLp g a = heatSemigroup g r F := by
    have h1 : r < r + 1 := by linarith
    have h2 : r ∈ Icc r (r + 1) := ⟨le_rfl, h1.le⟩
    exact ⟨scalarHeatFlowSlice g F h1 hr h2, eq r hr,
      scalarHeatFlowSlice_toL2_eq_heatSemigroup g F h1 hr h2⟩
  obtain ⟨u, he, hU⟩ := hu t ht
  refine ⟨u, he, fun s hs => ?_⟩
  obtain ⟨v, hv, hV⟩ := hu (s + t) (add_pos hs ht)
  have heq : scalarHeatFlowSmoothInitialSlice g u (show s ∈ Icc 0 s from ⟨hs.le, le_rfl⟩) = v := by
    apply smoothToLp_injective g
    rw [scalarHeatFlowSmoothInitialSlice_toL2_eq_heatSemigroup, hU, hV,
      heatSemigroup_add g hs.le ht.le]
    rfl
  exact (congrArg (fun a : SmoothScalar g => a.toFun) heq).trans hv

/-- Spatial smoothness at every positive time, with continuous initial data. -/
theorem heat_average_smooth {t : ℝ} (ht : 0 < t) {f : M → ℝ} (hf : Continuous f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (heatAverage g t f) := by
  obtain ⟨u, e, _⟩ := heat_average_slice g ht hf
  exact e ▸ u.smooth

end RicciFlow.HarmonicMaps

end

/-! # A differential bound from the uniform norm -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian

/-- Only half of the elapsed time is needed for the gradient estimate.
The other half makes the input smooth. -/
theorem heat_average_gain :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), t ∈ Ioc (0 : ℝ) 1 →
      ∀ (f : M → ℝ), Continuous f → ∀ A : ℝ, (∀ y, |f y| ≤ A) →
      ∀ x, let v := gradientFun g (heatAverage g t f) x
           Real.sqrt (g.inner x v v) ≤ C * A / Real.sqrt t := by
  obtain ⟨C, hc, hC⟩ := first_heat_gain g
  refine ⟨C * Real.sqrt 2, by positivity, fun t ht f hf A ha x => ?_⟩
  have hp : 0 < t / 2 := half_pos ht.1
  obtain ⟨u, eu, hu⟩ := heat_average_slice g hp hf
  have hA (x) : |u.toFun x| ≤ A := by
    rw [eu]
    exact heat_average_bound g hp ha x
  have hb := (hC u A hA (t / 2) ⟨hp, (half_le_self ht.1.le).trans ht.2⟩ x).2
  dsimp only [heatSlope] at hb
  rw [hu _ hp, add_halves, Real.sqrt_div ht.1.le] at hb
  exact hb.trans_eq (by rw [div_div_eq_mul_div]; ring)

/-- Apply the differential to a single tangent vector. No reference to
an auxiliary chart norm occurs in this bound. -/
theorem heat_average_differential :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), t ∈ Ioc (0 : ℝ) 1 →
      ∀ (f : M → ℝ), Continuous f → ∀ A : ℝ, (∀ y, |f y| ≤ A) →
      ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
        |mvfderiv (I := 𝓘(ℝ, E)) (heatAverage g t f) x v| ≤
          C * A / Real.sqrt t * Real.sqrt (g.inner x v v) := by
  obtain ⟨C, hc, hC⟩ := heat_average_gain g
  refine ⟨C, hc, fun t ht f hf A ha x v => ?_⟩
  rw [← inner_gradientFun]
  exact (abs_inner_le_sqrt_mul_sqrt g x _ v).trans
    (mul_le_mul_of_nonneg_right (hC t ht f hf A ha x) (Real.sqrt_nonneg _))

/-- Parameter, heat time and observation point may all vary together. -/
theorem heat_average_continuous {X : Type*} [TopologicalSpace X] {S : Set X}
    {t : X → ℝ} (ht : ContinuousOn t S) (hp : ∀ z ∈ S, 0 < t z)
    {f : X → C(M, ℝ)} (hf : ContinuousOn f S) {a : X → M} (ha : ContinuousOn a S) :
    ContinuousOn (fun z => heatAverage g (t z) (f z) (a z)) S := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let _ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  apply continuousOn_integral_of_compact_support (k := (univ : Set M)) isCompact_univ
  · apply ContinuousOn.mul
    · exact (continuousOn_heatKernel g).comp
        ((ht.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
          ((ha.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
            continuous_snd.continuousOn))
        (fun z hz => ⟨hp _ hz.1, mem_univ _⟩)
    · exact (hf.comp continuous_fst.continuousOn (fun _ h => h.1)).eval continuous_snd.continuousOn
  · exact fun _ x _ h => (h (mem_univ x)).elim

end RicciFlow.HarmonicMaps

end

/-! # The heat estimate on an arbitrary source plot -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {U : Set B} {a : B → M}

omit [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- The length of the image of a unit vector is bounded over a compact
part of a smooth plot. The plot need not be a chart. -/
theorem plot_speed_bound (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    {K : Set B} (hk : IsCompact K) (hi : K ⊆ U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y ∈ K, ∀ v : B, ‖v‖ = 1 →
      let w := mfderiv 𝓘(ℝ, B) 𝓘(ℝ, E) a y v
      Real.sqrt (g.inner (a y) w w) ≤ D := by
  let e := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, B)).symm
  let W := fun p : B × B => tangentMap 𝓘(ℝ, B) 𝓘(ℝ, E) a (e p)
  let S := K ×ˢ Metric.closedBall (0 : B) 1
  have hs : IsCompact S := hk.prod (isCompact_closedBall _ _)
  have hw : ContinuousOn W S := by
    intro p hp
    exact ((tangent_continuous_on ho ha (e p) (hi hp.1)).comp
      e.continuous.continuousAt).continuousWithinAt
  obtain ⟨D, hd⟩ :=
    hs.exists_bound_of_continuousOn ((square_continuous g).comp_continuousOn hw).sqrt
  refine ⟨max D 0, le_max_right _ _, fun y hy v hv => ?_⟩
  have hb := hd (y, v) ⟨hy, by simp [Metric.mem_closedBall, hv]⟩
  exact (le_trans (le_abs_self _) hb).trans (le_max_left _ _)

omit [FiniteDimensional ℝ B] in
/-- Spatial smoothness after composition with any smooth plot. -/
theorem heat_plot_smooth (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    {y : B} (hy : y ∈ U) {t : ℝ} (ht : 0 < t) {f : M → ℝ} (hf : Continuous f) :
    ContDiffAt ℝ ∞ (heatAverage g t f ∘ a) y :=
  contMDiffAt_iff_contDiffAt.mp
    ((heat_average_smooth g ht hf).contMDiffAt.comp y (ha.contMDiffAt (ho.mem_nhds hy)))

/-- The constant depends on the plot and its compact set, and works for
all continuous scalar inputs at once. -/
theorem heat_plot_gain (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    {K : Set B} (hk : IsCompact K) (hi : K ⊆ U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : C(M, ℝ), ∀ y ∈ K,
      ‖fderiv ℝ (heatAverage g t f ∘ a) y‖ ≤ D * ‖f‖ / Real.sqrt t := by
  obtain ⟨C, hc, hC⟩ := heat_average_differential g
  obtain ⟨L, hl, hL⟩ := plot_speed_bound g ho ha hk hi
  refine ⟨C * L, by positivity, fun t ht f y hy => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have h := hC t ht f f.continuous ‖f‖ (fun x => f.norm_coe_le_norm x) (a y)
    (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, E) a y v)
  have he : fderiv ℝ (heatAverage g t f ∘ a) y v =
      mvfderiv (I := 𝓘(ℝ, E)) (heatAverage g t f) (a y)
        (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, E) a y v) := by
    have e := mfderiv_comp y
      ((heat_average_smooth g ht.1 f.continuous).mdifferentiable (by simp) (a y))
      ((ha.contMDiffAt (ho.mem_nhds (hi hy))).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    exact congrArg (fun d : B →L[ℝ] ℝ => d v) e
  rw [Real.norm_eq_abs, he]
  exact (h.trans (mul_le_mul_of_nonneg_left (hL y hy v hv) (by positivity))).trans_eq (by ring)

end RicciFlow.HarmonicMaps

end

/-! # Joint continuity of the spatial derivative away from heat time zero -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {U : Set B} {a : B → M}

omit [FiniteDimensional ℝ B] in
/-- With the input held fixed, the positive-time field is smooth jointly
in elapsed time and the plot variable. Start from an earlier smooth slice. -/
theorem heat_plot_regular (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    {y : B} (hy : y ∈ U) {t : ℝ} (ht : 0 < t) {f : M → ℝ} (hf : Continuous f) :
    ContDiffAt ℝ ∞ (fun z : ℝ × B => heatAverage g z.1 f (a z.2)) (t, y) := by
  obtain ⟨u, _, hu⟩ := heat_average_slice g (half_pos ht) hf
  let P := fun z : ℝ × B => (z.1 - t / 2, a z.2)
  have hP : ContMDiffAt 𝓘(ℝ, ℝ × B) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ P (t, y) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × B) 𝓘(ℝ) ∞
        (fun z : ℝ × B => z.1 - t / 2) (t, y) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_fst.sub contDiffAt_const)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × B) 𝓘(ℝ, B) ∞ Prod.snd (t, y) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    exact h1.prodMk ((ha.contMDiffAt (ho.mem_nhds hy)).comp _ h2)
  have hi : Icc 0 t ×ˢ (univ : Set M) ∈ 𝓝 (P (t, y)) :=
    prod_mem_nhds (Icc_mem_nhds (by dsimp [P]; linarith) (by dsimp [P]; linarith)) univ_mem
  have h := (scalarHeatFlow_smoothInitial_contMDiffOn_closed g u ht).contMDiffAt hi
  apply (contMDiffAt_iff_contDiffAt.mp (h.comp (t, y) hP)).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t, y)) (lt_mem_nhds (show t / 2 < t by linarith))]
    with z hz
  have eq := hu (z.1 - t / 2) (sub_pos.mpr hz)
  rw [sub_add_cancel] at eq
  exact congrFun eq.symm (a z.2)

omit [FiniteDimensional ℝ B] in
/-- Read the spatial derivative from the joint derivative by inserting (0,v). -/
theorem heat_plot_fixed (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    {y : B} (hy : y ∈ U) {t : ℝ} (ht : 0 < t) {f : M → ℝ} (hf : Continuous f) :
    ContinuousAt (fun z : ℝ × B => fderiv ℝ (heatAverage g z.1 f ∘ a) z.2) (t, y) := by
  let P := fun z : ℝ × B => heatAverage g z.1 f (a z.2)
  have hc : ContinuousAt (fderiv ℝ P) (t, y) :=
    (heat_plot_regular g ho ha hy ht hf).continuousAt_fderiv (by simp)
  apply (hc.clm_comp (continuousAt_const (y := ContinuousLinearMap.inr ℝ ℝ B))).congr
  filter_upwards [prod_mem_nhds (Ioi_mem_nhds ht) (ho.mem_nhds hy)] with z hz
  have h : DifferentiableAt ℝ P (z.1, z.2) :=
    (heat_plot_regular g ho ha hz.2 hz.1 hf).differentiableAt (by simp)
  exact (h.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv.symm

end RicciFlow.HarmonicMaps

end

/-! # Changing the input, elapsed time and base point -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {U : Set B} {a : B → M}

/-- The norm on the right measures just the difference in values. -/
theorem heat_plot_stability (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    {K : Set B} (hk : IsCompact K) (hi : K ⊆ U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f k : C(M, ℝ), ∀ y ∈ K,
      ‖fderiv ℝ (heatAverage g t f ∘ a) y - fderiv ℝ (heatAverage g t k ∘ a) y‖ ≤
        D * ‖f - k‖ / Real.sqrt t := by
  obtain ⟨D, hd, hD⟩ := heat_plot_gain g ho ha hk hi
  refine ⟨D, hd, fun t ht f k y hy => ?_⟩
  have h := hD t ht (f - k) y hy
  have e : heatAverage g t ⇑(f - k) ∘ a =
      (heatAverage g t f ∘ a) - (heatAverage g t k ∘ a) :=
    congrArg (fun q => q ∘ a) (heat_average_sub g ht.1 f.continuous k.continuous)
  rw [e, fderiv_sub
    ((heat_plot_smooth g ho ha (hi hy) ht.1 f.continuous).differentiableAt (by simp))
    ((heat_plot_smooth g ho ha (hi hy) ht.1 k.continuous).differentiableAt (by simp))] at h
  exact h


private theorem freeze_input {X V W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedAddCommGroup V]
    {S : Set X} {z : X} {L : X → V → W} {f : X → V} {t : X → ℝ} {D : ℝ}
    (hf : ContinuousWithinAt f S z) (ht : ContinuousWithinAt t S z) (hp : 0 < t z)
    (hfix : Tendsto (fun w => L w (f z)) (𝓝[S] z) (𝓝 (L z (f z))))
    (hb : ∀ᶠ w in 𝓝[S] z, ‖L w (f w) - L w (f z)‖ ≤ D * ‖f w - f z‖ / Real.sqrt (t w)) :
    ContinuousWithinAt (fun w => L w (f w)) S z := by
  have hsmall : Tendsto (fun w => D * ‖f w - f z‖ / Real.sqrt (t w)) (𝓝[S] z) (𝓝 0) := by
    have hn := tendsto_iff_norm_sub_tendsto_zero.mp hf.tendsto
    have h := (hn.const_mul D).div ht.tendsto.sqrt (Real.sqrt_pos.mpr hp).ne'
    rw [mul_zero, zero_div] at h
    exact h
  have hd : Tendsto (fun w => L w (f w) - L w (f z)) (𝓝[S] z) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall
      fun _ => norm_nonneg _) hb hsmall)
  have hh := hd.add hfix
  simp only [sub_add_cancel, zero_add] at hh
  exact hh

/-- Freeze the input at the limiting parameter and control the error on
a compact neighborhood of the limiting point of the plot. -/
theorem heat_plot_continuous (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    {X : Type*} [TopologicalSpace X] {S : Set X} {t : X → ℝ} {f : X → C(M, ℝ)} {y : X → B}
    (ht : ContinuousOn t S) (hp : MapsTo t S (Ioc (0 : ℝ) 1))
    (hf : ContinuousOn f S) (hy : ContinuousOn y S) (hu : MapsTo y S U) :
    ContinuousOn (fun z => fderiv ℝ (heatAverage g (t z) (f z) ∘ a) (y z)) S := by
  intro z hz
  obtain ⟨K, hk, hK, hi⟩ := exists_compact_subset ho (hu hz)
  obtain ⟨D, _, hD⟩ := heat_plot_stability g ho ha hk hi
  let L := fun (w : X) (u : C(M, ℝ)) => fderiv ℝ (heatAverage g (t w) u ∘ a) (y w)
  refine freeze_input (L := L) (D := D) (hf z hz) (ht z hz) (hp hz).1 ?_ ?_
  · have hm := (ht z hz).tendsto.prodMk_nhds (hy z hz).tendsto
    have hl := (heat_plot_fixed g ho ha (hu hz) (hp hz).1 (f z).continuous).tendsto.comp hm
    simp only [Function.comp_def] at hl
    exact hl
  · filter_upwards [self_mem_nhdsWithin, (hy z hz).tendsto (mem_interior_iff_mem_nhds.mp hK)]
      with w hw hkw
    exact hD (t w) (hp hw) (f w) (f z) (y w) hkw

end RicciFlow.HarmonicMaps

end

/-! # Integrating an inverse square root up to a moving endpoint -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.HarmonicMaps

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An integrable majorant on the open interval suffices even if the
integrand is undefined at the endpoints, where Lean assigns default values. -/
theorem integral_sqrt_bound {T A : ℝ} (ht : 0 ≤ T) {w : ℝ → V}
    (hm : AEStronglyMeasurable w (volume.restrict (Ioo 0 T)))
    (hw : ∀ s ∈ Ioo 0 T, ‖w s‖ ≤ A / Real.sqrt s) :
    IntegrableOn w (Ioo 0 T) ∧ ‖∫ s in Ioo 0 T, w s‖ ≤ 2 * A * Real.sqrt T := by
  have h := integrate_gain (B := A) ht hm.norm fun s hs => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hw s hs
  refine ⟨(integrable_norm_iff hm).mp ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    h.1), norm_integral_le_integral_norm _ |>.trans ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  exact h.2

/-- The singular majorant used for spatial derivatives. -/
theorem inv_sqrt_integrable {T : ℝ} (ht : 0 ≤ T) (A : ℝ) :
    IntegrableOn (fun s => A / Real.sqrt s) (Ioo 0 T) := by
  have hi : IntervalIntegrable (fun s => A * s ^ (-(1 / 2 : ℝ))) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul A
  apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hi).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Dominated convergence on moving open intervals. At a fixed parameter
the upper endpoint is a null set. Nothing is required there. -/
theorem continuous_moving_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} {b : ℝ} {τ : X → ℝ} (ht : ContinuousOn τ S) (hb : ∀ z ∈ S, τ z ≤ b)
    {F : X → ℝ → V} {k : ℝ → ℝ} (hi : IntegrableOn k (Ioo 0 b))
    (hk : ∀ s ∈ Ioo 0 b, 0 ≤ k s)
    (hm : ∀ z ∈ S, ContinuousOn (F z) (Ioo 0 (τ z)))
    (hd : ∀ z ∈ S, ∀ s ∈ Ioo 0 (τ z), ‖F z s‖ ≤ k s)
    (hc : ∀ s ∈ Ioo 0 b, ContinuousOn (fun z => F z s) (S ∩ {z | s < τ z})) :
    ContinuousOn (fun z => ∫ s in Ioo 0 (τ z), F z s) S := by
  let W := fun z => (Ioo 0 (τ z)).indicator (F z)
  have he (z) : (∫ s, W z s) = ∫ s in Ioo 0 (τ z), F z s :=
    integral_indicator measurableSet_Ioo
  simp_rw [← he]
  intro z hz
  refine tendsto_integral_filter_of_dominated_convergence
    ((Ioo 0 b).indicator k) ?_ ?_ ((integrable_indicator_iff measurableSet_Ioo).mpr hi) ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      ((hm w hw).aestronglyMeasurable measurableSet_Ioo)
  · filter_upwards [self_mem_nhdsWithin] with w hw
    apply ae_of_all
    intro s
    by_cases hs : s ∈ Ioo 0 (τ w)
    · have hg : s ∈ Ioo 0 b := ⟨hs.1, hs.2.trans_le (hb w hw)⟩
      rw [indicator_of_mem hg]
      unfold W
      rw [indicator_of_mem hs]
      exact hd w hw s hs
    · unfold W
      rw [indicator_of_notMem hs, norm_zero]
      exact indicator_nonneg (fun u hu => hk u hu) s
  · have hn : ∀ᵐ s : ℝ, s ≠ τ z := by
      simp [ae_iff]
    filter_upwards [hn] with s hs
    by_cases hp : 0 < s
    · rcases hs.lt_or_gt with hl | hl
      · have hmem : ∀ᶠ w in 𝓝[S] z, s < τ w :=
          (ht z hz).tendsto (Ioi_mem_nhds hl)
        have h := hc s ⟨hp, hl.trans_le (hb z hz)⟩ z ⟨hz, hl⟩
        have hu : ContinuousWithinAt (fun w => F w s) S z :=
          h.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hmem)
        unfold W
        rw [indicator_of_mem (show s ∈ Ioo 0 (τ z) from ⟨hp, hl⟩)]
        apply hu.tendsto.congr'
        filter_upwards [hmem] with w hw
        exact (indicator_of_mem (show s ∈ Ioo 0 (τ w) from ⟨hp, hw⟩) _).symm
      · unfold W
        rw [indicator_of_notMem (show s ∉ Ioo 0 (τ z) from fun h => hl.not_ge h.2.le)]
        apply tendsto_const_nhds.congr'
        filter_upwards [(ht z hz).tendsto (Iio_mem_nhds hl)] with w hw
        exact (indicator_of_notMem (show s ∉ Ioo 0 (τ w) from fun h =>
          (show τ w < s from hw).not_ge h.2.le) _).symm
    · have h0 (w) : W w s = 0 := indicator_of_notMem (fun h => hp h.1) _
      simp only [h0]
      exact tendsto_const_nhds

end RicciFlow.HarmonicMaps

end

/-! # The heat integral for bounded continuous forcing -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- Duhamel's integral with elapsed time as variable. Only the forcing
strictly between the initial and observation times enters. -/
def heatResponse (F : ℝ → C(M, ℝ)) (T : ℝ) (x : M) : ℝ :=
  ∫ s in Ioo 0 T, heatAverage g s (F (T - s)) x

variable {b T A : ℝ} {F : ℝ → C(M, ℝ)}

omit [T2Space M] [CompactSpace M] in
/-- Reversing the time parameter at a fixed observation time. -/
theorem forcing_delay (hf : ContinuousOn F (Ioo 0 b)) (ht : T ≤ b) :
    ContinuousOn (fun s => F (T - s)) (Ioo 0 T) :=
  hf.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ hs => ⟨sub_pos.mpr hs.2, (sub_lt_self _ hs.1).trans_le ht⟩)

/-- A separate integrability proof prevents a bound on a default integral. -/
theorem heat_response_integrable (hf : ContinuousOn F (Ioo 0 b))
    (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) (ht : T ≤ b) (x : M) :
    IntegrableOn (fun s => heatAverage g s (F (T - s)) x) (Ioo 0 T) := by
  have hc := heat_average_continuous g continuousOn_id (fun _ hs => hs.1)
    (forcing_delay hf ht) (continuousOn_const (c := x))
  apply (integrableOn_const (C := A) (μ := volume) (s := Ioo 0 T)
    (by rw [Real.volume_Ioo]; finiteness)).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  apply heat_average_bound g hs.1
  exact fun y => ((F (T - s)).norm_coe_le_norm y).trans
    (hA _ ⟨sub_pos.mpr hs.2, (sub_lt_self _ hs.1).trans_le ht⟩)

/-- The value estimate costs one full factor of time. -/
theorem heat_response_bound (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) (ht : T ∈ Icc 0 b) (x : M) :
    |heatResponse g F T x| ≤ A * T := by
  unfold heatResponse
  rw [← Real.norm_eq_abs]
  have hm : volume.real (Ioo 0 T) = T := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.1]
  refine (norm_setIntegral_le_of_norm_le_const (C := A)
    (show volume (Ioo 0 T) < ⊤ by rw [Real.volume_Ioo]; finiteness) ?_).trans_eq ?_
  · intro s hs
    apply heat_average_bound g hs.1
    exact fun y => ((F (T - s)).norm_coe_le_norm y).trans
      (hA _ ⟨sub_pos.mpr hs.2, (sub_lt_self _ hs.1).trans_le ht.2⟩)
  · rw [hm]

/-- Joint continuity including both end slices, with no endpoint condition
on the bounded forcing. -/
theorem heat_response_continuous (hf : ContinuousOn F (Ioo 0 b)) (ha : 0 ≤ A)
    (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) :
    ContinuousOn (Function.uncurry (heatResponse g F)) (Icc 0 b ×ˢ univ) := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let H := fun (z : ℝ × M) (s : ℝ) => heatAverage g s (F (z.1 - s)) z.2
  have hi : IntegrableOn (fun _ => A) (Ioo 0 b) :=
    integrableOn_const (by rw [Real.volume_Ioo]; finiteness)
  refine continuous_moving_integral (τ := Prod.fst) (F := H) continuous_fst.continuousOn
    (fun _ hz => hz.1.2) hi (fun _ _ => ha) ?_ ?_ ?_
  · exact fun z hz => heat_average_continuous g continuousOn_id (fun _ hs => hs.1)
      (forcing_delay hf hz.1.2) continuousOn_const
  · intro z hz s hs
    apply heat_average_bound g hs.1
    exact fun y => ((F (z.1 - s)).norm_coe_le_norm y).trans
      (hA _ ⟨sub_pos.mpr hs.2, (sub_lt_self _ hs.1).trans_le hz.1.2⟩)
  · intro s hs
    exact heat_average_continuous g continuousOn_const (fun _ _ => hs.1)
      (hf.comp (continuous_fst.sub continuous_const).continuousOn
        (fun _ hz => ⟨sub_pos.mpr hz.2, (sub_lt_self _ hs.1).trans_le hz.1.1.2⟩))
      continuous_snd.continuousOn

end RicciFlow.HarmonicMaps

end

/-! # Differentiating Duhamel's integral on a source plot -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {U : Set B} {a : B → M}
  {b T A : ℝ} {F : ℝ → C(M, ℝ)}

/-- The spatial derivative integrand is continuous for positive elapsed
times, even when the forcing has no derivatives. -/
theorem response_slope_continuous (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    (hf : ContinuousOn F (Ioo 0 b)) (ht : T ≤ b) (h1 : T ≤ 1) {y : B} (hy : y ∈ U) :
    ContinuousOn (fun s => fderiv ℝ (heatAverage g s (F (T - s)) ∘ a) y) (Ioo 0 T) :=
  heat_plot_continuous g ho ha continuousOn_id
    (fun _ hs => ⟨hs.1, hs.2.le.trans h1⟩) (forcing_delay hf ht) continuousOn_const (fun _ _ => hy)

/-- Differentiate the integral itself. A compact neighborhood, rather
than a pointwise bound, controls all nearby difference quotients. -/
theorem heat_response_hasFDerivAt (ho : IsOpen U)
    (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U) (hf : ContinuousOn F (Ioo 0 b))
    (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) (ht : T ∈ Icc 0 b) (h1 : T ≤ 1)
    {y : B} (hy : y ∈ U) :
    HasFDerivAt (heatResponse g F T ∘ a)
      (∫ s in Ioo 0 T, fderiv ℝ (heatAverage g s (F (T - s)) ∘ a) y) y := by
  obtain ⟨K, hk, hK, hi⟩ := exists_compact_subset ho hy
  obtain ⟨D, hd, hD⟩ := heat_plot_gain g ho ha hk hi
  let u := fun (z : B) (s : ℝ) => heatAverage g s (F (T - s)) (a z)
  let d := fun (z : B) (s : ℝ) => fderiv ℝ (heatAverage g s (F (T - s)) ∘ a) z
  have hm := (response_slope_continuous g ho ha hf ht.2 h1 hy).aestronglyMeasurable
    (μ := volume) measurableSet_Ioo
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := u) (F' := d)
    (mem_interior_iff_mem_nhds.mp hK)
    (Eventually.of_forall fun z =>
      (heat_response_integrable g hf hA ht.2 (a z)).aestronglyMeasurable)
    (heat_response_integrable g hf hA ht.2 (a y)) hm ?_
    (inv_sqrt_integrable ht.1 (D * A)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro z hz
    refine (hD s ⟨hs.1, hs.2.le.trans h1⟩ (F (T - s)) z hz).trans ?_
    gcongr
    exact hA _ ⟨sub_pos.mpr hs.2, (sub_lt_self _ hs.1).trans_le ht.2⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro z hz
    exact ((heat_plot_smooth g ho ha (hi hz) hs.1 (F (T - s)).continuous).differentiableAt
      (by simp)).hasFDerivAt

/-- One constant works on the whole compact set and for every forcing.
The integrability assertion concerns the actual linear maps. -/
theorem heat_response_gain (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    {K : Set B} (hk : IsCompact K) (hi : K ⊆ U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b T A : ℝ) (F : ℝ → C(M, ℝ)), ContinuousOn F (Ioo 0 b) →
      (∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) → T ∈ Icc 0 b → T ≤ 1 → ∀ y ∈ K,
      IntegrableOn (fun s => fderiv ℝ (heatAverage g s (F (T - s)) ∘ a) y) (Ioo 0 T) ∧
      ‖fderiv ℝ (heatResponse g F T ∘ a) y‖ ≤ D * A * Real.sqrt T := by
  obtain ⟨D, hd, hD⟩ := heat_plot_gain g ho ha hk hi
  refine ⟨2 * D, by positivity, fun b T A F hf hA ht h1 y hy => ?_⟩
  rw [(heat_response_hasFDerivAt g ho ha hf hA ht h1 (hi hy)).fderiv, mul_assoc 2 D A]
  apply integral_sqrt_bound ht.1
    ((response_slope_continuous g ho ha hf ht.2 h1 (hi hy)).aestronglyMeasurable measurableSet_Ioo)
  intro s hs
  refine (hD s ⟨hs.1, hs.2.le.trans h1⟩ (F (T - s)) y hy).trans ?_
  gcongr
  exact hA _ ⟨sub_pos.mpr hs.2, (sub_lt_self _ hs.1).trans_le ht.2⟩

end RicciFlow.HarmonicMaps

end

/-! # Joint continuity up to both end slices -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {U : Set B} {a : B → M}
  {b T A : ℝ} {F : ℝ → C(M, ℝ)}

private theorem heat_response_compact (ho : IsOpen U)
    (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U) {K : Set B} (hk : IsCompact K) (hi : K ⊆ U)
    (hb : b ∈ Icc (0 : ℝ) 1) (hf : ContinuousOn F (Ioo 0 b)) (hn : 0 ≤ A)
    (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) :
    ContinuousOn (fun z : ℝ × B => fderiv ℝ (heatResponse g F z.1 ∘ a) z.2)
      (Icc 0 b ×ˢ K) := by
  obtain ⟨D, hd, hD⟩ := heat_plot_gain g ho ha hk hi
  let W := fun (z : ℝ × B) (s : ℝ) => fderiv ℝ (heatAverage g s (F (z.1 - s)) ∘ a) z.2
  have hc : ContinuousOn (fun z : ℝ × B => ∫ s in Ioo 0 z.1, W z s) (Icc 0 b ×ˢ K) := by
    refine continuous_moving_integral (τ := Prod.fst) (F := W) continuous_fst.continuousOn
      (fun _ hz => hz.1.2) (inv_sqrt_integrable hb.1 (D * A)) (fun _ _ => by positivity) ?_ ?_ ?_
    · exact fun z hz => response_slope_continuous g ho ha hf hz.1.2
        (hz.1.2.trans hb.2) (hi hz.2)
    · intro z hz s hs
      refine (hD s ⟨hs.1, hs.2.le.trans (hz.1.2.trans hb.2)⟩
        (F (z.1 - s)) z.2 hz.2).trans ?_
      gcongr
      exact hA _ ⟨sub_pos.mpr hs.2, (sub_lt_self _ hs.1).trans_le hz.1.2⟩
    · intro s hs
      exact heat_plot_continuous g ho ha continuousOn_const
        (fun _ _ => ⟨hs.1, hs.2.le.trans hb.2⟩)
        (hf.comp (continuous_fst.sub continuous_const).continuousOn
          (fun _ hz => ⟨sub_pos.mpr hz.2, (sub_lt_self _ hs.1).trans_le hz.1.1.2⟩))
        continuous_snd.continuousOn (fun _ hz => hi hz.1.2)
  exact hc.congr fun z hz =>
    (heat_response_hasFDerivAt g ho ha hf hA hz.1 (hz.1.2.trans hb.2) (hi hz.2)).fderiv

/-- The spatial derivative is jointly continuous, including at time zero.
Only continuity and boundedness on the open interval are required of F. -/
theorem heat_response_joint (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    (hb : b ∈ Icc (0 : ℝ) 1) (hf : ContinuousOn F (Ioo 0 b)) (hn : 0 ≤ A)
    (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) :
    ContinuousOn (fun z : ℝ × B => fderiv ℝ (heatResponse g F z.1 ∘ a) z.2)
      (Icc 0 b ×ˢ U) := by
  intro z hz
  obtain ⟨K, hk, hK, hi⟩ := exists_compact_subset ho hz.2
  have hc := heat_response_compact g ho ha hk hi hb hf hn hA z ⟨hz.1, interior_subset hK⟩
  apply hc.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    (continuous_snd.continuousWithinAt.tendsto (mem_interior_iff_mem_nhds.mp hK))]
    with w hw hkw
  exact ⟨hw.1, hkw⟩

/-- Every spatial slice of the integral is continuously differentiable. -/
theorem heat_response_c1 (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ a U)
    (hb : b ∈ Icc (0 : ℝ) 1) (hf : ContinuousOn F (Ioo 0 b)) (hn : 0 ≤ A)
    (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) (ht : T ∈ Icc 0 b) :
    ContDiffOn ℝ 1 (heatResponse g F T ∘ a) U := by
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
    ⟨fun _ hy => (heat_response_hasFDerivAt g ho ha hf hA ht
      (ht.2.trans hb.2) hy).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ?_⟩
  exact (heat_response_joint g ho ha hb hf hn hA).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht, hy⟩)

end RicciFlow.HarmonicMaps

end

/-! # Intrinsic spatial derivatives of the heat integral -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : M → V} {r : V → M} {U : Set V}
  {b T A : ℝ} {F : ℝ → C(M, ℝ)}

omit [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A retraction lets us test differentiability and evaluate the derivative
on the source itself using a single plot. -/
theorem derivative_via_retraction (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e)
    (ho : IsOpen U) (hi : range e ⊆ U) (hr : ∀ x, r (e x) = x)
    {u : M → ℝ} (hu : ContDiffOn ℝ 1 (u ∘ r) U) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 u ∧ ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
      pushVector (F := E) u x v =
        fderiv ℝ (u ∘ r) (e x) (pushVector (F := E) e x v) := by
  have h (x) := (contMDiffAt_iff_contDiffAt.mpr
    (hu.contDiffAt (ho.mem_nhds (hi (mem_range_self x)))))
  have eq : (u ∘ r) ∘ e = u := by ext x; simp [hr]
  constructor
  · rw [← eq]
    exact fun x => (h x).comp x (he.of_le (by simp)).contMDiffAt
  · intro x v
    have hm := mfderiv_comp x ((h x).mdifferentiableAt (by simp))
      (he.mdifferentiable (by simp) x)
    rw [eq, mfderiv_eq_fderiv] at hm
    unfold pushVector
    rw [hm]
    rfl

variable [Nonempty M]

/-- Joint continuity of the differential on the actual tangent bundle,
up to the initial and terminal slices. -/
theorem heat_response_intrinsic (hb : b ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn F (Ioo 0 b)) (hn : 0 ≤ A) (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) :
    (∀ t ∈ Icc 0 b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 (heatResponse g F t)) ∧
    ContinuousOn (fun p : ℝ × TangentBundle 𝓘(ℝ, E) M =>
      pushVector (F := E) (heatResponse g F p.1) p.2.1 p.2.2) (Icc 0 b ×ˢ univ) := by
  obtain ⟨n, e, r, U, he, _, _, ho, hi, hs, hr⟩ :=
    exists_compact_embedding_and_retraction (E := E) (M := M)
  have h (t) (ht : t ∈ Icc 0 b) := derivative_via_retraction he ho hi hr
    (heat_response_c1 g ho hs hb hf hn hA ht)
  refine ⟨fun t ht => (h t ht).1, ?_⟩
  have hv := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).continuous.comp
    (he.continuous_tangentMap (by simp))
  have hc := (heat_response_joint g ho hs hb hf hn hA).comp
    (continuous_fst.prodMk (hv.fst.comp continuous_snd)).continuousOn
    (s := Icc 0 b ×ˢ (univ : Set (TangentBundle 𝓘(ℝ, E) M)))
    (fun z hz => ⟨hz.1, hi (mem_range_self z.2.1)⟩)
  exact (hc.clm_apply (hv.snd.comp continuous_snd).continuousOn).congr
    fun z hz => (h z.1 hz.1).2 z.2.1 z.2.2

/-- One scalar constant for all unit vectors, forcings, and times. -/
theorem heat_response_unit :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b T A : ℝ) (F : ℝ → C(M, ℝ)), ContinuousOn F (Ioo 0 b) →
      (∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) → 0 ≤ A → b ∈ Icc (0 : ℝ) 1 → T ∈ Icc 0 b →
      ∀ x (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v = 1 →
        ‖pushVector (F := E) (heatResponse g F T) x v‖ ≤ C * A * Real.sqrt T := by
  obtain ⟨n, e, r, U, he, _, _, ho, hi, hs, hr⟩ :=
    exists_compact_embedding_and_retraction (E := E) (M := M)
  let W := fun p : MetricUnitTangent g => pushVector (F := E) e p.val.1 p.val.2
  have hw : Continuous W :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))).continuous.snd.comp
      ((he.continuous_tangentMap (by simp)).comp continuous_subtype_val)
  obtain ⟨R, hR⟩ := (metricUnit_compact g).exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨D, hd, hD⟩ := heat_response_gain g ho hs (isCompact_range he.continuous) hi
  refine ⟨D * |R|, by positivity, fun b T A F hf hA hn hb ht x v hv => ?_⟩
  have hu := derivative_via_retraction he ho hi hr (heat_response_c1 g ho hs hb hf hn hA ht)
  rw [hu.2]
  have hx : ‖pushVector (F := E) e x v‖ ≤ |R| :=
    (hR ⟨⟨x, v⟩, hv⟩ (mem_univ _)).trans (le_abs_self _)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hq := (hD b T A F hf hA ht (ht.2.trans hb.2) (e x) (mem_range_self _)).2
  exact (mul_le_mul hq hx (norm_nonneg _) (by positivity)).trans_eq (by ring)

end RicciFlow.HarmonicMaps

end

/-! # Continuity of maps and their spatial differentials -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {b : ℝ} {u v : ℝ → M → V}

/-- Joint continuity of a family and of its spatial differential on
a closed time slab. No time derivative is imposed. -/
structure SpatialC1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] (b : ℝ) (u : ℝ → M → V) : Prop where
  slices : ∀ t ∈ Icc 0 b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 1 (u t)
  joint : ContinuousOn (Function.uncurry u) (Icc 0 b ×ˢ univ)
  spatial : ContinuousOn (fun z : ℝ × TangentBundle 𝓘(ℝ, E) M =>
    pushVector (F := E) (u z.1) z.2.1 z.2.2) (Icc 0 b ×ˢ univ)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The differential of a sum of spatial slices. -/
theorem push_add {f k : M → V} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 1 f)
    (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 1 k) (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
    pushVector (F := E) (f + k) x w = pushVector (F := E) f x w + pushVector (F := E) k x w := by
  unfold pushVector
  rw [mfderiv_add (hf.mdifferentiable (by simp) x) (hk.mdifferentiable (by simp) x)]
  rfl

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The differential of a difference of spatial slices. -/
theorem push_sub {f k : M → V} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 1 f)
    (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 1 k) (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
    pushVector (F := E) (f - k) x w = pushVector (F := E) f x w - pushVector (F := E) k x w := by
  unfold pushVector
  rw [mfderiv_sub (hf.mdifferentiable (by simp) x) (hk.mdifferentiable (by simp) x)]
  rfl

/-- Adding a correction preserves joint continuity of spatial derivatives. -/
theorem SpatialC1.add (hu : SpatialC1 E b u) (hv : SpatialC1 E b v) :
    SpatialC1 E b (u + v) := by
  refine ⟨fun t ht => (hu.slices t ht).add (hv.slices t ht), hu.joint.add hv.joint, ?_⟩
  exact (hu.spatial.add hv.spatial).congr fun z hz =>
    push_add (hu.slices _ hz.1) (hv.slices _ hz.1) _ _

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- Projections commute with spatial differentiation. -/
theorem push_observe {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (l : V →L[ℝ] W) {f : M → V} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 1 f)
    (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
    l (pushVector (F := E) f x w) = pushVector (F := E) (l ∘ f) x w := by
  unfold pushVector
  rw [mfderiv_comp x (l.hasMFDerivAt.mdifferentiableAt) (hf.mdifferentiable (by simp) x),
    l.hasMFDerivAt.mfderiv]
  rfl

/-- Assemble scalar solutions and recover the differential component by component. -/
theorem spatial_components {n : ℕ} {w : ℝ → M → EuclideanSpace ℝ (Fin n)}
    (h : ∀ i, SpatialC1 E b (fun t x => w t x i)) : SpatialC1 E b w := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hs (t) (ht : t ∈ Icc 0 b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 (w t) :=
    e.toContinuousLinearMap.contMDiff.comp
      ((contMDiff_pi_space (φ := fun x i => w t x i)).mpr (fun i => (h i).slices t ht))
  refine ⟨hs, ?_, ?_⟩
  · exact e.continuous.comp_continuousOn
      ((continuousOn_pi (f := fun z : ℝ × M => fun i => w z.1 z.2 i)).mpr
        fun i => (h i).joint)
  · let A := fun z : ℝ × TangentBundle 𝓘(ℝ, E) M =>
      fun i : Fin n => pushVector (F := E) (w z.1) z.2.1 z.2.2 i
    have hc : ContinuousOn A (Icc 0 b ×ˢ univ) := by
      apply continuousOn_pi.mpr
      intro i
      exact (h i).spatial.congr fun z hz =>
        push_observe (EuclideanSpace.proj i) (hs _ hz.1) z.2.1 z.2.2
    exact e.continuous.comp_continuousOn hc

end RicciFlow.HarmonicMaps

end

/-! # The vector-valued heat integral -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}

/-- A scalar component of the forcing, as a continuous function on the source. -/
def forceComponent (F : ℝ → C(M, EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (t : ℝ) : C(M, ℝ) :=
  ⟨fun x => F t x i, (EuclideanSpace.proj i).continuous.comp (F t).continuous⟩

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
theorem force_component_continuous (hf : ContinuousOn F (Ioo 0 b)) (i : Fin n) :
    ContinuousOn (forceComponent F i) (Ioo 0 b) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  exact (EuclideanSpace.proj i).continuous.comp_continuousOn
    ((hf.comp continuous_fst.continuousOn (fun _ h => h.1)).eval continuous_snd.continuousOn)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
theorem force_component_le (F : ℝ → C(M, EuclideanSpace ℝ (Fin n))) (i : Fin n) (t : ℝ) :
    ‖forceComponent F i t‖ ≤ ‖F t‖ :=
  ((forceComponent F i t).norm_le (norm_nonneg _)).mpr fun x =>
    (PiLp.norm_apply_le (F t x) i).trans ((F t).norm_coe_le_norm x)

/-- Apply the scalar heat integral independently in every component. -/
def vectorResponse (F : ℝ → C(M, EuclideanSpace ℝ (Fin n))) (T : ℝ) (x : M) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => heatResponse g (forceComponent F i) T x)

variable [Nonempty M]

/-- No derivative of the forcing, spatial or temporal, is assumed. -/
theorem vector_response_c1 (hb : b ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn F (Ioo 0 b)) (hn : 0 ≤ A) (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) :
    SpatialC1 E b (vectorResponse g F) := by
  apply spatial_components
  intro i
  have hi := force_component_continuous hf i
  have h (t) (ht : t ∈ Ioo 0 b) := (force_component_le F i t).trans (hA t ht)
  have hc := heat_response_intrinsic g hb hi hn h
  exact ⟨hc.1, heat_response_continuous g hi hn h, hc.2⟩

omit [Nonempty M] in
/-- The integral vanishes identically on the initial slice. -/
theorem vector_response_zero (F : ℝ → C(M, EuclideanSpace ℝ (Fin n))) :
    vectorResponse g F 0 = 0 := by
  ext x i
  change heatResponse g (forceComponent F i) 0 x = 0
  simp [heatResponse]

omit [Nonempty M] in
/-- Subtraction commutes with the heat integral. Both inputs are bounded
to ensure the two integrals being subtracted exist. -/
theorem vector_response_sub (hf : ContinuousOn F (Ioo 0 b))
    (hg : ContinuousOn G (Ioo 0 b)) (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A)
    {R : ℝ} (hR : ∀ t ∈ Ioo 0 b, ‖G t‖ ≤ R) (ht : T ≤ b) :
    vectorResponse g (F - G) T = vectorResponse g F T - vectorResponse g G T := by
  ext x i
  change heatResponse g (forceComponent (F - G) i) T x =
    heatResponse g (forceComponent F i) T x - heatResponse g (forceComponent G i) T x
  have h1 := heat_response_integrable g (force_component_continuous hf i)
    (fun t h => (force_component_le F i t).trans (hA t h)) ht x
  have h2 := heat_response_integrable g (force_component_continuous hg i)
    (fun t h => (force_component_le G i t).trans (hR t h)) ht x
  unfold heatResponse
  rw [← integral_sub h1 h2]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  exact congrFun (heat_average_sub g hs.1 (forceComponent F i (T - s)).continuous
    (forceComponent G i (T - s)).continuous) x

end RicciFlow.HarmonicMaps

end

/-! # A common bound for the value and the differential -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {b D L : ℝ} {u v : ℝ → M → V}

/-- Evaluate the first jet on a single tangent vector. The product norm
takes the larger of the value and the directional derivative. -/
def jetPair (f : M → V) (x : M) (w : TangentSpace 𝓘(ℝ, E) x) : V × V :=
  (f x, pushVector (F := E) f x w)

/-- A uniform bound on the first jets tested on unit vectors. -/
def JetBound (b D : ℝ) (u : ℝ → M → V) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) b, ∀ x (w : TangentSpace 𝓘(ℝ, E) x), g.inner x w w = 1 →
    ‖jetPair (E := E) (u t) x w‖ ≤ D

variable {g}

theorem JetBound.mono (h : JetBound g b D u) (hl : D ≤ L) : JetBound g b L u :=
  fun t ht x w hw => (h t ht x w hw).trans hl

theorem JetBound.restrict (h : JetBound g b D u) {r : ℝ} (hr : r ≤ b) :
    JetBound g r D u :=
  fun t ht => h t ⟨ht.1, ht.2.trans hr⟩

theorem JetBound.add (h : JetBound g b D u) (k : JetBound g b L v)
    (hu : SpatialC1 E b u) (hv : SpatialC1 E b v) : JetBound g b (D + L) (u + v) := by
  intro t ht x w hw
  have e : jetPair (E := E) ((u + v) t) x w =
      jetPair (E := E) (u t) x w + jetPair (E := E) (v t) x w :=
    Prod.ext rfl (push_add (hu.slices t ht) (hv.slices t ht) x w)
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (h t ht x w hw) (k t ht x w hw))

/-- Differences of jets can be estimated by applying a bound to the
difference of two maps. -/
theorem JetBound.difference (h : JetBound g b D (u - v)) (hu : SpatialC1 E b u)
    (hv : SpatialC1 E b v) {t : ℝ} (ht : t ∈ Icc 0 b)
    (x : M) (w : TangentSpace 𝓘(ℝ, E) x) (hw : g.inner x w w = 1) :
    ‖jetPair (E := E) (u t) x w - jetPair (E := E) (v t) x w‖ ≤ D := by
  have e : jetPair (E := E) ((u - v) t) x w =
      jetPair (E := E) (u t) x w - jetPair (E := E) (v t) x w :=
    Prod.ext rfl (push_sub (hu.slices t ht) (hv.slices t ht) x w)
  rw [← e]
  exact h t ht x w hw

end RicciFlow.HarmonicMaps

end

/-! # The first derivative gain in finite-dimensional Euclidean space -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}

/-- A common component bound gives a vector bound, also for the empty index set. -/
theorem norm_components {x : EuclideanSpace ℝ (Fin n)} {A : ℝ}
    (hn : 0 ≤ A) (h : ∀ i, ‖x i‖ ≤ A) : ‖x‖ ≤ Real.sqrt n * A := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hn, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.sqrt_le_sqrt
  refine (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans_eq ?_
  simp

/-- A common small factor for both components of the first jet, uniform
in the entire forcing. The constant is independent of the length of the slab. -/
theorem vector_response_gain [Nonempty M] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b A : ℝ) (F : ℝ → C(M, EuclideanSpace ℝ (Fin n))),
      b ∈ Icc (0 : ℝ) 1 → ContinuousOn F (Ioo 0 b) → 0 ≤ A →
      (∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A) → JetBound g b (C * Real.sqrt b * A) (vectorResponse g F) := by
  obtain ⟨D, hd, hD⟩ := heat_response_unit g
  refine ⟨Real.sqrt n * max 1 D, by positivity, fun b A F hb hf hn hA T ht x v hv => ?_⟩
  have ht0 := ht.1
  have hs := Real.sqrt_le_sqrt ht.2
  have hr : T ≤ Real.sqrt b := ht.2.trans (Real.le_sqrt_of_sq_le (by
    nlinarith [hb.1, hb.2]))
  have h (i) (t) (h' : t ∈ Ioo 0 b) :=
    (force_component_le F i t).trans (hA t h')
  rw [jetPair, Prod.norm_def]
  apply max_le
  · have e (i : Fin n) : ‖vectorResponse g F T x i‖ ≤ A * T :=
      heat_response_bound g (h i) ht x
    refine (norm_components (by positivity) e).trans ?_
    calc
      _ ≤ Real.sqrt n * (A * Real.sqrt b) := by gcongr
      _ = Real.sqrt n * 1 * Real.sqrt b * A := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hc := (vector_response_c1 g hb hf hn hA).slices T ht
    let w := pushVector (F := E) (vectorResponse g F T) x v
    have e (i : Fin n) : ‖w i‖ ≤ D * A * Real.sqrt T := by
      change ‖(EuclideanSpace.proj i) w‖ ≤ _
      unfold w
      rw [push_observe _ hc]
      exact hD b T A (forceComponent F i) (force_component_continuous hf i)
        (h i) hn hb ht x v hv
    refine (norm_components (by positivity) e).trans ?_
    calc
      _ = Real.sqrt n * D * Real.sqrt T * A := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end RicciFlow.HarmonicMaps

end

/-! # Taking the trace of the quadratic term -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : V → V → V}

/-- Smooth degree-two homogeneity gives the diagonal of a bilinear map.
Differentiate on a line twice at zero. -/
theorem force_diagonal (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a) (z : V) :
    ∃ H : V →L[ℝ] V →L[ℝ] V, ∀ a, H a a = Q z a := by
  let H := fderiv ℝ (fderiv ℝ (Q z)) 0
  refine ⟨(2 : ℝ)⁻¹ • H, fun a => ?_⟩
  let c := fun s : ℝ => s • a
  have hc : ContDiff ℝ ∞ c := contDiff_id.smul contDiff_const
  have hp : ContDiff ℝ ∞ (Q z) :=
    hq.comp (contDiff_const (c := z) |>.prodMk contDiff_id)
  have he := twice_curve hc (hp.contDiffAt (x := c 0))
  have ec : deriv c = fun _ => a := by
    funext s
    simp [c, deriv_smul_const]
  have eq : Q z ∘ c = fun s : ℝ => s ^ 2 • Q z a := funext (hd z a)
  have d (v : V) : deriv (fun s : ℝ => s ^ 2 • v) = fun s => (2 * s) • v := by
    funext s
    rw [deriv_smul_const (by fun_prop), deriv_fun_pow (by fun_prop)]
    norm_num
  rw [eq, d, deriv_smul_const (by fun_prop), ec] at he
  have e : (2 : ℝ) • Q z a = H a a := by simpa [c, H] using he
  change (2 : ℝ)⁻¹ • H a a = Q z a
  rw [← e, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

variable [NeZero (Module.finrank ℝ E)]

/-- Trace the nonlinear contribution along orthonormal directions. -/
def forceTrace (Q : V → V → V) (u : M → V) (x : M) : V :=
  ∑ i, Function.uncurry Q (jetPair (E := E) u x (smoothOrthoFrame g x i x))

/-- Both orthonormal sums compute the same vector-valued trace. -/
theorem force_trace_frame (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    (u : M → V) (x : M) (A : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) x)
    (ha : ∀ i j, g.inner x (A i) (A j) = if i = j then 1 else 0) :
    forceTrace g Q u x = ∑ i, Q (u x) (pushVector (F := E) u x (A i)) := by
  obtain ⟨H, hH⟩ := force_diagonal hq hd (u x)
  let L := pushVector (F := E) u x
  let D := H.bilinearComp L L
  have hx := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
  have h := (orthonormal_basis_bilin_trace_chartα g x hx D
    (fun i => smoothOrthoFrame g x i x) (smoothOrthoFrame_orthonormal_at_center g x)).trans
    (orthonormal_basis_bilin_trace_chartα g x hx D A ha).symm
  simp only [forceTrace, jetPair, Function.uncurry_apply_pair, ← hH]
  exact h

omit [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ E] in
/-- Evaluate the pair along a continuously varying tangent field. -/
theorem jet_pair_continuous {u : ℝ → M → V} {b : ℝ} (hu : SpatialC1 E b u)
    {W : ∀ x, TangentSpace 𝓘(ℝ, E) x}
    (hw : Continuous (fun x => (⟨x, W x⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    ContinuousOn (fun z : ℝ × M => jetPair (E := E) (u z.1) z.2 (W z.2))
      (Icc 0 b ×ˢ univ) :=
  hu.joint.prodMk (hu.spatial.comp
    (continuous_fst.prodMk (hw.comp continuous_snd)).continuousOn
    (fun _ hz => ⟨hz.1, mem_univ _⟩))

/-- Hold the center fixed locally. The centered basis is needed only at
the single point at which the trace is being evaluated. -/
theorem force_trace_continuous [T2Space M] (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    {u : ℝ → M → V} {b : ℝ} (hu : SpatialC1 E b u) :
    ContinuousOn (fun p : ℝ × M => forceTrace g Q (u p.1) p.2) (Icc 0 b ×ˢ univ) := by
  intro p hp
  have hw (i) := jet_pair_continuous hu (W := smoothOrthoFrame g p.2 i)
    (smoothOrthoFrame_smooth g p.2 i).continuous
  have hs : ContinuousOn (fun z : ℝ × M => ∑ i, Function.uncurry Q
      (jetPair (E := E) (u z.1) z.2 (smoothOrthoFrame g p.2 i z.2))) (Icc 0 b ×ˢ univ) :=
    continuousOn_finsetSum _ fun i _ => hq.continuous.comp_continuousOn (hw i)
  apply (hs p hp).congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto p)
    (smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓘(ℝ, E)) p.2))] with z hz
  exact force_trace_frame g hq hd (u z.1) z.2 _ (smoothOrthoFrame_orthonormal g p.2 hz)

end RicciFlow.HarmonicMaps

end

/-! # Uniform estimates for the nonlinear trace -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : V → V → V}

variable [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ V]

/-- Bound the nonlinear force and its Lipschitz constant on a prescribed
first-jet ball, before choosing a time or initial map. -/
theorem force_trace_bounds (hq : ContDiff ℝ ∞ (Function.uncurry Q)) (D : ℝ) :
    ∃ R L : ℝ, 0 ≤ R ∧ 0 ≤ L ∧
    ∀ (b : ℝ) (u : ℝ → M → V), JetBound g b D u →
    ∀ t ∈ Icc (0 : ℝ) b, ∀ x, ‖forceTrace g Q (u t) x‖ ≤ R ∧
      ∀ (v : ℝ → M → V), JetBound g b D v → ∀ d : ℝ,
      (∀ w : TangentSpace 𝓘(ℝ, E) x, g.inner x w w = 1 →
        ‖jetPair (E := E) (u t) x w - jetPair (E := E) (v t) x w‖ ≤ d) →
      ‖forceTrace g Q (u t) x - forceTrace g Q (v t) x‖ ≤ L * d := by
  let S := Metric.closedBall (0 : V × V) D
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn hq.continuous.continuousOn
  obtain ⟨K, hK⟩ := (hq.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact hs
  let m := Module.finrank ℝ E
  refine ⟨m * |A|, m * (K : ℝ), by positivity, by positivity, fun b u hu t ht x => ?_⟩
  let e := fun i => smoothOrthoFrame g x i x
  let Z := fun (f : M → V) i => jetPair (E := E) f x (e i)
  have h1 (i) : g.inner x (e i) (e i) = 1 := by
    simpa [e] using smoothOrthoFrame_orthonormal_at_center g x i i
  have hZ (v : ℝ → M → V) (hv : JetBound g b D v) (i) : Z (v t) i ∈ S := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hv t ht x _ (h1 i)
  constructor
  · unfold forceTrace
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ =>
      (hA (Z (u t) i) (hZ u hu i)).trans (le_abs_self _))).trans_eq ?_)
    simp [m]
  · intro v hv d hd
    unfold forceTrace
    rw [← Finset.sum_sub_distrib]
    have he (i) := (hK.norm_sub_le (hZ u hu i) (hZ v hv i)).trans
      (mul_le_mul_of_nonneg_left (hd _ (h1 i)) K.coe_nonneg)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans_eq ?_)
    simp [m, mul_assoc]

end RicciFlow.HarmonicMaps

end

/-! # Solving for a continuous forcing by contraction -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.HarmonicMaps

variable {V : Type*} [NormedAddCommGroup V]

/-- A pointwise contraction with a uniform constant on the closed slab
has a continuous fixed point. Inputs are measured on the open interval,
and the operator produces the endpoint values as well. -/
theorem forcing_fixed_point [CompleteSpace V] {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {b R q : ℝ} (hr : 0 ≤ R) (hq : 0 ≤ q) (h1 : q < 1)
    (H : (ℝ → C(M, V)) → ℝ → M → V)
    (hm : ∀ F : ℝ → C(M, V), ContinuousOn F (Ioo 0 b) →
      (∀ s ∈ Ioo 0 b, ‖F s‖ ≤ R) →
      ContinuousOn (Function.uncurry (H F)) (Icc 0 b ×ˢ univ) ∧
        ∀ t ∈ Icc 0 b, ∀ x, ‖H F t x‖ ≤ R)
    (hd : ∀ F G : ℝ → C(M, V), ContinuousOn F (Ioo 0 b) → ContinuousOn G (Ioo 0 b) →
      (∀ s ∈ Ioo 0 b, ‖F s‖ ≤ R) → (∀ s ∈ Ioo 0 b, ‖G s‖ ≤ R) →
      ∀ d : ℝ, 0 ≤ d → (∀ s ∈ Ioo 0 b, ‖F s - G s‖ ≤ d) →
      ∀ t ∈ Icc 0 b, ∀ x, ‖H F t x - H G t x‖ ≤ q * d) :
    ∃ F : ℝ → C(M, V), ContinuousOn F (Icc 0 b) ∧
      (∀ s ∈ Icc 0 b, ‖F s‖ ≤ R) ∧ ∀ t ∈ Icc 0 b, ∀ x, F t x = H F t x := by
  let I := Icc (0 : ℝ) b
  let X := C(I, C(M, V))
  let S := Metric.closedBall (0 : X) R
  have hsc : IsClosed S := Metric.isClosed_closedBall
  let : CompleteSpace S := hsc.isComplete.completeSpace_coe
  let : Nonempty S := (Metric.nonempty_closedBall.mpr hr).to_subtype
  let ext := fun (f : S) (t : ℝ) => if h : t ∈ I then f.val ⟨t, h⟩ else (0 : C(M, V))
  have he (f : S) (t : ℝ) (h : t ∈ I) : ext f t = f.val ⟨t, h⟩ := dite_eq_left h
  have hc (f : S) : ContinuousOn (ext f) I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact f.val.continuous.congr fun t => (he f t t.property).symm
  have hl (f : S) (s : ℝ) (hs : s ∈ I) : ‖ext f s‖ ≤ R := by
    rw [he f s hs]
    exact (f.val.norm_coe_le_norm _).trans (by
      simpa only [S, Metric.mem_closedBall, dist_zero_right] using f.property)
  have ho (f : S) := (hc f).mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := b))
  have hR (f : S) (s : ℝ) (hs : s ∈ Ioo 0 b) := hl f s (Ioo_subset_Icc_self hs)
  have h (f : S) := hm (ext f) (ho f) (hR f)
  let Φ (f : S) : C(I × M, V) :=
    ⟨fun z => H (ext f) z.1 z.2, (h f).1.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨z.1.property, mem_univ _⟩)⟩
  have hin (f : S) : (Φ f).curry ∈ S := by
    rw [Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ hr]
    exact fun t => (ContinuousMap.norm_le _ hr).mpr ((h f).2 t t.property)
  let P : S → S := fun f => ⟨(Φ f).curry, hin f⟩
  have hp : ContractingWith ⟨q, hq⟩ P := by
    refine ⟨h1, LipschitzWith.of_dist_le_mul (fun f k => ?_)⟩
    change dist (Φ f).curry (Φ k).curry ≤ q * dist f.val k.val
    rw [dist_eq_norm, dist_eq_norm]
    have hn : 0 ≤ q * ‖f.val - k.val‖ := by positivity
    refine (ContinuousMap.norm_le _ hn).mpr (fun t => (ContinuousMap.norm_le _ hn).mpr ?_)
    apply hd (ext f) (ext k) (ho f) (ho k) (hR f) (hR k) _ (norm_nonneg _) _ t t.property
    intro s hs
    rw [he f s (Ioo_subset_Icc_self hs), he k s (Ioo_subset_Icc_self hs)]
    exact (f.val - k.val).norm_coe_le_norm _
  let f := hp.fixedPoint P
  have eq : P f = f := hp.fixedPoint_isFixedPt
  refine ⟨ext f, hc f, hl f, fun t ht x => ?_⟩
  rw [he f t ht]
  exact congrArg (fun k : S => k.val ⟨t, ht⟩ x) eq.symm

end RicciFlow.HarmonicMaps

end

/-! # A time chosen before the initial map -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}

/-- Both the size of the correction and the contraction factor can be
controlled by one positive time. There is no division by a Lipschitz constant. -/
theorem small_force_time (C L R : ℝ) :
    ∃ b ∈ Ioc (0 : ℝ) 1, C * Real.sqrt b * R ≤ 1 ∧ L * (C * Real.sqrt b) < 1 := by
  have h : Tendsto (fun t : ℝ => C * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (x := (0 : ℝ)) (s := Ioi 0)).tendsto.sqrt.const_mul C
  have hr : Tendsto (fun t : ℝ => C * Real.sqrt t * R) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.mul_const R
  have hl : Tendsto (fun t : ℝ => L * (C * Real.sqrt t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.const_mul L
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 1 ∧
      C * Real.sqrt t * R ≤ 1 ∧ L * (C * Real.sqrt t) < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
      hr (Iio_mem_nhds zero_lt_one), hl (Iio_mem_nhds zero_lt_one)] with t ht ht' h1 h2
    exact ⟨⟨ht, (show t < 1 from ht').le⟩, (show C * Real.sqrt t * R < 1 from h1).le, h2⟩
  exact he.exists

/-- The two inhomogeneous solutions have the same free term. It cancels
before any estimate is applied. -/
theorem response_difference (hf : ContinuousOn F (Ioo 0 b))
    (hg : ContinuousOn G (Ioo 0 b)) (hA : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ A)
    (hB : ∀ t ∈ Ioo 0 b, ‖G t‖ ≤ A) (W : ℝ → M → EuclideanSpace ℝ (Fin n))
    {D : ℝ} (h : JetBound g b D (vectorResponse g (F - G))) :
    JetBound g b D ((W + vectorResponse g F) - (W + vectorResponse g G)) := by
  rw [add_sub_add_left_eq_sub]
  intro t ht
  have h' := h t ht
  rw [vector_response_sub g hf hg hA hB ht.2] at h'
  exact h'

/-- An initial field, its correction by a continuous forcing, and the new
forcing computed from the corrected field. -/
def forceUpdate (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)) (W : ℝ → M → EuclideanSpace ℝ (Fin n))
    (F : ℝ → C(M, EuclideanSpace ℝ (Fin n))) (t : ℝ) : M → EuclideanSpace ℝ (Fin n) :=
  forceTrace g Q ((W + vectorResponse g F) t)

end RicciFlow.HarmonicMaps

end

/-! # The nonlinear integral equation on a uniform time interval -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}

/-- Uniform short-time solution of the quadratic integral equation for
every free term in a given first-jet ball. The solution and its spatial
differential are jointly continuous on the whole slab. -/
theorem quadratic_integral_equation [Nonempty M]
    {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a) (D : ℝ) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ∃ R : ℝ, 0 ≤ R ∧
      ∀ W : ℝ → M → EuclideanSpace ℝ (Fin n), SpatialC1 E b W → JetBound g b D W →
      ∃ F : ℝ → C(M, EuclideanSpace ℝ (Fin n)), ContinuousOn F (Icc 0 b) ∧
        (∀ t ∈ Icc 0 b, ‖F t‖ ≤ R) ∧ (∀ t ∈ Icc 0 b, ∀ x, F t x = forceUpdate g Q W F t x) ∧
        SpatialC1 E b (W + vectorResponse g F) ∧
        JetBound g b (D + 1) (W + vectorResponse g F) ∧ (W + vectorResponse g F) 0 = W 0 := by
  obtain ⟨C, hc, hC⟩ := vector_response_gain g n
  obtain ⟨R, L, hr, hl, hL⟩ := force_trace_bounds g hq (D + 1)
  obtain ⟨b, hb, hsize, hsmall⟩ := small_force_time C L R
  have hb' : b ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hb
  refine ⟨b, hb, R, hr, fun W hw hW => ?_⟩
  let P := fun F => W + vectorResponse g F
  have hP (F : ℝ → C(M, EuclideanSpace ℝ (Fin n))) (hf : ContinuousOn F (Ioo 0 b))
      (hF : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ R) : SpatialC1 E b (P F) ∧ JetBound g b (D + 1) (P F) := by
    have hu := vector_response_c1 g hb' hf hr hF
    exact ⟨hw.add hu, hW.add ((hC b R F hb' hf hr hF).mono hsize) hw hu⟩
  have hm (F : ℝ → C(M, EuclideanSpace ℝ (Fin n))) (hf : ContinuousOn F (Ioo 0 b))
      (hF : ∀ t ∈ Ioo 0 b, ‖F t‖ ≤ R) :
      ContinuousOn (Function.uncurry (forceUpdate g Q W F)) (Icc 0 b ×ˢ univ) ∧
        ∀ t ∈ Icc 0 b, ∀ x, ‖forceUpdate g Q W F t x‖ ≤ R := by
    obtain ⟨hs, hu⟩ := hP F hf hF
    exact ⟨force_trace_continuous g hq hd hs, fun t ht x => (hL b (P F) hu t ht x).1⟩
  have hfix := forcing_fixed_point hr (by positivity) hsmall (forceUpdate g Q W) hm
  have he : ∃ F : ℝ → C(M, EuclideanSpace ℝ (Fin n)), ContinuousOn F (Icc 0 b) ∧
      (∀ s ∈ Icc 0 b, ‖F s‖ ≤ R) ∧
      ∀ t ∈ Icc 0 b, ∀ x, F t x = forceUpdate g Q W F t x := by
    apply hfix
    intro F G hf hg hF hG d h0 hδ t ht x
    obtain ⟨hs, hu⟩ := hP F hf hF
    obtain ⟨hs', hu'⟩ := hP G hg hG
    have hj := response_difference g hf hg hF hG W (hC b d (F - G) hb' (hf.sub hg) h0 hδ)
    have hlip := (hL b (P F) hu t ht x).2 (P G) hu' _ (hj.difference hs hs' ht x)
    exact hlip.trans_eq (by ring)
  obtain ⟨F, hf, hF, eq⟩ := he
  obtain ⟨hs, hu⟩ := hP F (hf.mono Ioo_subset_Icc_self)
    (fun t ht => hF t (Ioo_subset_Icc_self ht))
  refine ⟨F, hf, hF, eq, hs, hu, ?_⟩
  rw [Pi.add_apply, vector_response_zero, add_zero]

end RicciFlow.HarmonicMaps

end

/-! # Propagation of the initial derivative bound for scalar heat -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
local instance initialMeasurable : MeasurableSpace M := borel M
local instance initialBorel : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
/-- The time derivative in the scalar Bochner formula, with the metric fixed. -/
theorem heat_gradient_time {D : RealTimeInterval} {u : ℝ → M → ℝ}
    (hu : IsHeatOnStationary D g u) {t : ℝ} (ht : t ∈ D.regular) (x : M) :
    HasDerivAt (fun s => normGradSqFun g (u s) x)
      (2 * g.inner x (gradFun g (u t) x)
        (gradFun g (ΔG g ⟨u t, hu.sliceSmooth t (D.regular_subset ht)⟩) x)) t := by
  have e : (fun y => deriv (fun s => u s y) t) =
      ΔG g ⟨u t, hu.sliceSmooth t (D.regular_subset ht)⟩ := by
    funext y
    rw [(hu.equation t ht y).deriv, zero_mul, add_zero]
    exact laplacianAt_eq_delta (stationaryMetricFamily g) t (hu.sliceSmooth t
      (D.regular_subset ht)) rfl y
  have h := gradientFun_time_deriv g u hu.jointSmooth ht (x := x)
  have h' := hasDerivAt_inner_self_of_hasDerivAt g x h
  rw [e, g.symm] at h'
  simpa only [gradient_eq_gradFun, normGradSqFun] using h'

omit [CompactSpace M] in
/-- Bochner's identity and the Ricci lower bound make the squared gradient
a subsolution with potential 2K. -/
theorem heat_gradient_subsolution {T K : ℝ} (ht : 0 ≤ T)
    (hr : ∀ x v, -K * g.inner x v v ≤ ricciTensor g x v v) {u : ℝ → M → ℝ}
    (hu : IsHeatOnStationary (RealTimeInterval.closed 0 T ht) g u)
    (hs : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ)) :
    IsHeatPotSubsolutionOn (RealTimeInterval.closed 0 T ht) (stationaryMetricFamily g)
      (fun _ _ => 2 * K) (fun s => normGradSqFun g (u s)) := by
  refine ⟨normGradSqFun_contMDiffOn g u hu.jointSmooth, ?_,
    fun t h => normGradSqFun_contMDiff g (hu.sliceSmooth t h),
    fun _ h x => (heat_gradient_time g hu h x).differentiableAt, ?_⟩
  · exact fun p hp => (normGradSqFun_contMDiffWithinAt (Icc 0 T) g u hs hp.1 p.2).continuousWithinAt
  · intro t h x
    have ht' := hu.sliceSmooth t ((RealTimeInterval.closed 0 T ht).regular_subset h)
    have hb := bochner_pointwise_grad_normSq_of_boundaryless g ht' x
    have hn : 0 ≤ frobeniusSqGradVector g (fun y => gradFun g (u t) y) x :=
      Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg g _ _
    rw [(heat_gradient_time g hu h x).deriv,
      laplacianAt_eq_delta (stationaryMetricFamily g) t (normGradSqFun_contMDiff g ht') rfl]
    change _ ≤ ΔG g ⟨_, normGradSqFun_contMDiff g ht'⟩ x + _
    rw [hb]
    unfold normGradSqFun
    linarith [hr x (gradFun g (u t) x)]

/-- The bound is nonsingular as time tends to zero. It requires an initial
gradient bound. -/
theorem heat_gradient_propagation {K : ℝ}
    (hr : ∀ x v, -K * g.inner x v v ≤ ricciTensor g x v v) (f : SmoothScalar g)
    {D : ℝ} (hd : ∀ x, normGradSqFun g f.toFun x ≤ D)
    {t : ℝ} (ht : 0 ≤ t) (x : M) :
    normGradSqFun g (scalarHeatFlow g (smoothToLp g f) t) x ≤ Real.exp (2 * K * t) * D := by
  let u := scalarHeatFlow g (smoothToLp g f)
  have hs := scalarHeatFlow_smoothInitial_contMDiffOn_closed g f
    (show 0 < t + 1 by linarith)
  have hu := scalarHeatFlow_isHeatOnStationary_smoothInitial g f ht
  have h := heat_gradient_subsolution g ht hr hu (hs.mono
    (prod_mono (Icc_subset_Icc_right (by linarith)) Subset.rfl))
  have he : u 0 = f.toFun := funext (scalarHeatFlow_smoothInitial_zero_apply g f)
  exact finite_time_bound g ht (fun s => normGradSqFun g (u s)) h (by rw [he]; exact hd) x

end RicciFlow.HarmonicMaps

end

/-! # Spatial derivatives on a closed time slab -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {b : ℝ} {u v : ℝ → M → V}

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- Inserting a zero time component recovers the ordinary spatial
derivative, even at a time endpoint. -/
theorem closed_slice_derivative {t : ℝ} (ht : t ∈ Icc 0 b)
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞
      (Function.uncurry u) (Icc 0 b ×ˢ univ))
    (x : M) (w : TangentSpace 𝓘(ℝ, E) x) :
    pushVector (F := E) (u t) x w =
      mfderivWithin (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) (Function.uncurry u)
        (Icc 0 b ×ˢ univ) (t, x) (0, w) := by
  let i := fun y : M => (t, y)
  have h : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ).prod 𝓘(ℝ, E)) i x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have he := mfderivWithin_comp x (f := i) (hu.mdifferentiableOn (by simp) (i x)
    ⟨ht, mem_univ _⟩) (h.mdifferentiableWithinAt (s := univ))
    (fun _ _ => ⟨ht, mem_univ _⟩) (uniqueMDiffOn_univ _ (mem_univ x))
  rw [mfderivWithin_univ, mfderivWithin_univ, show i = fun y => (t, y) from rfl,
    mfderiv_prod_right] at he
  exact congrArg (fun d => d w) he

/-- The tangent map within the slab is continuous. Restricting it to
purely spatial vectors gives continuity up to both end slices. -/
theorem spatial_of_closed_slab (hb : 0 < b)
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞
      (Function.uncurry u) (Icc 0 b ×ˢ univ)) :
    SpatialC1 E b u := by
  refine ⟨fun t ht => ?_, hu.continuousOn, ?_⟩
  · have he : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞ (fun y : M => (t, y)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hu.comp_contMDiff he (fun _ => ⟨ht, mem_univ _⟩)).of_le (by simp)
  · have hr : UniqueMDiffOn 𝓘(ℝ) (Icc 0 b) :=
      uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_Icc hb)
    have hc := hu.continuousOn_tangentMapWithin (by simp) (hr.prod uniqueMDiffOn_univ)
    have hz : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type)) := contMDiff_zeroSection ℝ _
    have hi := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := ℝ)
      (I' := 𝓘(ℝ, E)) (M' := M) (n := 1)).continuous.comp
      ((hz.continuous.comp continuous_fst).prodMk continuous_snd)
    have ht := hc.comp hi.continuousOn
      (s := Icc 0 b ×ˢ (univ : Set (TangentBundle 𝓘(ℝ, E) M)))
      (fun _ h => ⟨h.1, mem_univ _⟩)
    exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous.snd.comp_continuousOn ht).congr
      fun z hz' => closed_slice_derivative hz'.1 hu z.2.1 z.2.2

end RicciFlow.HarmonicMaps

end

/-! # The free heat evolution in each coordinate -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
local instance linearMeasurable : MeasurableSpace M := borel M
local instance linearBorel : BorelSpace M := ⟨rfl⟩

variable {n : ℕ}

/-- A smooth coordinate of the vector-valued initial map. -/
def initialComponent (f : C(M, EuclideanSpace ℝ (Fin n)))
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f)
    (i : Fin n) : SmoothScalar g :=
  ⟨fun x => f x i, (EuclideanSpace.proj i).contMDiff.comp hf⟩

/-- The free term with its exact initial value, using the scalar spectral
solution for smooth data on the original closed Riemannian manifold. -/
def freeHeat (f : C(M, EuclideanSpace ℝ (Fin n)))
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f) (t : ℝ) (x : M) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => scalarHeatFlow g (smoothToLp g (initialComponent g f hf i)) t x)

variable (f : C(M, EuclideanSpace ℝ (Fin n)))
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f)

theorem free_heat_zero : freeHeat g f hf 0 = f := by
  ext x i
  exact scalarHeatFlow_smoothInitial_zero_apply g (initialComponent g f hf i) x

/-- At positive time all components agree with the heat kernel formula. -/
theorem free_heat_kernel {t : ℝ} (ht : 0 < t) (x : M) (i : Fin n) :
    freeHeat g f hf t x i = heatAverage g t (fun y => f y i) x :=
  (integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g (initialComponent g f hf i) ht x).symm

/-- Smoothness of the scalar solutions on a closed slab supplies the
joint continuity of the initial spatial differential. -/
theorem free_heat_c1 {b : ℝ} (hb : 0 < b) : SpatialC1 E b (freeHeat g f hf) := by
  apply spatial_components
  intro i
  exact spatial_of_closed_slab hb
    (scalarHeatFlow_smoothInitial_contMDiffOn_closed g (initialComponent g f hf i) hb)

omit [T2Space M] [CompactSpace M] in
/-- Parseval in the source bounds the initial gradient of every component
by the full trace. -/
theorem component_gradient_le (i : Fin n) (x : M) :
    normGradSqFun g (initialComponent g f hf i).toFun x ≤ flatTrace g f x := by
  let u := (initialComponent g f hf i).toFun
  have he := inner_self_eq_sum_sq_of_orthonormalBasis g x (smoothOrthoFrameBasis g x)
    (by simpa only [smoothOrthoFrameBasis_apply] using
      smoothOrthoFrame_orthonormal_at_center g x) (gradFun g u x)
  change g.inner x (gradFun g u x) (gradFun g u x) ≤ _
  rw [he]
  apply Finset.sum_le_sum
  intro j _
  rw [smoothOrthoFrameBasis_apply, inner_gradFun]
  have hp := push_observe (EuclideanSpace.proj i) (hf.of_le (by simp))
    x (smoothOrthoFrame g x j x)
  have h : ‖pushVector (F := E) u x (smoothOrthoFrame g x j x)‖ ≤
      ‖pushVector (F := E) f x (smoothOrthoFrame g x j x)‖ := by
    rw [← show _ = pushVector (F := E) u x (smoothOrthoFrame g x j x) from hp]
    exact PiLp.norm_apply_le _ _
  change (pushVector (F := E) u x (smoothOrthoFrame g x j x)) ^ 2 ≤ _
  rw [← sq_abs, ← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end RicciFlow.HarmonicMaps

end

/-! # A uniform first-jet bound from the initial trace -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
local instance fieldMeasurable : MeasurableSpace M := borel M
local instance fieldBorel : BorelSpace M := ⟨rfl⟩

variable {n : ℕ}

/-- Every component obeys the initial value bound, including at time zero. -/
theorem free_heat_value {A : ℝ} {f : C(M, EuclideanSpace ℝ (Fin n))}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f)
    (hA : ∀ y, ‖f y‖ ≤ A) {t : ℝ} (ht : 0 ≤ t) (x : M) (i : Fin n) :
    ‖freeHeat g f hf t x i‖ ≤ A := by
  have h (y) := (PiLp.norm_apply_le (f y) i).trans (hA y)
  rcases ht.eq_or_lt with h0 | hp
  · rw [← h0, free_heat_zero]
    exact h x
  · rw [free_heat_kernel g f hf hp, Real.norm_eq_abs]
    exact heat_average_bound g hp h x

/-- The derivative of one free component in any unit direction is
controlled by the initial trace bound, uniformly up to time one. -/
theorem free_heat_direction {K D : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hr : ∀ x v, -K * g.inner x v v ≤ ricciTensor g x v v)
    {f : C(M, EuclideanSpace ℝ (Fin n))}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f)
    (hD : ∀ x, flatTrace g f x ≤ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (hv : g.inner x v v = 1) (i : Fin n) :
    ‖pushVector (F := E) (freeHeat g f hf t) x v i‖ ≤ Real.sqrt (Real.exp (2 * K) * D) := by
  let u := fun y => freeHeat g f hf t y i
  have hb : normGradSqFun g u x ≤ Real.exp (2 * K * t) * D :=
    heat_gradient_propagation g hr (initialComponent g f hf i)
      (fun y => (component_gradient_le g f hf i y).trans (hD y)) ht.1 x
  have he := push_observe (EuclideanSpace.proj i)
    ((free_heat_c1 g f hf zero_lt_one).slices t ht) x v
  have hc := abs_inner_le_sqrt_mul_sqrt g x (gradFun g u x) v
  rw [hv, Real.sqrt_one, mul_one, inner_gradFun] at hc
  change ‖(EuclideanSpace.proj i) _‖ ≤ _
  rw [he]
  change |(pushVector (F := E) u x v)| ≤ _
  apply hc.trans
  apply Real.sqrt_le_sqrt
  refine hb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hd)
  exact mul_le_of_le_one_right (by positivity) ht.2

/-- One number controls every free field with values initially in the
given compact set and with the prescribed initial trace cap. -/
theorem free_heat_bound (n : ℕ) {S : Set (EuclideanSpace ℝ (Fin n))} (hs : IsCompact S)
    {D : ℝ} (hd : 0 ≤ D) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (f : C(M, EuclideanSpace ℝ (Fin n)))
      (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f),
      (∀ x, f x ∈ S) → (∀ x, flatTrace g f x ≤ D) →
      JetBound g 1 R (freeHeat g f hf) := by
  obtain ⟨K, hk, hr⟩ := exists_ricci_bound g
  have hK (x) (v) : -K * g.inner x v v ≤ ricciTensor g x v v := by
    rw [neg_mul]
    exact (abs_le.mp (hr x v)).1
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  let B := Real.sqrt (Real.exp (2 * K) * D)
  refine ⟨max (Real.sqrt n * |A|) (Real.sqrt n * B), le_max_of_le_left (by positivity),
    fun f hf hu hD t ht x v hv => ?_⟩
  have ha (y) : ‖f y‖ ≤ |A| := (hA (f y) (hu y)).trans (le_abs_self _)
  rw [jetPair, Prod.norm_def]
  exact max_le_max (norm_components (abs_nonneg A) (free_heat_value g hf ha ht.1 x))
    (norm_components (Real.sqrt_nonneg _) (free_heat_direction g hk hd hK hf hD ht x v hv))

end RicciFlow.HarmonicMaps

end

/-! # Uniform existence for the integral equation -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- A mild solution. The forcing is the trace of the actual spatial
differential. Each scalar coordinate satisfies Duhamel's equation. -/
structure MildArc (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)) (f : C(M, EuclideanSpace ℝ (Fin n))) (b : ℝ) where
  u : ℝ → M → EuclideanSpace ℝ (Fin n)
  force : ℝ → C(M, EuclideanSpace ℝ (Fin n))
  initial : u 0 = f
  spatial : SpatialC1 E b u
  continuous : ContinuousOn force (Icc 0 b)
  trace : ∀ t ∈ Icc 0 b, ∀ x, force t x = forceTrace g Q (u t) x
  integral : ∀ t ∈ Ioc 0 b, ∀ x i, u t x i =
    heatAverage g t (fun y => f y i) x + heatResponse g (forceComponent force i) t x

/-- A common lifespan from a compact range and a bound on the initial
squared differential. No cutoff or support hypothesis on Q is needed. -/
theorem uniform_mild_existence [Nonempty M]
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hs : IsCompact S) {D : ℝ} (hn : 0 ≤ D) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ∃ A R : ℝ, 0 ≤ A ∧ 0 ≤ R ∧
      ∀ f : C(M, EuclideanSpace ℝ (Fin n)),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f →
      (∀ x, f x ∈ S) → (∀ x, flatTrace g f x ≤ D) →
      ∃ Y : MildArc g Q f b, JetBound g b A Y.u ∧ ∀ t ∈ Icc 0 b, ‖Y.force t‖ ≤ R := by
  obtain ⟨B, hb, hB⟩ := free_heat_bound g n hs hn
  obtain ⟨b, ht, R, hr, h⟩ := quadratic_integral_equation g hq hd B
  refine ⟨b, ht, B + 1, R, by positivity, hr, fun f hf hv hD => ?_⟩
  obtain ⟨F, hc, hl, he, hu, hj, h0⟩ :=
    h (freeHeat g f hf) (free_heat_c1 g f hf ht.1) ((hB f hf hv hD).restrict ht.2)
  refine ⟨⟨freeHeat g f hf + vectorResponse g F, F, h0.trans (free_heat_zero g f hf),
    hu, hc, he, ?_⟩, hj, hl⟩
  intro t ts x i
  exact congrArg (· + heatResponse g (forceComponent F i) t x)
    (free_heat_kernel g f hf ts.1 x i)

end RicciFlow.HarmonicMaps

end

/-! # Positive heat time as a bounded linear observation -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

local instance pairingMeasurable : MeasurableSpace M := borel M
local instance pairingBorel : BorelSpace M := ⟨rfl⟩

/-- The semigroup law as an equality of ordinary functions on M. -/
theorem heat_average_add_time {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : M → ℝ} (hf : Continuous f) :
    heatAverage g s (heatAverage g t f) = heatAverage g (s + t) f := by
  obtain ⟨u, he, hu⟩ := heat_average_slice g ht hf
  rw [← he, ← hu s hs]
  exact funext (integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g u hs)

/-- Observe the result of a positive heat step at a fixed point. -/
def heatObservation (s : ℝ) (hs : 0 < s) (x : M) : C(M, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => heatAverage g s f x
      map_add' := by
        intro f k
        have h := congrFun (heat_average_sub g hs (f + k).continuous k.continuous) x
        rw [show ⇑(f + k) - ⇑k = ⇑f by ext; simp, Pi.sub_apply] at h
        exact (sub_eq_iff_eq_add.mp h.symm)
      map_smul' := by
        intro c f
        change heatAverage g s (fun y => c * f y) x = c * heatAverage g s f x
        rw [heatAverage, heatAverage, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y => by ring) }
    1 (fun f => by
      rw [one_mul]
      exact heat_average_bound g hs (fun y => f.norm_coe_le_norm y) x)

/-- A first heat step on a continuous input, bundled for integration in
the uniform norm. The zero-time convention will never affect an integral. -/
def heatSlice (s : ℝ) (f : C(M, ℝ)) : C(M, ℝ) :=
  if hs : 0 < s then ⟨heatAverage g s f, (heat_average_smooth g hs f.continuous).continuous⟩
  else f

theorem heat_slice_apply {s : ℝ} (hs : 0 < s) (f : C(M, ℝ)) :
    ⇑(heatSlice g s f) = heatAverage g s f := by
  rw [heatSlice, dite_eq_left hs]
  rfl

end RicciFlow.HarmonicMaps

end

/-! # Carrying the heat integral forward to a later time -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {F : ℝ → C(M, ℝ)} {b r t : ℝ}

/-- Integrability in the space of continuous functions. The kernel can
become singular at the upper endpoint, but its mass stays one. -/
theorem heated_forcing_integrable (hf : ContinuousOn F (Icc 0 b)) (hr : r ∈ Icc 0 b) :
    IntegrableOn (fun s => heatSlice g (r - s) (F s)) (Ioo 0 r) := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have h (s) (hs : s ∈ Ioo 0 r) : 0 < r - s := sub_pos.mpr hs.2
  have hi : Ioo 0 r ⊆ Icc 0 b := fun _ hs => ⟨hs.1.le, hs.2.le.trans hr.2⟩
  have hc : ContinuousOn (fun s => heatSlice g (r - s) (F s)) (Ioo 0 r) := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    refine (heat_average_continuous g (continuous_const.sub continuous_fst).continuousOn
      (fun z hz => h z.1 hz.1) (hf.comp continuous_fst.continuousOn (fun _ hz => hi hz.1))
      continuous_snd.continuousOn).congr ?_
    exact fun z hz => congrFun (heat_slice_apply g (h _ hz.1) (F z.1)) z.2
  apply (integrableOn_const (C := |A|) (μ := volume) (s := Ioo 0 r)
    (by rw [Real.volume_Ioo]; finiteness)).mono' (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  apply (ContinuousMap.norm_le _ (abs_nonneg A)).mpr
  intro x
  rw [heat_slice_apply g (h s hs)]
  exact heat_average_bound g (h s hs)
    (fun y => ((F s).norm_coe_le_norm y).trans ((hA s (hi hs)).trans (le_abs_self _))) x

/-- Exchange elapsed time for source time in the integral. -/
theorem heat_response_as_integral (hf : ContinuousOn F (Icc 0 b)) (hr : r ∈ Icc 0 b) (x : M) :
    heatResponse g F r x = (∫ s in Ioo 0 r, heatSlice g (r - s) (F s)) x := by
  rw [ContinuousMap.integral_apply (heated_forcing_integrable g hf hr)]
  let W := fun s => heatAverage g s (F (r - s)) x
  have he : (∫ s in Ioo 0 r, W s) = ∫ s in Ioo 0 r, W (r - s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1,
      intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  refine he.trans (setIntegral_congr_fun measurableSet_Ioo ?_)
  intro s hs
  simp [W, heat_slice_apply g (sub_pos.mpr hs.2)]

/-- Carry a mild identity from r to a fixed later time t. In the integral
the two heat times add to t−s, independently of r. -/
theorem heat_restart (hf : ContinuousOn F (Icc 0 b)) (hr : r ∈ Ioc 0 b) (ht : r < t)
    {f u : M → ℝ} (h0 : Continuous f) (hu : Continuous u)
    (he : ∀ x, u x = heatAverage g r f x + heatResponse g F r x) (x : M) :
    heatAverage g (t - r) u x = heatAverage g t f x +
      ∫ s in (0 : ℝ)..r, heatAverage g (t - s) (F s) x := by
  let L := heatObservation g (t - r) (sub_pos.mpr ht) x
  let U : C(M, ℝ) := ⟨u, hu⟩
  let P : C(M, ℝ) := ⟨heatAverage g r f, (heat_average_smooth g hr.1 h0).continuous⟩
  let W := fun s => heatSlice g (r - s) (F s)
  have eq : U = P + ∫ s in Ioo 0 r, W s := by
    ext y
    exact (he y).trans (congrArg (heatAverage g r f y + ·)
      (heat_response_as_integral g hf (Ioc_subset_Icc_self hr) y))
  have hp : L P = heatAverage g t f x := by
    change heatAverage g (t - r) (heatAverage g r f) x = _
    rw [heat_average_add_time g (sub_pos.mpr ht) hr.1 h0, sub_add_cancel]
  change L U = _
  rw [eq, map_add, hp, ← L.integral_comp_comm
    (heated_forcing_integrable g hf (Ioc_subset_Icc_self hr)),
    intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change heatAverage g (t - r) (heatSlice g (r - s) (F s)) x = _
  rw [heat_slice_apply g (sub_pos.mpr hs.2), heat_average_add_time g (sub_pos.mpr ht)
    (sub_pos.mpr hs.2) (F s).continuous, show t - r + (r - s) = t - s by ring]

end RicciFlow.HarmonicMaps

end

/-! # Identifying a continuous source from a mild identity -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {F : ℝ → C(M, ℝ)} {b r t : ℝ}

open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature

/-- Advance to a fixed future time before differentiating in the join time.
The heat step still has positive length at the point of differentiation. -/
theorem restart_derivative (hf : ContinuousOn F (Icc 0 b))
    {f : M → ℝ} (h0 : Continuous f) {u : ℝ → M → ℝ}
    (hc : ∀ s ∈ Ioo 0 b, Continuous (u s))
    (he : ∀ s ∈ Ioo 0 b, ∀ x, u s x = heatAverage g s f x + heatResponse g F s x)
    (hr : r ∈ Ioo 0 b) (ht : r < t) (x : M) :
    HasDerivAt (fun s => heatAverage g (t - s) (u s) x)
      (heatAverage g (t - r) (F r) x) r := by
  let W := fun s => heatAverage g (t - s) (F s) x
  have hW : ContinuousOn W (Icc 0 b ∩ Iio t) :=
    heat_average_continuous g (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => sub_pos.mpr hs.2) (hf.mono inter_subset_left) continuousOn_const
  have hi : IntervalIntegrable W volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr.1.le]
    exact hW.mono fun _ hs => ⟨⟨hs.1, hs.2.trans hr.2.le⟩, hs.2.trans_lt ht⟩
  have hs : ContinuousOn W (Ioo 0 b ∩ Iio t) :=
    hW.mono fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩
  have ho : IsOpen (Ioo 0 b ∩ Iio t) := isOpen_Ioo.inter isOpen_Iio
  have hn := ho.mem_nhds (show r ∈ Ioo 0 b ∩ Iio t from ⟨hr, ht⟩)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter ho hs r ⟨hr, ht⟩) (hs.continuousAt hn)
  apply (hd.const_add (heatAverage g t f x)).congr_of_eventuallyEq
  filter_upwards [hn] with s h
  exact heat_restart g hf (Ioo_subset_Ioc_self h.1) h.2 h0 (hc s h.1) (he s h.1) x

/-- Identify the forcing for a smooth solution by comparing the two
derivatives, then letting the remaining heat time decrease to zero. -/
theorem identify_forcing {D : RealTimeInterval} {H u : ℝ → M → ℝ}
    (hu : IsHeatForcedOnStationary D g H u) (hs : r ∈ D.regular)
    (hc : Continuous (H r)) (k : C(M, ℝ)) (x : M)
    (hd : ∀ t > r, HasDerivAt (fun s => heatAverage g (t - s) (u s) x)
      (heatAverage g (t - r) k x) r) : H r x = k x := by
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), heatAverage g s (H r) x = heatAverage g s k x := by
    filter_upwards [self_mem_nhdsWithin] with s hs'
    have hp : r < s + r := lt_add_of_pos_left _ hs'
    have hj : heatAverage g (s + r - r) (H r) x = heatAverage g (s + r - r) k x :=
      (hasDerivAt_integral_heatKernel_mul_forced g hu hs hp x).unique (hd _ hp)
    rwa [add_sub_cancel_right] at hj
  exact tendsto_nhds_unique
    ((tendsto_integral_heatKernel_mul_of_continuous g hc x).congr' h)
    (tendsto_integral_heatKernel_mul_of_continuous g k.continuous x)

end RicciFlow.HarmonicMaps

end

/-! # Recovering the differential equation from the integral identity -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {F : ℝ → C(M, ℝ)} {b r t : ℝ}

open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature

/-- On the smooth open slab there is no additional equation to assume.
The residual of u is itself a continuous spatial function at every time. -/
theorem smooth_mild_equation (hf : ContinuousOn F (Icc 0 b))
    {f : M → ℝ} (h0 : Continuous f) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry u) (Ioo 0 b ×ˢ univ))
    (he : ∀ s ∈ Ioo 0 b, ∀ x, u s x = heatAverage g s f x + heatResponse g F s x)
    (hr : r ∈ Ioo 0 b) (x : M) :
    HasDerivAt (fun t => u t x) (laplacianAt (stationaryMetricFamily g) r (u r) x + F r x) r := by
  let D : RealTimeInterval :=
    ⟨Ioo 0 b, Ioo 0 b, r, hr, Subset.rfl, isOpen_Ioo, fun h => isOpen_Ioo.mem_nhds h⟩
  let H := fun (s : ℝ) (y : M) =>
    deriv (fun t => u t y) s - laplacianAt (stationaryMetricFamily g) s (u s) y
  have hs (s) (h : s ∈ Ioo 0 b) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u s) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun _ => ⟨h, mem_univ _⟩)
  have hat (s) (h : s ∈ Ioo 0 b) (y : M) :=
    hu.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (s, y) ∈ Ioo 0 b ×ˢ univ from ⟨h, mem_univ _⟩))
  have hw : IsHeatForcedOnStationary D g H u := by
    refine ⟨hu, hu.continuousOn, hs, ?_⟩
    intro s h y
    have hc : ContDiffAt ℝ ∞ (fun t => u t y) s :=
      contMDiffAt_iff_contDiffAt.mp ((hat s h y).comp s
        (contMDiffAt_id.prodMk contMDiffAt_const))
    unfold H
    rw [add_sub_cancel]
    exact (hc.differentiableAt (by simp)).hasDerivAt
  have hd : Continuous (fun y => deriv (fun t => u t y) r) := by
    have hj := fun y => (timeDeriv_smoothAt (hat r hr y)
      (by simp : ∞ + 1 ≤ ∞)).continuousAt
    exact continuous_iff_continuousAt.mpr fun y =>
      (hj y).comp (continuous_const.prodMk continuous_id).continuousAt
  have hl : Continuous (laplacianAt (stationaryMetricFamily g) r (u r)) := by
    have eq : laplacianAt (stationaryMetricFamily g) r (u r) = ΔG g ⟨_, hs r hr⟩ :=
      funext (laplacianAt_eq_delta (stationaryMetricFamily g) r (hs r hr) rfl)
    rw [eq]
    exact (Δ_g_contMDiff g _).continuous
  have h := identify_forcing g hw (show r ∈ D.regular from hr) (hd.sub hl) (F r) x
    (fun _ ht => restart_derivative g hf h0 (fun s h => (hs s h).continuous) he hr ht x)
  rw [← h]
  exact hw.equation r hr x

end RicciFlow.HarmonicMaps

end

/-! # The coordinate equations on an open slab -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

/-- The extra smoothness required only at strictly interior times. -/
def MildArc.SmoothInterior : Prop :=
  ∀ p : ℝ × M, p.1 ∈ Ioo 0 b → ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E))
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Function.uncurry Y.u) p

theorem MildArc.smooth_slice (hs : Y.SmoothInterior) {t : ℝ} (ht : t ∈ Ioo 0 b) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u t) :=
  fun x => (hs (t, x) ht).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

theorem MildArc.coordinate_equation (hs : Y.SmoothInterior) {t : ℝ} (ht : t ∈ Ioo 0 b)
    (x : M) (i : Fin n) :
    HasDerivAt (fun s => Y.u s x i)
      (laplacianAt (stationaryMetricFamily g) t (fun y => Y.u t y i) x + Y.force t x i) t := by
  have hF : ContinuousOn (forceComponent Y.force i) (Icc 0 b) := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    exact (EuclideanSpace.proj i).continuous.comp_continuousOn
      ((Y.continuous.comp continuous_fst.continuousOn (fun _ h => h.1)).eval
        continuous_snd.continuousOn)
  refine smooth_mild_equation g hF (f := fun y => f y i)
    ((EuclideanSpace.proj i).continuous.comp f.continuous)
    (u := fun s y => Y.u s y i) ?_ (fun s h y => Y.integral s (Ioo_subset_Ioc_self h) y i) ht x
  intro p hp
  exact ((EuclideanSpace.proj i).contMDiff.contMDiffAt.comp p (hs p hp.1)).contMDiffWithinAt

end RicciFlow.HarmonicMaps

end

/-! # Putting the coordinates back together -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

/-- The second derivatives are taken along unit-speed source geodesics.
No derivative of the moving choice of orthonormal basis is involved. -/
theorem MildArc.classical (hs : Y.SmoothInterior) {t : ℝ} (ht : t ∈ Ioo 0 b) (x : M) :
    deriv (fun s => Y.u s x) t =
      ∑ i, let c := Y.u t ∘ maximalGeodesic g x (smoothOrthoFrame g x i x)
           deriv (deriv c) 0 + Q (c 0) (deriv c 0) := by
  have hu := Y.smooth_slice hs ht
  have ht' : ContDiffAt ℝ ∞ (fun s => Y.u s x) t :=
    contMDiffAt_iff_contDiffAt.mp ((hs (t, x) ht).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const))
  ext i
  let l := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  change l (deriv (fun s => Y.u s x) t) = l (∑ j, _)
  have hD := l.hasFDerivAt.comp_hasDerivAt t (ht'.differentiableAt (by simp)).hasDerivAt
  refine hD.deriv.symm.trans ((Y.coordinate_equation hs ht x i).deriv.trans ?_)
  change laplacianAt (stationaryMetricFamily g) 0 (l ∘ Y.u t) x + l (Y.force t x) = _
  rw [laplacian_rays g (l.contMDiff.comp hu), Y.trace t (Ioo_subset_Icc_self ht), forceTrace,
    map_sum, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let v := smoothOrthoFrame g x j x
  let c := maximalGeodesic g x v
  have h0 : c 0 = x := maximalGeodesic_zero g x v
  obtain ⟨hc, _, hv⟩ := launch_data g x v
  have he : deriv (Y.u t ∘ c) 0 = pushVector (F := E) (Y.u t) x v := by
    rw [← model_speed, image_velocity hu hc]
    exact congrArg₂ (fun (q : M) (w : E) => pushVector (F := E) (Y.u t) q w) h0 hv
  change deriv (deriv (l ∘ (Y.u t ∘ c))) 0 + l (Q (Y.u t x)
    (pushVector (F := E) (Y.u t) x v)) = l (deriv (deriv (Y.u t ∘ c)) 0 +
      Q (Y.u t (c 0)) (deriv (Y.u t ∘ c) 0))
  rw [linear_acceleration (contMDiff_iff_contDiff.mp (hu.comp hc)), he, h0, map_add]

end RicciFlow.HarmonicMaps

end

/-! # Keeping the new endpoint strictly inside the original interval -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

/-- Stop at half time. The new closed endpoint is a smooth time, and
no right derivative at the old endpoint has been used. -/
theorem MildArc.toAmbient (hb : 0 < b)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f)
    (hs : Y.SmoothInterior) :
    ∃ Z : AmbientArc g univ Q f (b / 2), ∀ t ∈ Icc 0 (b / 2), ⇑(Z.u t) = Y.u t := by
  let u : ℝ → C(M, EuclideanSpace ℝ (Fin n)) := fun t =>
    if ht : t ∈ Ioo 0 b then ⟨Y.u t, (Y.smooth_slice hs ht).continuous⟩ else f
  have h0 : u 0 = f := by simp [u]
  have hsub : Icc 0 (b / 2) ⊆ Icc 0 b := Icc_subset_Icc_right (by linarith)
  have eq (t) (ht : t ∈ Icc 0 (b / 2)) : ⇑(u t) = Y.u t := by
    rcases ht.1.eq_or_lt with h | h
    · subst t
      rw [h0, Y.initial]
    · have hh : t ∈ Ioo 0 b := ⟨h, by linarith [ht.2]⟩
      dsimp only [u]
      rw [dite_eq_left hh]
      rfl
  refine ⟨⟨u, h0, fun _ _ => mem_univ _, ?_, ?_, ?_, ?_, ?_⟩, eq⟩
  · intro t
    dsimp [u]
    split
    · exact Y.smooth_slice hs ‹_›
    · exact hf
  · apply (Y.spatial.joint.mono (Set.prod_mono hsub Subset.rfl)).congr
    exact fun z hz => congrFun (eq z.1 hz.1) z.2
  · apply (Y.spatial.spatial.mono (Set.prod_mono hsub Subset.rfl)).congr
    intro z hz
    dsimp only
    rw [eq z.1 hz.1]
  · intro p hp
    apply (hs p ⟨hp.1, by linarith [hp.2]⟩).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (isOpen_Ioo.mem_nhds hp)] with z hz
    exact congrFun (eq z.1 (Ioo_subset_Icc_self hz)) z.2
  · intro t ht x
    have he : (fun s => u s x) =ᶠ[𝓝 t] (fun s => Y.u s x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s h
      exact congrFun (eq s (Ioo_subset_Icc_self h)) x
    rw [he.deriv_eq, eq t (Ioo_subset_Icc_self ht)]
    exact Y.classical hs ⟨ht.1, by linarith [ht.2]⟩ x

end RicciFlow.HarmonicMaps

end

/-! # First-derivative bounds in every smooth plot -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

/-- A jet bound controls arbitrary vectors, including the zero vector. -/
theorem JetBound.direction (hj : JetBound g b A Y.u) {t : ℝ} (ht : t ∈ Icc 0 b)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    ‖pushVector (F := E) (Y.u t) x v‖ ≤ Real.sqrt (g.inner x v v) * A := by
  by_cases hv : v = 0
  · simp [hv]
  have hp := g.pos x v hv
  let s := Real.sqrt (g.inner x v v)
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hss : s ^ 2 = g.inner x v v := Real.sq_sqrt hp.le
  have hw : g.inner x (s⁻¹ • v) (s⁻¹ • v) = 1 := by
    rw [metric_smul2, ← hss]
    field_simp
  have h := hj t ht x _ hw
  rw [Prod.norm_def, max_le_iff] at h
  have hd : ‖pushVector (F := E) (Y.u t) x (s⁻¹ • v)‖ ≤ A := h.2
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs] at hd
  exact hd

/-- A single constant works for the first derivatives in a fixed plot
for all times on the slab and every solution with the given bound. -/
theorem MildArc.plot_first (hj : JetBound g b A Y.u) (ha : 0 ≤ A)
    {t : ℝ} (ht : t ∈ Icc 0 b)
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (ho : IsOpen U)
    {a : EuclideanSpace ℝ (Fin m) → M}
    (hc : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ a U)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ U) {L : ℝ} (hl : 0 ≤ L)
    (hL : ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 →
      let w := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) a x v
      Real.sqrt (g.inner (a x) w w) ≤ L) :
    ‖iteratedFDeriv ℝ 1 (Y.u t ∘ a) x‖ ≤ L * A := by
  rw [norm_iteratedFDeriv_one]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have e := mfderiv_comp x
    ((Y.spatial.slices t ht).mdifferentiable (by simp) (a x))
    ((hc.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at e
  let w : TangentSpace 𝓘(ℝ, E) (a x) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) a x v
  have he : fderiv ℝ (Y.u t ∘ a) x v = pushVector (F := E) (Y.u t) (a x) w :=
    congrArg (fun d : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) => d v) e
  rw [he]
  exact (JetBound.direction Y hj ht (a x) w).trans (mul_le_mul_of_nonneg_right (hL v hv) ha)

end RicciFlow.HarmonicMaps

end

/-! # The first two orders in the compactness argument -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack

/-- No interior regularity theorem is needed in orders zero and one.
In fact the same bounds hold up to both ends of the original slab. -/
theorem mild_low_orders {f : ℕ → C(M, EuclideanSpace ℝ (Fin n))}
    (Y : ∀ j, MildArc g Q (f j) b) (ha : 0 ≤ A) (hj : ∀ j, JetBound g b A (Y j).u)
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (ho : IsOpen U)
    {a : EuclideanSpace ℝ (Fin m) → M}
    (hc : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ a U)
    {k : ℕ} (hk : k ≤ 1) {K : Set (EuclideanSpace ℝ (Fin m))}
    (hp : IsCompact K) (hi : K ⊆ U) :
    ∃ D : ℝ, ∀ t ∈ Icc 0 b, ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ k ((Y j).u t ∘ a) x‖ ≤ D := by
  interval_cases k
  · refine ⟨A, fun t ht j x _ => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    let v := smoothOrthoFrame g (a x) 0 (a x)
    have hv : g.inner (a x) v v = 1 := by
      simpa [v] using smoothOrthoFrame_orthonormal_at_center g (a x) 0 0
    have h := hj j t ht (a x) v hv
    rw [Prod.norm_def, max_le_iff] at h
    exact h.1
  obtain ⟨L, hl, hL⟩ := plot_speed_bound g ho hc hp hi
  exact ⟨L * A, fun t ht j x hx =>
    (Y j).plot_first (hj j) ha ht ho hc (hi hx) hl (hL x hx)⟩

end RicciFlow.HarmonicMaps

end

/-! # The remaining interior regularity question -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- Regularity only. The value, first differential and continuous forcing
already have common bounds. The observation time is half of half time. -/
def InteriorSmoothing : Prop :=
  ∀ (n : ℕ) (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ ∞ (Function.uncurry Q) →
    (∀ z a, ∀ t : ℝ, Q z (t • a) = t ^ 2 • Q z a) →
    (∃ T : Set (EuclideanSpace ℝ (Fin n)), IsCompact T ∧ ∀ z ∉ T, ∀ a, Q z a = 0) →
    ∀ b ∈ Ioc (0 : ℝ) 1, ∀ A R : ℝ, 0 ≤ A → 0 ≤ R →
    ∀ f : ℕ → C(M, EuclideanSpace ℝ (Fin n)),
    (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (f j)) →
    ∀ Y : ∀ j, MildArc g Q (f j) b, (∀ j, JetBound g b A (Y j).u) →
    (∀ j t, t ∈ Icc 0 b → ‖(Y j).force t‖ ≤ R) →
    (∀ j, (Y j).SmoothInterior) ∧
      ∀ (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) (_ : IsOpen U)
        (a : EuclideanSpace ℝ (Fin m) → M),
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ a U →
        ∀ k : ℕ, 2 ≤ k → ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K → K ⊆ U →
          ∃ D : ℝ, ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ k ((Y j).u (b / 2 / 2) ∘ a) x‖ ≤ D

/-- Construction and recovery of the classical flow from interior regularity. -/
theorem euclidean_smoothing_of_interior (reg : InteriorSmoothing g) : EuclideanSmoothing g := by
  intro n K hk Q hq hd hs D hn
  cases isEmpty_or_nonempty M with
  | inl h =>
    refine ⟨1, one_pos, fun f hf _ _ => ?_⟩
    let Z (j : ℕ) : AmbientArc g univ Q (f j) 1 :=
      ⟨fun _ => f j, rfl, fun _ _ => mem_univ _, fun _ => hf j,
        fun z => isEmptyElim z.2, fun z => isEmptyElim z.2.1,
        fun z => isEmptyElim z.2, fun _ _ x => isEmptyElim x⟩
    exact ⟨Z, fun _ _ _ a => isEmptyElim (a 0)⟩
  | inr h =>
    obtain ⟨b, hb, A, R, ha, hr, sol⟩ := uniform_mild_existence g hq hd hk hn
    refine ⟨b / 2, half_pos hb.1, fun f hf hv hD => ?_⟩
    choose Y hj hR using fun j => sol (f j) (hf j) (hv j) (hD j)
    obtain ⟨hu, high⟩ := reg n Q hq hd hs b hb A R ha hr f hf Y hj hR
    choose Z hz using fun j => (Y j).toAmbient hb.1 (hf j) (hu j)
    refine ⟨Z, ?_⟩
    intro m U ho a hc k S hp hi
    have hm : b / 2 / 2 ∈ Icc 0 (b / 2) := ⟨by linarith [hb.1], by linarith [hb.1]⟩
    simp_rw [fun j => hz j _ hm]
    by_cases hl : k ≤ 1
    · obtain ⟨L, hL⟩ := mild_low_orders g Y ha hj ho hc hl hp hi
      exact ⟨L, hL _ ⟨hm.1, by linarith [hb.1]⟩⟩
    exact high m U ho a hc k (by omega) S hp hi

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N] [Nonempty N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

local instance interiorMeasurable : MeasurableSpace M := borel M
local instance interiorBorel : BorelSpace M := ⟨rfl⟩

/-- The conditional Eells–Sampson theorem with only interior regularity as analytic input. -/
theorem exists_minimizer_of_interior (f₀ : C(M, N)) (hk : NonpositiveSectional h)
    (reg : InteriorSmoothing g) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v :=
  exists_minimizer_of_euclidean g h f₀ hk (euclidean_smoothing_of_interior g reg)

end RicciFlow.HarmonicMaps

end

/-! # Pointwise heat continuity as both the input and elapsed time vary -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack

variable {r t b : ℝ}

/-- The heat operator has norm at most one also at elapsed time zero. -/
theorem heat_slice_distance (t : ℝ) (u v : C(M, ℝ)) (x : M) :
    ‖heatSlice g t u x - heatSlice g t v x‖ ≤ ‖u - v‖ := by
  by_cases h : 0 < t
  · rw [heat_slice_apply g h, heat_slice_apply g h, Real.norm_eq_abs]
    have he := heat_average_sub g h u.continuous v.continuous
    rw [← Pi.sub_apply, ← he]
    exact heat_average_bound g h (fun y => (u - v).norm_coe_le_norm y) x
  · simp only [heatSlice, h, ↓reduceDIte]
    exact (u - v).norm_coe_le_norm x

/-- At a fixed observation point the input can vary continuously in sup norm,
even as elapsed time tends to zero. -/
theorem heat_slice_continuous {X : Type*} [TopologicalSpace X] {S : Set X}
    {τ : X → ℝ} (ht : ContinuousOn τ S) (hp : ∀ z ∈ S, 0 ≤ τ z)
    {F : X → C(M, ℝ)} (hf : ContinuousOn F S) (x : M) :
    ContinuousOn (fun z => heatSlice g (τ z) (F z) x) S := by
  intro z hz
  let v := F z
  have hc : ContinuousOn (fun s => heatSlice g s v x) (Ici 0) := by
    intro s hs
    rcases (show 0 ≤ s from hs).eq_or_lt with h | h
    · subst s
      apply continuousWithinAt_Ioi_iff_Ici.mp
      change Tendsto _ _ (𝓝 (heatSlice g 0 v x))
      rw [show heatSlice g 0 v = v by simp [heatSlice]]
      apply (tendsto_integral_heatKernel_mul_of_continuous g v.continuous x).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs'
      rw [heat_slice_apply g hs']
      rfl
    · have hA := heat_average_continuous g
        (S := Ioi (0 : ℝ)) continuousOn_id (fun _ h => h)
        (continuousOn_const (c := v)) (continuousOn_const (c := x))
      have hB : ContinuousOn (fun s => heatSlice g s v x) (Ioi 0) := by
        apply hA.congr
        intro s h
        exact congrFun (heat_slice_apply g h v) x
      exact (hB.continuousAt (isOpen_Ioi.mem_nhds h)).continuousWithinAt
  have he := (hc.comp ht hp) z hz
  have hl : Tendsto (fun y => heatSlice g (τ y) (F y) x - heatSlice g (τ y) v x)
      (𝓝[S] z) (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun y => heat_slice_distance g (τ y) (F y) v x)
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hf z hz)
  simpa only [ContinuousWithinAt, sub_add_cancel, zero_add, Function.comp_apply, v] using
    hl.add he.tendsto

end RicciFlow.HarmonicMaps

end

/-! # A derivative from observations on a shrinking triangle -/

noncomputable section

open Set Filter
open scoped Topology

namespace RicciFlow.HarmonicMaps

/-- Only differentiate the first argument with the second held fixed.
At the diagonal we need continuity of the proposed derivative. -/
theorem right_derivative_of_triangle {r b : ℝ} (hr : r < b) (v : ℝ → ℝ)
    (W D : ℝ → ℝ → ℝ) (hc : ∀ t ∈ Ioo r b, ContinuousOn (fun s => W s t) (Icc r t))
    (he : ∀ t ∈ Ioo r b, W t t - W r t = v t - v r)
    (hd : ∀ t ∈ Ioo r b, ∀ s ∈ Ioo r t, HasDerivAt (fun z => W z t) (D s t) s)
    (hl : ContinuousWithinAt (Function.uncurry D)
      {p : ℝ × ℝ | r ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b} (r, r)) :
    HasDerivWithinAt v (D r r) (Ioi r) r := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Tendsto.mono_left _ (nhdsWithin_mono r (sdiff_subset (s := Ioi r) (t := {r})))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hp, hδ⟩ := Metric.continuousWithinAt_iff.mp hl ε hε
  filter_upwards [Ioo_mem_nhdsGT hr, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r hp)]
    with t ht htr
  obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope _ _ ht.1 (hc t ht) (hd t ht)
  rw [he t ht] at h
  rw [slope_def_field, ← h]
  apply hδ (x := (s, t)) ⟨hs.1.le, hs.2.le, ht.2.le⟩
  rw [Prod.dist_eq, max_lt_iff]
  have ht' : dist t r < δ := htr
  exact ⟨lt_of_le_of_lt (by
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1),
      abs_of_pos (sub_pos.mpr ht.1)]
    exact sub_le_sub_right hs.2.le r) ht', ht'⟩

end RicciFlow.HarmonicMaps

end

/-! # A positive heat step acting on a frozen spatial slice -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack

variable {r t b : ℝ}

/-- Hold the spatial slice fixed and differentiate the starting time.
The minus sign is due to the decreasing duration of the heat step. -/
theorem heat_frozen_derivative {v : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v)
    (ht : r < t) (x : M) :
    HasDerivAt (fun s => heatAverage g (t - s) v x)
      (heatAverage g (t - r) (fun y => -laplacianAt (stationaryMetricFamily g) 0 v y) x) r := by
  let D : RealTimeInterval :=
    ⟨univ, univ, r, mem_univ _, Subset.rfl, isOpen_univ, fun _ => univ_mem⟩
  let H := fun (_ : ℝ) (y : M) => -laplacianAt (stationaryMetricFamily g) 0 v y
  have h : IsHeatForcedOnStationary D g H (fun _ => v) := by
    have hj : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun z : ℝ × M => v z.2) :=
      hv.comp contMDiff_snd
    refine ⟨hj.contMDiffOn, hj.continuous.continuousOn, fun _ _ => hv, ?_⟩
    intro s _ y
    change HasDerivAt (fun _ => v y) (laplacianAt (stationaryMetricFamily g) 0 v y +
      -laplacianAt (stationaryMetricFamily g) 0 v y) s
    rw [add_neg_cancel]
    exact hasDerivAt_const _ _
  exact hasDerivAt_integral_heatKernel_mul_forced g h (show r ∈ D.regular from mem_univ _) ht x

/-- The observation and its proposed derivative extend to the diagonal. -/
theorem heat_triangle_continuous {u : ℝ → C(M, ℝ)} (hu : ContinuousOn u (Icc r b))
    (x : M) :
    ContinuousOn (fun p : ℝ × ℝ => heatSlice g (p.2 - p.1) (u p.1) x)
      {p : ℝ × ℝ | r ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b} :=
  heat_slice_continuous g (continuous_snd.sub continuous_fst).continuousOn
    (fun _ h => sub_nonneg.mpr h.2.1)
    (hu.comp continuous_fst.continuousOn (fun _ h => ⟨h.1, h.2.1.trans h.2.2⟩)) x

end RicciFlow.HarmonicMaps

end

/-! # Forward differentiation of a mild solution at a single smooth slice -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack

variable {r t b : ℝ}

/-- No space-time regularity is assumed. Only the slice at r has to be smooth. -/
theorem mild_right_derivative {F u : ℝ → C(M, ℝ)} (hf : ContinuousOn F (Icc 0 b))
    {f : M → ℝ} (h0 : Continuous f) (hu : ContinuousOn u (Icc 0 b))
    (he : ∀ s ∈ Ioo 0 b, ∀ x, u s x = heatAverage g s f x + heatResponse g F s x)
    (hr : r ∈ Ioo 0 b) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u r)) (x : M) :
    HasDerivWithinAt (fun t => u t x)
      (laplacianAt (stationaryMetricFamily g) 0 (u r) x + F r x) (Ioi r) r := by
  have hl : Continuous (laplacianAt (stationaryMetricFamily g) 0 (u r)) := by
    have eq : laplacianAt (stationaryMetricFamily g) 0 (u r) = ΔG g ⟨_, hv⟩ :=
      funext (laplacianAt_eq_delta (stationaryMetricFamily g) 0 hv rfl)
    rw [eq]
    exact (Δ_g_contMDiff g _).continuous
  let H : C(M, ℝ) := ⟨_, hl.neg⟩
  let W := fun s t => heatSlice g (t - s) (u s) x - heatSlice g (t - s) (u r) x
  let D := fun s t => heatSlice g (t - s) (F s) x - heatSlice g (t - s) H x
  have hi : Icc r b ⊆ Icc 0 b := Icc_subset_Icc_left hr.1.le
  have hv' : D r r = laplacianAt (stationaryMetricFamily g) 0 (u r) x + F r x := by
    simp [D, H, heatSlice, add_comm]
  rw [← hv']
  apply right_derivative_of_triangle hr.2 _ W D
  · intro t ht
    have c := (heat_triangle_continuous g (hu.mono hi) x).sub
      (heat_triangle_continuous g (r := r) (b := b) (continuousOn_const (c := u r)) x)
    exact c.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨h.1, h.2, ht.2.le⟩)
  · intro t _
    simp [W, heatSlice]
  · intro t ht s hs
    have hs' : s ∈ Ioo 0 b := ⟨hr.1.trans hs.1, hs.2.trans ht.2⟩
    have h := (restart_derivative g hf h0 (u := fun z => u z)
      (fun z _ => (u z).continuous) he hs' hs.2 x).sub (heat_frozen_derivative g hv hs.2 x)
    dsimp only [D]
    rw [heat_slice_apply g (sub_pos.mpr hs.2), heat_slice_apply g (sub_pos.mpr hs.2)]
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hs.2] with z hz
    simp only [W, heat_slice_apply g (sub_pos.mpr hz), Pi.sub_apply]
  · exact ((heat_triangle_continuous g (hf.mono hi) x).sub
      (heat_triangle_continuous g (r := r) (b := b) (continuousOn_const (c := H)) x))
      _ ⟨le_rfl, le_rfl, hr.2.le⟩

end RicciFlow.HarmonicMaps

end

/-! # Counting spatial differentiations separately from joint regularity -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

/-- Through spatial order n, every spatial derivative is jointly C^k.
At successor steps differentiability is part of the assertion. -/
def SpatialJet (b : ℝ) (U : Set A) (k : ℕ) {B : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B] (u : ℝ → A → B) : ℕ → Prop
  | 0 => ContDiffOn ℝ k (Function.uncurry u) (Ioo 0 b ×ˢ U)
  | n + 1 => ContDiffOn ℝ k (Function.uncurry u) (Ioo 0 b ×ˢ U) ∧
      (∀ t ∈ Ioo 0 b, ∀ x ∈ U, DifferentiableAt ℝ (u t) x) ∧
      SpatialJet b U k (B := A →L[ℝ] B) (fun t => fderiv ℝ (u t)) n

theorem SpatialJet.field (h : SpatialJet b U k u n) :
    ContDiffOn ℝ k (Function.uncurry u) (Ioo 0 b ×ˢ U) := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem SpatialJet.trim (h : SpatialJet b U k u (n + 1)) : SpatialJet b U k u n := by
  induction n generalizing B with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem SpatialJet.congr (h : SpatialJet b U k u n) (ho : IsOpen U)
    (he : ∀ t ∈ Ioo 0 b, ∀ x ∈ U, v t x = u t x) : SpatialJet b U k v n := by
  induction n generalizing B with
  | zero => exact h.field.congr fun p hp => he _ hp.1 _ hp.2
  | succ n ih =>
    have eq (s) (hs : s ∈ Ioo 0 b) (x) (hx : x ∈ U) : v s =ᶠ[𝓝 x] u s :=
      Filter.mem_of_superset (ho.mem_nhds hx) (fun y hy => he s hs y hy)
    refine ⟨h.field.congr (fun p hp => he _ hp.1 _ hp.2),
      fun s hs x hx => (h.2.1 s hs x hx).congr_of_eventuallyEq (eq s hs x hx), ?_⟩
    apply ih h.2.2
    · exact fun s hs x hx => (eq s hs x hx).fderiv_eq

end RicciFlow.HarmonicMaps

end

/-! # Linear operations on all spatial derivatives -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

theorem SpatialJet.plus (hu : SpatialJet b U k u n) (hv : SpatialJet b U k v n)
    (ho : IsOpen U) : SpatialJet b U k (u + v) n := by
  induction n generalizing B with
  | zero => exact hu.field.add hv.field
  | succ n ih =>
    refine ⟨hu.field.add hv.field, fun t ht x hx =>
      (hu.2.1 t ht x hx).add (hv.2.1 t ht x hx), ?_⟩
    apply (ih hu.2.2 hv.2.2).congr ho
    intro t ht x hx
    exact ((hu.2.1 t ht x hx).hasFDerivAt.add (hv.2.1 t ht x hx).hasFDerivAt).fderiv

theorem SpatialJet.linear (hu : SpatialJet b U k u n) (ho : IsOpen U) (l : B →L[ℝ] C) :
    SpatialJet b U k (fun t x => l (u t x)) n := by
  induction n generalizing B C with
  | zero => exact l.contDiff.comp_contDiffOn hu.field
  | succ n ih =>
    refine ⟨l.contDiff.comp_contDiffOn hu.field, fun t ht x hx =>
      l.differentiableAt.comp x (hu.2.1 t ht x hx), ?_⟩
    apply (ih hu.2.2 (ContinuousLinearMap.compL ℝ A B C l)).congr ho
    intro t ht x hx
    exact (l.hasFDerivAt.comp x (hu.2.1 t ht x hx).hasFDerivAt).fderiv

theorem SpatialJet.pair {w : ℝ → A → C} (hu : SpatialJet b U k u n)
    (hw : SpatialJet b U k w n) (ho : IsOpen U) :
    SpatialJet b U k (fun t x => (u t x, w t x)) n := by
  apply ((hu.linear ho (ContinuousLinearMap.inl ℝ B C)).plus
    (hw.linear ho (ContinuousLinearMap.inr ℝ B C)) ho).congr ho
  intro t _ x _
  simp

end RicciFlow.HarmonicMaps

end

/-! # Postcomposition and restriction of spatial derivatives -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

/-- Smooth nonlinear observations preserve the two orders simultaneously. -/
theorem SpatialJet.observe (hu : SpatialJet b U k u n) (ho : IsOpen U)
    {P : B → C} (hp : ContDiff ℝ ∞ P) :
    SpatialJet b U k (fun t x => P (u t x)) n := by
  induction n generalizing B C with
  | zero => exact (hp.of_le (by simp)).comp_contDiffOn hu.field
  | succ n ih =>
    refine ⟨(hp.of_le (by simp)).comp_contDiffOn hu.field, fun t ht x hx =>
      (hp.differentiable (by simp) _).comp x (hu.2.1 t ht x hx), ?_⟩
    let G : B × (A →L[ℝ] B) → (A →L[ℝ] C) :=
      fun z => (fderiv ℝ P z.1).comp z.2
    have hg : ContDiff ℝ ∞ G :=
      ((hp.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp contDiff_fst).clm_comp contDiff_snd
    apply (ih (hu.trim.pair hu.2.2 ho) hg).congr ho
    intro t ht x hx
    exact ((hp.differentiable (by simp) _).hasFDerivAt.comp x
      (hu.2.1 t ht x hx).hasFDerivAt).fderiv

/-- In particular, the parameter of a family of geodesics can be set to zero
after spatial differentiation. -/
theorem SpatialJet.pull (hu : SpatialJet b U k u n) {S : Set V} (hs : IsOpen S)
    (l : V →L[ℝ] A) (hl : MapsTo l S U) :
    SpatialJet b S k (fun t x => u t (l x)) n := by
  induction n generalizing B with
  | zero =>
    exact hu.field.comp (contDiffOn_fst.prodMk (l.contDiff.comp_contDiffOn contDiffOn_snd))
      (fun _ h => ⟨h.1, hl h.2⟩)
  | succ n ih =>
    refine ⟨hu.field.comp (contDiffOn_fst.prodMk (l.contDiff.comp_contDiffOn contDiffOn_snd))
      (fun _ h => ⟨h.1, hl h.2⟩),
      fun t ht x hx => (hu.2.1 t ht _ (hl hx)).comp x l.differentiableAt, ?_⟩
    let G := (ContinuousLinearMap.compL ℝ V A B).flip l
    apply ((ih hu.2.2).linear hs G).congr hs
    intro t ht x hx
    exact ((hu.2.1 t ht _ (hl hx)).hasFDerivAt.comp x l.hasFDerivAt).fderiv

end RicciFlow.HarmonicMaps

end

/-! # Integrating a right derivative and recovering the full derivative -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

variable [CompleteSpace B] {f h : ℝ → B}

/-- Integrating a continuous right derivative gives an identity in either
direction. All times involved lie in the open slab. -/
theorem right_derivative_integral (hf : ContinuousOn f (Ioo 0 b))
    (hh : ContinuousOn h (Ioo 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivWithinAt f (h t) (Ioi t) t)
    (hr : r ∈ Ioo 0 b) (ht : t ∈ Ioo 0 b) :
    ∫ s in r..t, h s = f t - f r := by
  have hi := ordConnected_Ioo.uIcc_subset hr ht
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hf.mono hi) ?_
    ((hh.mono hi).intervalIntegrable)
  exact fun t h => hd t (hi (Ioo_subset_Icc_self h))

/-- Continuity of the proposed derivative upgrades the integral formula
to two-sided differentiability at every interior point. -/
theorem derivative_of_time_integral (hh : ContinuousOn h (Ioo 0 b))
    (hr : r ∈ Ioo 0 b) (he : ∀ t ∈ Ioo 0 b, ∫ s in r..t, h s = f t - f r) :
    HasDerivAt f (h r) r := by
  have hi : IntervalIntegrable h volume r r := by simp
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hh r hr)
    (hh.continuousAt (isOpen_Ioo.mem_nhds hr))
  apply (hd.add_const (f r)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
  rw [he s hs, sub_add_cancel]

end RicciFlow.HarmonicMaps

end

/-! # Moving the spatial derivative through the time integral -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

/-- A compact neighborhood gives a single dominating constant for the whole
time segment. The hypotheses are local in space and interior in time. -/
theorem space_time_integral [FiniteDimensional ℝ A]
    (ho : IsOpen U) (hv : SpatialJet b U 0 v 1)
    (hr : r ∈ Ioo 0 b) (ht : t ∈ Ioo 0 b) {x : A} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ s in r..t, v s y)
      (∫ s in r..t, fderiv ℝ (v s) x) x := by
  obtain ⟨K, hk, hK, hi⟩ := exists_compact_subset ho hx
  have hn := mem_interior_iff_mem_nhds.mp hK
  have ha := ordConnected_Ioo.uIcc_subset hr ht
  have hc (y) (hy : y ∈ U) : IntervalIntegrable (fun s => v s y) volume r t :=
    (hv.field.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨ha h, hy⟩)).intervalIntegrable
  have hd := hv.2.2.field.continuousOn
  have hdx : IntervalIntegrable (fun s => fderiv ℝ (v s) x) volume r t :=
    (hd.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨ha h, hx⟩)).intervalIntegrable
  obtain ⟨D, hD⟩ := (isCompact_uIcc.prod hk).exists_bound_of_continuousOn
    (hd.mono (Set.prod_mono ha hi))
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => v s y) (F' := fun y s => fderiv ℝ (v s) y)
    (bound := fun _ => D) hn ?_ (hc x hx) hdx.def'.aestronglyMeasurable ?_
    intervalIntegrable_const ?_
  · filter_upwards [hn] with y hy
    exact (hc y (hi hy)).def'.aestronglyMeasurable
  · exact ae_of_all _ fun s hs y hy => hD (s, y) ⟨uIoc_subset_uIcc hs, hy⟩
  · exact ae_of_all _ fun s hs y hy =>
      (hv.2.1 s (ha (uIoc_subset_uIcc hs)) y (hi hy)).hasFDerivAt

end RicciFlow.HarmonicMaps

end

/-! # Deriving the mixed partial rather than postulating it -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

/-- Differentiate an equality of increments to commute space and time.
The field on the right only needs one continuous spatial derivative. -/
theorem time_derivative_of_spatial [FiniteDimensional ℝ A] [CompleteSpace B]
    (ho : IsOpen U) (hu : SpatialJet b U 0 u 1) (hv : SpatialJet b U 0 v 1)
    (hd : ∀ t ∈ Ioo 0 b, ∀ y ∈ U, HasDerivAt (fun s => u s y) (v t y) t)
    (hr : r ∈ Ioo 0 b) {x : A} (hx : x ∈ U) :
    HasDerivAt (fun s => fderiv ℝ (u s) x) (fderiv ℝ (v r) x) r := by
  have hc : ContinuousOn (fun s => fderiv ℝ (v s) x) (Ioo 0 b) :=
    hv.2.2.field.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨h, hx⟩)
  apply derivative_of_time_integral hc hr
  intro t ht
  have hdiff := space_time_integral ho hv hr ht hx
  have he : (fun y => u t y - u r y) =ᶠ[𝓝 x] (fun y => ∫ s in r..t, v s y) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hd s (ordConnected_Ioo.uIcc_subset hr ht hs) y hy)
      ((hv.field.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => ⟨ordConnected_Ioo.uIcc_subset hr ht h, hy⟩)).intervalIntegrable)).symm
  exact (hdiff.congr_of_eventuallyEq he).unique
    ((hu.2.1 t ht x hx).hasFDerivAt.sub (hu.2.1 r hr x hx).hasFDerivAt)

end RicciFlow.HarmonicMaps

end

/-! # The joint differentiability step -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

/-- The two partial derivatives are jointly C^k. Assemble the full derivative
by applying it to an independent time increment and space increment. -/
theorem joint_step (ho : IsOpen U) (hu : SpatialJet b U k u 1)
    (hv : ContDiffOn ℝ k (Function.uncurry v) (Ioo 0 b ×ˢ U))
    (hd : ∀ t ∈ Ioo 0 b, ∀ y ∈ U, HasDerivAt (fun s => u s y) (v t y) t) :
    ContDiffOn ℝ (↑k + 1) (Function.uncurry u) (Ioo 0 b ×ˢ U) := by
  let P := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (v t x)
  let R := fun t => fderiv ℝ (u t)
  let d := fun p : ℝ × A => (P p.1 p.2).coprod (R p.1 p.2)
  have op : IsOpen (Ioo 0 b ×ˢ U) := isOpen_Ioo.prod ho
  have hP : ContDiffOn ℝ k (Function.uncurry P) (Ioo 0 b ×ˢ U) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ B
      (ContinuousLinearMap.id ℝ ℝ)).contDiff.comp_contDiffOn hv
  have hR : ContDiffOn ℝ k (Function.uncurry R) (Ioo 0 b ×ˢ U) := hu.2.2.field
  have hj (p) (hp : p ∈ Ioo 0 b ×ˢ U) :
      HasFDerivAt (Function.uncurry u) (d p) p := by
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (f := u) (f₁ := P) (f₂ := R)
    · filter_upwards [op.mem_nhds hp] with z hz
      exact (hd _ hz.1 _ hz.2).hasFDerivAt
    · filter_upwards [op.mem_nhds hp] with z hz
      exact (hu.2.1 _ hz.1 _ hz.2).hasFDerivAt
    · exact hP.continuousOn.continuousAt (op.mem_nhds hp)
    · exact hR.continuousOn.continuousAt (op.mem_nhds hp)
  rw [contDiffOn_succ_iff_fderiv_of_isOpen op]
  refine ⟨fun p hp => (hj p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have hD := (hP.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ A))).add
    (hR.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ A)))
  apply hD.congr
  intro p hp
  rw [(hj p hp).fderiv]
  rfl

end RicciFlow.HarmonicMaps

end

/-! # Trading one spatial differentiation for a joint differentiation -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

theorem SpatialJet.lower (hu : SpatialJet b U k u n) {m : ℕ} (h : m ≤ k) :
    SpatialJet b U m u n := by
  induction n generalizing B with
  | zero => exact hu.field.of_le (by exact_mod_cast h)
  | succ n ih => exact ⟨hu.field.of_le (by exact_mod_cast h), hu.2.1, ih hu.2.2⟩

/-- At spatial level n the partial-time equation supplies the time part.
The spatial part is supplied by the next level of the original field. -/
theorem spatial_jet_upgrade [FiniteDimensional ℝ A] [CompleteSpace B]
    (ho : IsOpen U) (hu : ∀ m, SpatialJet b U k u m) (hv : ∀ m, SpatialJet b U k v m)
    (hd : ∀ t ∈ Ioo 0 b, ∀ y ∈ U, HasDerivAt (fun s => u s y) (v t y) t)
    (n : ℕ) : SpatialJet b U (k + 1) u n := by
  have ht : ContDiffOn ℝ (↑(k + 1 : ℕ)) (Function.uncurry u) (Ioo 0 b ×ˢ U) := by
    simpa only [Nat.cast_add, Nat.cast_one] using joint_step ho (hu 1) (hv 0).field hd
  induction n generalizing B with
  | zero => exact ht
  | succ n ih =>
    have hd' := fun t (ht : t ∈ Ioo 0 b) y (hy : y ∈ U) =>
      time_derivative_of_spatial ho ((hu 1).lower (Nat.zero_le k))
        ((hv 1).lower (Nat.zero_le k)) hd ht hy
    refine ⟨ht, (hu 1).2.1, ?_⟩
    apply ih (u := fun t => fderiv ℝ (u t)) (v := fun t => fderiv ℝ (v t))
      (fun m => (hu (m+1)).2.2) (fun m => (hv (m+1)).2.2) hd'
    simpa only [Nat.cast_add, Nat.cast_one] using
      joint_step ho (hu 2).2.2 (hv 1).2.2.field hd'

end RicciFlow.HarmonicMaps

end

/-! # Spatial bounds imply continuity of the derivatives in time -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

open DifferentialGeometry.CheegerGromovCompactness

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]

/-- Bounds on spatial derivatives alone, on compact sets of the plot
and over a neighborhood of each interior time. -/
def LocalSpatialBounds (b : ℝ) (U : Set A) (u : ℝ → A → B) : Prop :=
  ∀ t ∈ Ioo 0 b, ∃ S ∈ 𝓝 t, S ⊆ Ioo 0 b ∧
    ∀ k : ℕ, ∀ K : Set A, IsCompact K → K ⊆ U →
      ∃ D : ℝ, ∀ s ∈ S, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (u s) x‖ ≤ D

/-- Qin's compactness theorem identifies every subsequential spatial limit
by the pointwise values. Thus a change of time also moves the differential
continuously, although no time derivative was assumed. -/
theorem spatial_derivative_continuous (ho : IsOpen U)
    (hs : ∀ t ∈ Ioo 0 b, ContDiffOn ℝ ∞ (u t) U)
    (hc : ContinuousOn (Function.uncurry u) (Ioo 0 b ×ˢ U)) (hb : LocalSpatialBounds b U u) :
    ContinuousOn (fun z : ℝ × A => fderiv ℝ (u z.1) z.2) (Ioo 0 b ×ˢ U) := by
  intro p hp
  obtain ⟨S, hS, hi, h⟩ := hb p.1 hp.1
  have ht (x) (hx : x ∈ U) : ContinuousOn (fun s => u s x) S :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨hi h, hx⟩)
  have hl := continuousOn_spatial_iteratedFDeriv_of_local_jet_bounds ho u ht
    (fun _ h => hs _ (hi h)) h 1
  have hj : ContinuousOn (fun z : ℝ × A => fderiv ℝ (u z.1) z.2) (S ×ˢ U) := by
    apply ((continuousMultilinearCurryFin1 ℝ A B).continuous.comp_continuousOn hl).congr
    intro z _
    ext v
    exact (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := u z.1) (x := z.2) (fun _ => v)).symm
  exact (hj.continuousAt (prod_mem_nhds hS (ho.mem_nhds hp.2))).continuousWithinAt

/-- Iterate the preceding argument to start the mixed derivative induction. -/
theorem continuous_spatial_jets (ho : IsOpen U)
    (hs : ∀ t ∈ Ioo 0 b, ContDiffOn ℝ ∞ (u t) U)
    (hc : ContinuousOn (Function.uncurry u) (Ioo 0 b ×ˢ U)) (hb : LocalSpatialBounds b U u)
    (n : ℕ) : SpatialJet b U 0 u n := by
  induction n generalizing B with
  | zero => exact contDiffOn_zero.mpr hc
  | succ n ih =>
    refine ⟨contDiffOn_zero.mpr hc,
      fun t ht x hx => ((hs t ht).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp),
      ih (u := fun t => fderiv ℝ (u t))
        (fun t ht => (hs t ht).fderiv_of_isOpen ho (by simp))
        (spatial_derivative_continuous ho hs hc hb) ?_⟩
    intro t ht
    obtain ⟨S, hS, hi, h⟩ := hb t ht
    refine ⟨S, hS, hi, ?_⟩
    intro k K hk hK
    simpa only [norm_iteratedFDeriv_fderiv] using h (k+1) K hk hK

end RicciFlow.HarmonicMaps

end

/-! # Patching spatial estimates and taking traces -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

theorem spatial_jet_local (h : ∀ x ∈ U, ∃ V : Set A, IsOpen V ∧ x ∈ V ∧
    SpatialJet b V k u n) : SpatialJet b U k u n := by
  have hf : ContDiffOn ℝ k (Function.uncurry u) (Ioo 0 b ×ˢ U) := by
    intro p hp
    obtain ⟨V, hv, hx, hu⟩ := h p.2 hp.2
    exact (hu.field.contDiffAt ((isOpen_Ioo.prod hv).mem_nhds
      (show p ∈ Ioo 0 b ×ˢ V from ⟨hp.1, hx⟩))).contDiffWithinAt
  induction n generalizing B with
  | zero => exact hf
  | succ n ih =>
    refine ⟨hf, ?_, ?_⟩
    · intro t ht x hx
      obtain ⟨V, _, hV, hu⟩ := h x hx
      exact hu.2.1 t ht x hV
    · have he : ∀ x ∈ U, ∃ V : Set A, IsOpen V ∧ x ∈ V ∧
          SpatialJet b V k (fun t => fderiv ℝ (u t)) n := by
        intro x hx
        obtain ⟨V, hv, hV, hu⟩ := h x hx
        exact ⟨V, hv, hV, hu.2.2⟩
      apply ih he
      intro p hp
      obtain ⟨V, hv, hx, hu⟩ := he p.2 hp.2
      exact (hu.field.contDiffAt ((isOpen_Ioo.prod hv).mem_nhds
        (show p ∈ Ioo 0 b ×ˢ V from ⟨hp.1, hx⟩))).contDiffWithinAt

theorem spatial_jet_sum {ι : Type*} [Fintype ι] [Nonempty ι] (ho : IsOpen U)
    (f : ι → ℝ → A → B) (hf : ∀ i, SpatialJet b U k (f i) n) :
    SpatialJet b U k (fun t x => ∑ i, f i t x) n := by
  classical
  have h (s : Finset ι) : SpatialJet b U k (fun t x => ∑ i ∈ s, f i t x) n := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨i⟩ := ‹Nonempty ι›
      apply ((hf i).linear ho (0 : B →L[ℝ] B)).congr ho
      simp
    | @insert i s hi ih =>
      apply ((hf i).plus ih ho).congr ho
      simp [Finset.sum_insert hi]
  exact h Finset.univ

end RicciFlow.HarmonicMaps

end

/-! # Derivatives in an extra spatial parameter -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set A} {b r t : ℝ} {k n : ℕ} {u v : ℝ → A → B}

/-- Freeze the last coordinate of a family of curves after taking one
or two derivatives. Each operation consumes only spatial differentiations. -/
theorem ray_jets (ho : IsOpen U) (w : ℝ → A × ℝ → B)
    (hw : ∀ n, SpatialJet b (U ×ˢ univ) k w n) (n : ℕ) :
    SpatialJet b U k (fun t x => deriv (fun s => w t (x, s)) 0) n ∧
    SpatialJet b U k (fun t x => deriv (deriv (fun s => w t (x, s))) 0) n := by
  let L := ContinuousLinearMap.apply ℝ B ((0 : A), (1 : ℝ))
  let H := fun t x => L (fderiv ℝ (w t) x)
  have hH (m : ℕ) : SpatialJet b (U ×ˢ univ) k H m :=
    (hw (m + 1)).2.2.linear (ho.prod isOpen_univ) L
  have he {f : ℝ → A × ℝ → B} (hf : SpatialJet b (U ×ˢ univ) k f 1)
      (t) (ht : t ∈ Ioo 0 b) (x) (hx : x ∈ U) (s : ℝ) :
      deriv (fun r => f t (x, r)) s = L (fderiv ℝ (f t) (x, s)) := by
    have h := hf.2.1 t ht (x, s) ⟨hx, mem_univ _⟩
    exact (h.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s x).prodMk (hasDerivAt_id' s))).deriv
  let l := ContinuousLinearMap.inl ℝ A ℝ
  have hl : MapsTo l U (U ×ˢ univ) := fun _ h => ⟨h, mem_univ _⟩
  refine ⟨((hH n).pull ho l hl).congr ho (fun t ht x hx => he (hw 1) t ht x hx 0), ?_⟩
  apply (((hH (n + 1)).2.2.linear (ho.prod isOpen_univ) L).pull ho l hl).congr ho
  intro t ht x hx
  rw [show deriv (fun s => w t (x, s)) = fun r => H t (x, r) from
    funext (he (hw 1) t ht x hx)]
  exact he (hH 1) t ht x hx 0

end RicciFlow.HarmonicMaps

end

/-! # Adding a geodesic variable to any smooth plot -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {U : Set A} {a : A → M}
  {b : ℝ} {k : ℕ} {u : ℝ → M → B} {Q : B → B → B}

/-- Fix the center of the frame while varying the base point of each geodesic. -/
theorem geodesic_plot (ho : IsOpen U) (ha : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ a U)
    (p : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn 𝓘(ℝ, A × ℝ) 𝓘(ℝ, E) ∞
      (fun z => maximalGeodesic g (a z.1) (smoothOrthoFrame g p i (a z.1)) z.2)
      (U ×ˢ univ) := by
  intro z hz
  have hf := contMDiffAt_iff_contDiffAt.mpr (contDiffAt_fst (𝕜 := ℝ) (p := z) (n := ∞))
  have hs := contMDiffAt_iff_contDiffAt.mpr (contDiffAt_snd (𝕜 := ℝ) (p := z) (n := ∞))
  have ht := (smoothOrthoFrame_smooth g p i).contMDiffAt.comp z
    ((ha.contMDiffAt (ho.mem_nhds hz.1)).comp z hf)
  have hv : ContMDiffAt 𝓘(ℝ, A × ℝ) 𝓘(ℝ, E).tangent ∞
      (fun y => TotalSpace.mk' E (a y.1) (y.2 • smoothOrthoFrame g p i (a y.1))) z :=
    hs.smul_bundle (V := TangentSpace 𝓘(ℝ, E) (M := M)) ht
  simp_rw [← expMap_smul]
  exact ((exp_data g).2.1.contMDiffAt.comp z hv).contMDiffWithinAt

/-- The scalar trace may use any orthonormal frame at this point. -/
theorem laplacian_frame_rays {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (x : M) (e : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    laplacianAt (stationaryMetricFamily g) 0 f x =
      ∑ i, deriv (deriv (f ∘ maximalGeodesic g x (e i))) 0 := by
  refine (laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal g isOpen_univ
    hf.contMDiffOn (mem_univ x) e he).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  let c := maximalGeodesic g x (e i)
  obtain ⟨hc, hg, hv⟩ := launch_data g x (e i)
  have hd := deriv2_comp_geo_on g isOpen_univ hf.contMDiffOn hc hg (t := 0) (mem_univ _)
  have h (y : M) (w : TangentSpace 𝓘(ℝ, E) y) (hy : y = x) (hw : (w : E) = (e i : E)) :
      hessFun g f y w w = hessFun g f x (e i) (e i) := by
    subst y
    exact congrArg (fun a => hessFun g f x a a) hw
  exact (h (c 0) _ (maximalGeodesic_zero g x (e i)) hv).symm.trans hd.symm

end RicciFlow.HarmonicMaps

end

/-! # The time derivative expressed entirely in spatial data -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {U : Set A} {a : A → M}
  {b : ℝ} {k : ℕ} {u : ℝ → M → B} {Q : B → B → B}

/-- Take the trace of the image accelerations and add the given forcing law. -/
def spatialRate (Q : B → B → B) (f : M → B) (x : M) : B :=
  (∑ i, deriv (deriv (f ∘ maximalGeodesic g x (smoothOrthoFrame g x i x))) 0) +
    forceTrace g Q f x

/-- Every scalar observation gives the scalar Laplacian plus the observed force. -/
theorem spatial_rate_observe {f : M → B} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ f)
    (x : M) (l : B →L[ℝ] ℝ) :
    l (spatialRate g Q f x) = laplacianAt (stationaryMetricFamily g) 0 (l ∘ f) x +
      l (forceTrace g Q f x) := by
  rw [spatialRate, map_add, map_sum, laplacian_rays g (l.contMDiff.comp hf)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := (launch_data g x (smoothOrthoFrame g x i x)).1
  exact (linear_acceleration (contMDiff_iff_contDiff.mp (hf.comp hc)) l).symm

/-- A locally smooth orthonormal frame may replace the centered frame.
This equality is needed before differentiating the right hand side. -/
theorem spatial_rate_frame (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    {f : M → B} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ f)
    (x : M) (e : Fin (Module.finrank ℝ E) → TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    spatialRate g Q f x =
      ∑ i, let c := f ∘ maximalGeodesic g x (e i)
           deriv (deriv c) 0 + Q (f x) (deriv c 0) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro l
  rw [spatial_rate_observe g hf, laplacian_frame_rays g (l.contMDiff.comp hf) x e he,
    force_trace_frame g hq hd f x e he, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let c := maximalGeodesic g x (e i)
  have h0 : c 0 = x := maximalGeodesic_zero g x (e i)
  obtain ⟨hc, _, hv⟩ := launch_data g x (e i)
  have hw : deriv (f ∘ c) 0 = pushVector (F := E) f x (e i) := by
    rw [← model_speed, image_velocity hf hc]
    exact congrArg₂ (fun (p : M) (v : E) => pushVector (F := E) f p v) h0 hv
  change deriv (deriv (l ∘ (f ∘ c))) 0 + _ =
    l (deriv (deriv (f ∘ c)) 0 + Q (f x) (deriv (f ∘ c) 0))
  rw [linear_acceleration (contMDiff_iff_contDiff.mp (hf.comp hc)), hw, map_add]

end RicciFlow.HarmonicMaps

end

/-! # Propagating regularity through the spatial operator -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {U : Set A} {a : A → M}
  {b : ℝ} {k : ℕ} {u : ℝ → M → B} {Q : B → B → B}

/-- Joint C^k regularity of every spatial derivative, tested on plots.
The plot dimensions can change when we add a geodesic variable. -/
def PlotJets (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (b : ℝ) (k : ℕ) (u : ℝ → M → B) : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (U : Set A), IsOpen U → ∀ a : A → M, ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ a U →
      ∀ n, SpatialJet b U k (fun t => u t ∘ a) n

/-- In a fixed smooth frame, a single summand involves only two spatial
derivatives and a smooth function of values and first derivatives. -/
theorem rate_summand_jets [FiniteDimensional ℝ A] (hu : PlotJets E b k u)
    (hq : ContDiff ℝ ∞ (Function.uncurry Q)) (ho : IsOpen U)
    (ha : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ a U)
    (p : M) (i : Fin (Module.finrank ℝ E)) (n : ℕ) :
    SpatialJet b U k (fun t y =>
      let c := u t ∘ maximalGeodesic g (a y) (smoothOrthoFrame g p i (a y))
      deriv (deriv c) 0 + Q (u t (a y)) (deriv c 0)) n := by
  have hj := hu _ _ (ho.prod isOpen_univ) _ (geodesic_plot g ho ha p i)
  obtain ⟨h1, h2⟩ := ray_jets ho _ hj n
  exact h2.plus (((hu _ U ho a ha n).pair h1 ho).observe ho hq) ho

/-- Taking the trace in the smooth local frame preserves the joint order.
The input supplies all spatial orders. -/
theorem spatial_rate_jets (hu : PlotJets E b k u)
    (hs : ∀ t ∈ Ioo 0 b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (u t))
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a) :
    PlotJets E b k (fun t => spatialRate g Q (u t)) := by
  intro A _ _ _ U ho a ha n
  apply spatial_jet_local
  intro x hx
  have hn := (ha.continuousOn.continuousAt (ho.mem_nhds hx))
    (smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓘(ℝ, E)) (a x))
  obtain ⟨V, hv, hop, hxv⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) hn)
  have hvu : V ⊆ U := hv.trans inter_subset_left
  refine ⟨V, hop, hxv, ?_⟩
  apply (spatial_jet_sum hop _
    (fun i => rate_summand_jets g hu hq hop (ha.mono hvu) (a x) i n)).congr hop
  intro t ht y hy
  exact spatial_rate_frame g hq hd (hs t ht) (a y) _
    (smoothOrthoFrame_orthonormal g (a x) (hv hy).2)

end RicciFlow.HarmonicMaps

end

/-! # The vector forward derivative at a smooth slice -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

/-- The vector right derivative at one spatially smooth time. -/
theorem MildArc.forward {r : ℝ} (hr : r ∈ Ioo 0 b)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u r)) (x : M) :
    HasDerivWithinAt (fun t => Y.u t x) (spatialRate g Q (Y.u r) x) (Ioi r) r := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
  have hv : HasDerivWithinAt (fun t => L (Y.u t x)) (L (spatialRate g Q (Y.u r) x))
      (Ioi r) r := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    let l := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    let u : ℝ → C(M, ℝ) := fun t => if h : t ∈ Icc 0 b then
      ⟨l ∘ Y.u t, l.continuous.comp (Y.spatial.slices t h).continuous⟩ else 0
    have eq (s) (h : s ∈ Icc 0 b) : ⇑(u s) = l ∘ Y.u s := by
      dsimp only [u]
      rw [dite_eq_left h]
      rfl
    have hc : ContinuousOn u (Icc 0 b) := by
      apply ContinuousMap.continuousOn_of_continuousOn_uncurry
      exact (l.continuous.comp_continuousOn Y.spatial.joint).congr
        (fun p hp => congrFun (eq p.1 hp.1) p.2)
    have hF : ContinuousOn (forceComponent Y.force i) (Icc 0 b) := by
      apply ContinuousMap.continuousOn_of_continuousOn_uncurry
      exact l.continuous.comp_continuousOn
        ((Y.continuous.comp continuous_fst.continuousOn (fun _ h => h.1)).eval
          continuous_snd.continuousOn)
    have hs' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u r) := by
      rw [eq r (Ioo_subset_Icc_self hr)]
      exact l.contMDiff.comp hs
    have h := mild_right_derivative g hF (f := l ∘ f) (l.continuous.comp f.continuous)
      hc (fun s ht y => (congrFun (eq s (Ioo_subset_Icc_self ht)) y).trans
        (Y.integral s (Ioo_subset_Ioc_self ht) y i)) hr hs' x
    change HasDerivWithinAt (fun t => l (Y.u t x)) (l (spatialRate g Q (Y.u r) x)) _ _
    rw [spatial_rate_observe g hs, ← Y.trace r (Ioo_subset_Icc_self hr),
      ← eq r (Ioo_subset_Icc_self hr)]
    apply h.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)] with s hs
      exact (congrFun (eq s (Ioo_subset_Icc_self hs)) x).symm
    · exact (congrFun (eq r (Ioo_subset_Icc_self hr)) x).symm
  exact L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt r hv

end RicciFlow.HarmonicMaps

end

/-! # Joint regularity from spatial regularity -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E] [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem PlotJets.time_continuous {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {v : ℝ → M → B} {k : ℕ} (h : PlotJets E b k v) (x : M) :
    ContinuousOn (fun s => v s x) (Ioo 0 b) :=
  (h ℝ univ isOpen_univ (fun _ => x) contMDiffOn_const 0).field.continuousOn.comp
    (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousOn
    (fun _ h => ⟨h, mem_univ _⟩)

/-- Pointwise forward differentiation becomes a genuine differential
equation before we know even one joint derivative. -/
theorem MildArc.time_derivative (hu : PlotJets E b 0 Y.u)
    (hs : ∀ t ∈ Ioo 0 b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u t))
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    {r : ℝ} (hr : r ∈ Ioo 0 b) (x : M) :
    HasDerivAt (fun s => Y.u s x) (spatialRate g Q (Y.u r) x) r := by
  have hc := (spatial_rate_jets g hu hs hq hd).time_continuous x
  exact derivative_of_time_integral hc hr
    (fun _ ht => right_derivative_integral (hu.time_continuous x) hc
      (fun _ h => Y.forward h (hs _ h) x) hr ht)

/-- Improve the joint order of every spatial derivative at once.
The spatial operator uses two additional space derivatives at each step. -/
theorem MildArc.all_jets (hu : PlotJets E b 0 Y.u)
    (hs : ∀ t ∈ Ioo 0 b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u t))
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a) (k : ℕ) :
    PlotJets E b k Y.u := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    intro B _ _ _ U ho a ha
    exact spatial_jet_upgrade ho (ih B U ho a ha) (spatial_rate_jets g ih hs hq hd B U ho a ha)
      (fun _ ht y _ => Y.time_derivative hu hs hq hd ht (a y))

end RicciFlow.HarmonicMaps

end

/-! # No temporal regularity hypothesis in the bootstrap -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

/-- One source embedding lets us read joint smoothness from the plot estimates. -/
theorem MildArc.smooth_of_jets (hu : PlotJets E b 0 Y.u)
    (hs : ∀ t ∈ Ioo 0 b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u t))
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a) :
    Y.SmoothInterior := by
  intro p hp
  have : Nonempty M := ⟨p.2⟩
  obtain ⟨m, e, r, U, he, _, _, ho, hi, hr, h⟩ :=
    exists_compact_embedding_and_retraction (E := E) (M := M)
  have hw : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) => Y.u p.1 (r p.2))
      (Ioo 0 b ×ˢ U) := contDiffOn_infty.mpr fun k =>
    (Y.all_jets hu hs hq hd k _ U ho r hr 0).field
  have ht : (p.1, e p.2) ∈ Ioo 0 b ×ˢ U := ⟨hp, hi (mem_range_self _)⟩
  have hq' := contMDiffAt_iff_contDiffAt.mpr (hw.contDiffAt ((isOpen_Ioo.prod ho).mem_nhds ht))
  have hP : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m))
      ∞ (fun z : ℝ × M => (z.1, e z.2)) p :=
    contMDiffAt_fst.prodMk_space (he.contMDiffAt.comp _ contMDiffAt_snd)
  apply (hq'.comp p hP).congr_of_eventuallyEq
  exact Eventually.of_forall fun z => congrArg (Y.u z.1) (h z.2).symm

/-- Only spatial derivatives are estimated. In particular no Hölder estimate
or time derivative, even a first one, occurs among the inputs. -/
theorem MildArc.smooth_of_spatial_bounds
    (hs : ∀ t ∈ Ioo 0 b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u t))
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    (hb : ∀ (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))), IsOpen U →
      ∀ a : EuclideanSpace ℝ (Fin m) → M,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ a U →
      LocalSpatialBounds b U (fun t => Y.u t ∘ a)) :
    Y.SmoothInterior := by
  apply Y.smooth_of_jets _ hs hq hd
  intro A _ _ _ U ho a ha k
  let m := Module.finrank ℝ A
  let L : A ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [m])
  let V := L.symm ⁻¹' U
  have hv : IsOpen V := ho.preimage L.symm.continuous
  have hp := ha.comp (contMDiff_iff_contDiff.mpr L.symm.contDiff).contMDiffOn
    (show MapsTo L.symm V U from fun _ h => h)
  have hc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      Y.u p.1 ((a ∘ L.symm) p.2)) (Ioo 0 b ×ˢ V) :=
    Y.spatial.joint.comp (continuousOn_fst.prodMk
      (hp.continuousOn.comp continuousOn_snd (fun _ h => h.2)))
      (fun _ h => ⟨Ioo_subset_Icc_self h.1, mem_univ _⟩)
  have h := continuous_spatial_jets hv
    (fun t ht => contMDiffOn_iff_contDiffOn.mp ((hs t ht).comp_contMDiffOn hp))
    hc (hb m V hv _ hp) k
  have hi : MapsTo L.toContinuousLinearMap U V := by
    intro x hx
    simpa [V] using hx
  apply (h.pull ho _ hi).congr ho
  intro t _ x _
  simp

end RicciFlow.HarmonicMaps

end

/-! # Splitting the forcing integral at any restart time -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack

variable {r t b : ℝ}

variable {F : ℝ → C(M, ℝ)}

/-- Use absolute forcing time on the shifted interval, filling the last
endpoint by the identity heat step. -/
theorem response_interval (a : ℝ) (ht : 0 ≤ t) (x : M) :
    heatResponse g (fun s => F (s + a)) t x =
      ∫ s in a..t + a, heatSlice g (t + a - s) (F s) x := by
  let W := fun s => heatSlice g (t + a - s) (F s) x
  have he : (∫ s in (0 : ℝ)..t, W (t + a - s)) = ∫ s in a..t + a, W s := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero, add_sub_cancel_left]
  refine Eq.trans ?_ he
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only [W]
  rw [sub_sub_cancel, heat_slice_apply g hs.1, show t + a - s = t - s + a by ring]

/-- After advancing the old slice, exactly the new forcing interval remains.
This includes a restart at zero and a last observation at the old endpoint. -/
theorem mild_shift {a : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hb : t + a ≤ b)
    (hf : ContinuousOn F (Icc 0 b)) {f : M → ℝ} (h0 : Continuous f)
    {u : ℝ → M → ℝ} (hu : Continuous (u a)) (hi : u 0 = f)
    (he : ∀ s ∈ Ioc 0 b, ∀ x, u s x = heatAverage g s f x + heatResponse g F s x)
    (x : M) :
    u (t + a) x = heatAverage g t (u a) x + heatResponse g (fun s => F (s + a)) t x := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa only [add_zero, hi] using he t ⟨ht, by simpa using hb⟩ x
  have h1 : a ∈ Ioc 0 b := ⟨h, by linarith⟩
  let W := fun s => heatSlice g (t + a - s) (F s) x
  have hc : ContinuousOn W (Icc 0 (t + a)) :=
    heat_slice_continuous g (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => sub_nonneg.mpr hs.2) (hf.mono (Icc_subset_Icc_right hb)) x
  have hW : heatAverage g t (u a) x = heatAverage g (t + a) f x +
      ∫ s in (0 : ℝ)..a, W s := by
    have hR := heat_restart g hf h1 (show a < t + a by linarith) h0 hu (he a h1) x
    rw [add_sub_cancel_right] at hR
    refine hR.trans (congrArg (_ + ·) ?_)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro s hs
    exact (congrFun (heat_slice_apply g (show 0 < t + a - s by linarith [hs.2]) (F s)) x).symm
  have hI : heatResponse g F (t + a) x = ∫ s in (0 : ℝ)..t + a, W s := by
    simpa only [add_zero, W] using response_interval g (F := F) 0 (show 0 ≤ t + a by linarith) x
  have h2 : a ≤ t + a := by linarith
  have hL : IntervalIntegrable W volume 0 a :=
    (hc.mono (by rw [uIcc_of_le ha]; exact Icc_subset_Icc_right h2)).intervalIntegrable
  have hR : IntervalIntegrable W volume a (t + a) :=
    (hc.mono (by rw [uIcc_of_le h2]; exact Icc_subset_Icc_left ha)).intervalIntegrable
  rw [he _ ⟨by linarith, hb⟩, hI, hW, response_interval g a ht.le, add_assoc,
    ← intervalIntegral.integral_add_adjacent_intervals hL hR]

end RicciFlow.HarmonicMaps

end

/-! # Restricting a mild solution to a later time window -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

variable {a d R : ℝ}

/-- Regard the slice at a as a new continuous initial map. -/
def MildArc.startAt (ha : a ∈ Icc 0 b) : C(M, EuclideanSpace ℝ (Fin n)) :=
  ⟨Y.u a, (Y.spatial.slices a ha).continuous⟩

/-- Restrict to [a,a+d] and reset its time coordinate. -/
def MildArc.window (ha : a ∈ Icc 0 b) (hb : d + a ≤ b) :
    MildArc g Q (Y.startAt ha) d := by
  have hm : MapsTo (fun s => s + a) (Icc 0 d) (Icc 0 b) :=
    fun _ h => ⟨add_nonneg h.1 ha.1, (add_le_add_left h.2 a).trans hb⟩
  refine ⟨fun t => Y.u (t + a), fun t => Y.force (t + a), ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg Y.u (zero_add a)
  · refine ⟨fun _ h => Y.spatial.slices _ (hm h), ?_, ?_⟩
    · exact Y.spatial.joint.comp
        ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
        (fun _ h => ⟨hm h.1, h.2⟩)
    · exact Y.spatial.spatial.comp
        ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
        (fun _ h => ⟨hm h.1, h.2⟩)
  · exact Y.continuous.comp (continuous_id.add continuous_const).continuousOn hm
  · exact fun _ h => Y.trace _ (hm h)
  · intro t ht x i
    let l := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    have hF : ContinuousOn (forceComponent Y.force i) (Icc 0 b) := by
      apply ContinuousMap.continuousOn_of_continuousOn_uncurry
      exact l.continuous.comp_continuousOn
        ((Y.continuous.comp continuous_fst.continuousOn (fun _ h => h.1)).eval
          continuous_snd.continuousOn)
    exact mild_shift g ha.1 ht.1 (hm (Ioc_subset_Icc_self ht)).2 hF
      (f := l ∘ f) (l.continuous.comp f.continuous) (u := fun s => l ∘ Y.u s)
      (l.continuous.comp (Y.spatial.slices _ ha).continuous) (congrArg (l ∘ ·) Y.initial)
      (fun _ h y => Y.integral _ h y i) x

/-- The same two bounds serve on every translated interval. -/
theorem MildArc.window_bounds (ha : a ∈ Icc 0 b) (hb : d + a ≤ b)
    (hj : JetBound g b A Y.u) (hr : ∀ t ∈ Icc 0 b, ‖Y.force t‖ ≤ R) :
    JetBound g d A (Y.window ha hb).u ∧ ∀ t ∈ Icc 0 d, ‖(Y.window ha hb).force t‖ ≤ R := by
  have hm : MapsTo (fun s => s + a) (Icc 0 d) (Icc 0 b) :=
    fun _ h => ⟨add_nonneg h.1 ha.1, (add_le_add_left h.2 a).trans hb⟩
  exact ⟨fun _ h => hj _ (hm h), fun _ h => hr _ (hm h)⟩

end RicciFlow.HarmonicMaps

end

/-! # A single observation, with no time regularity assumed -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- At a single fraction of the interval, ask for smoothness in space
and compact plot bounds of orders two and above. -/
def SnapshotSmoothing : Prop :=
  ∀ (n : ℕ) (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ ∞ (Function.uncurry Q) →
    (∀ z a, ∀ t : ℝ, Q z (t • a) = t ^ 2 • Q z a) →
    (∃ T : Set (EuclideanSpace ℝ (Fin n)), IsCompact T ∧ ∀ z ∉ T, ∀ a, Q z a = 0) →
    ∀ b ∈ Ioc (0 : ℝ) 1, ∀ A R : ℝ, 0 ≤ A → 0 ≤ R →
    ∀ f : ℕ → C(M, EuclideanSpace ℝ (Fin n)),
    (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (f j)) →
    ∀ Y : ∀ j, MildArc g Q (f j) b, (∀ j, JetBound g b A (Y j).u) →
    (∀ j t, t ∈ Icc 0 b → ‖(Y j).force t‖ ≤ R) →
    (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ((Y j).u (b / 2 / 2))) ∧
      ∀ (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) (_ : IsOpen U)
        (a : EuclideanSpace ℝ (Fin m) → M),
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ a U →
        ∀ k : ℕ, 2 ≤ k → ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K → K ⊆ U →
          ∃ D : ℝ, ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ k ((Y j).u (b / 2 / 2) ∘ a) x‖ ≤ D

/-- Include the two orders already controlled by the fixed point construction. -/
theorem snapshot_family (reg : SnapshotSmoothing g) :
  ∀ (n : ℕ) (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ ∞ (Function.uncurry Q) →
    (∀ z a, ∀ t : ℝ, Q z (t • a) = t ^ 2 • Q z a) →
    (∃ T : Set (EuclideanSpace ℝ (Fin n)), IsCompact T ∧ ∀ z ∉ T, ∀ a, Q z a = 0) →
    ∀ b ∈ Ioc (0 : ℝ) 1, ∀ A R : ℝ, 0 ≤ A → 0 ≤ R →
    ∀ f : ℕ → C(M, EuclideanSpace ℝ (Fin n)),
    (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (f j)) →
    ∀ Y : ∀ j, MildArc g Q (f j) b, (∀ j, JetBound g b A (Y j).u) →
    (∀ j t, t ∈ Icc 0 b → ‖(Y j).force t‖ ≤ R) →
    (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ((Y j).u (b / 2 / 2))) ∧
      ∀ (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) (_ : IsOpen U)
        (a : EuclideanSpace ℝ (Fin m) → M),
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ a U →
        ∀ k : ℕ, ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K → K ⊆ U →
          ∃ D : ℝ, ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ k ((Y j).u (b / 2 / 2) ∘ a) x‖ ≤ D := by
  intro n Q hq hd hs b hb A R ha hr f hf Y hj hR
  obtain ⟨hu, high⟩ := reg n Q hq hd hs b hb A R ha hr f hf Y hj hR
  refine ⟨hu, ?_⟩
  intro m U ho a hc k K hp hi
  by_cases hl : k ≤ 1
  · obtain ⟨L, hL⟩ := mild_low_orders g Y ha hj ho hc hl hp hi
    exact ⟨L, hL _ ⟨by linarith [hb.1], by linarith [hb.1]⟩⟩
  exact high m U ho a hc k (by omega) K hp hi

end RicciFlow.HarmonicMaps

end

/-! # Reaching any interior time by finitely many restarts -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

variable {R : ℝ}

/-- Hold the final time fixed. Its remaining margin permits a positive
step size all the way from zero to that time. -/
theorem MildArc.smooth_at_every_time (reg : SnapshotSmoothing g)
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    (hs : ∃ T : Set (EuclideanSpace ℝ (Fin n)), IsCompact T ∧ ∀ z ∉ T, ∀ a, Q z a = 0)
    (hb : b ∈ Ioc 0 1) (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hj : JetBound g b A Y.u) (hR : ∀ t ∈ Icc 0 b, ‖Y.force t‖ ≤ R)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f) :
    ∀ t ∈ Ioo 0 b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u t) := by
  intro t ht
  let δ := (b - t) / 4
  have hp : 0 < δ := by unfold δ; linarith [ht.2]
  have hz : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u 0) := by rwa [Y.initial]
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
  suffices ∀ l : ℕ, ∀ s ∈ Icc 0 t, s ≤ l * δ →
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u s) from
    this N t ⟨ht.1.le, le_rfl⟩ ((div_lt_iff₀ hp).mp hN).le
  intro l
  induction l with
  | zero =>
    intro s h hle
    rw [show s = 0 by exact le_antisymm (by simpa using hle) h.1]
    exact hz
  | succ l ih =>
    intro s h hle
    rcases h.1.eq_or_lt with h0 | h0
    · rwa [← h0]
    let r := max 0 (s - δ)
    have hrs : r < s := max_lt h0 (sub_lt_self _ hp)
    have hm : r ∈ Icc 0 t := ⟨le_max_left _ _, hrs.le.trans h.2⟩
    have hu : r ∈ Icc 0 b := ⟨hm.1, hm.2.trans ht.2.le⟩
    have hsm := ih r hm (max_le (by positivity) (by push_cast at hle; linarith))
    let d := 4 * (s - r)
    have hw : d + r ≤ b := by
      have hl : s - δ ≤ r := le_max_right _ _
      unfold d
      linarith [h.2, show 4 * δ = b - t by unfold δ; ring]
    have hv : d ∈ Ioc 0 1 :=
      ⟨by unfold d; linarith, by linarith [hu.1, hb.2]⟩
    have hB := Y.window_bounds hu hw hj hR
    have ht' := (reg n Q hq hd hs d hv A R ha hr (fun _ => Y.startAt hu)
      (fun _ => hsm) (fun _ => Y.window hu hw) (fun _ => hB.1) (fun _ => hB.2)).1 0
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u (d / 2 / 2 + r)) at ht'
    rwa [show d / 2 / 2 + r = s by unfold d; ring] at ht'

end RicciFlow.HarmonicMaps

end

/-! # From bounds on sequences of snapshots to local bounds in time -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

variable {R : ℝ}

/-- If no common bound existed, one could select one violation per integer. -/
theorem uniform_of_sequence {X : Type*} {S : Set ℝ} {K : Set X} (v : ℝ → X → ℝ)
    (h : ∀ p : ℕ → ℝ, (∀ j, p j ∈ S) → ∃ C : ℝ, ∀ j x, x ∈ K → v (p j) x ≤ C) :
    ∃ D : ℝ, ∀ s ∈ S, ∀ x ∈ K, v s x ≤ D := by
  by_contra! hn
  choose s hs x hx hgt using fun j : ℕ => hn j
  obtain ⟨C, hC⟩ := h s hs
  obtain ⟨j, hj⟩ := exists_nat_gt C
  exact (not_lt_of_ge (hC j _ (hx j))) (hj.trans (hgt j))

/-- Vary the starting time, keeping the window length and both bounds fixed. -/
theorem MildArc.local_of_snapshot (reg : SnapshotSmoothing g)
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    (hs : ∃ T : Set (EuclideanSpace ℝ (Fin n)), IsCompact T ∧ ∀ z ∉ T, ∀ a, Q z a = 0)
    (hb : b ∈ Ioc 0 1) (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hj : JetBound g b A Y.u) (hR : ∀ t ∈ Icc 0 b, ‖Y.force t‖ ≤ R)
    (hu : ∀ t ∈ Ioo 0 b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u t))
    (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) (ho : IsOpen U)
    (a : EuclideanSpace ℝ (Fin m) → M)
    (hc : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ a U) :
    LocalSpatialBounds b U (fun t => Y.u t ∘ a) := by
  intro t ht
  let d := min t (b - t)
  have hp : 0 < d := lt_min ht.1 (sub_pos.mpr ht.2)
  have hl : d ≤ t := min_le_left _ _
  have hh : d ≤ b - t := min_le_right _ _
  have hv : d ∈ Ioc 0 1 := ⟨hp, hl.trans (ht.2.le.trans hb.2)⟩
  let q := d / 2 / 2
  have hq' : 0 < q := half_pos (half_pos hp)
  have he : q < d := by unfold q; linarith
  let S := Ioo q (b - d + q)
  have hS : S ⊆ Ioo 0 b := fun s h => ⟨hq'.trans h.1, by linarith [h.2]⟩
  refine ⟨S, Ioo_mem_nhds (he.trans_le hl) (by linarith), hS, ?_⟩
  intro k K hK hi
  apply uniform_of_sequence (fun s x => ‖iteratedFDeriv ℝ k (Y.u s ∘ a) x‖)
  intro p h
  have hm (j : ℕ) : p j - q ∈ Ioo 0 b :=
    ⟨sub_pos.mpr (h j).1, by linarith [(h j).2]⟩
  have ht' (j : ℕ) := Ioo_subset_Icc_self (hm j)
  have hw (j : ℕ) : d + (p j - q) ≤ b := by linarith [(h j).2]
  have hB (j : ℕ) := Y.window_bounds (ht' j) (hw j) hj hR
  obtain ⟨D, hD⟩ := (snapshot_family g reg n Q hq hd hs d hv A R ha hr
    (fun j => Y.startAt (ht' j)) (fun j => hu _ (hm j))
    (fun j => Y.window (ht' j) (hw j)) (fun j => (hB j).1) (fun j => (hB j).2)).2
    m U ho a hc k K hK hi
  refine ⟨D, fun j x hx => ?_⟩
  have hh' : ‖iteratedFDeriv ℝ k (Y.u (q + (p j - q)) ∘ a) x‖ ≤ D := hD j x hx
  rwa [add_sub_cancel] at hh'

end RicciFlow.HarmonicMaps

end

/-! # Eells–Sampson from one purely spatial observation -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- Recover the full interior assertion, including joint smoothness. -/
theorem interior_smoothing_of_snapshot (reg : SnapshotSmoothing g) : InteriorSmoothing g := by
  intro n Q hq hd hs b hb A R ha hr f hf Y hj hR
  refine ⟨fun j => ?_, (reg n Q hq hd hs b hb A R ha hr f hf Y hj hR).2⟩
  have hu := (Y j).smooth_at_every_time reg hq hd hs hb ha hr (hj j) (hR j) (hf j)
  exact (Y j).smooth_of_spatial_bounds hu hq hd
    ((Y j).local_of_snapshot reg hq hd hs hb ha hr (hj j) (hR j) hu)

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N] [Nonempty N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

local instance snapshotMeasurable : MeasurableSpace M := borel M
local instance snapshotBorel : BorelSpace M := ⟨rfl⟩

/-- The conditional Eells–Sampson theorem with only spatial snapshot estimates as analytic input. -/
theorem exists_minimizer_of_snapshot (f₀ : C(M, N)) (hk : NonpositiveSectional h)
    (reg : SnapshotSmoothing g) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v :=
  exists_minimizer_of_interior g h f₀ hk (interior_smoothing_of_snapshot g reg)

end RicciFlow.HarmonicMaps

end

/-! # Linear heat paths with a prescribed continuous source -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- A mild heat path with prescribed force. No relation between the force
and the first differential is required. -/
structure DrivenHeat (f : C(M, EuclideanSpace ℝ (Fin n))) (b : ℝ) where
  u : ℝ → M → EuclideanSpace ℝ (Fin n)
  force : ℝ → C(M, EuclideanSpace ℝ (Fin n))
  initial : u 0 = f
  spatial : SpatialC1 E b u
  continuous : ContinuousOn force (Icc 0 b)
  integral : ∀ t ∈ Ioc 0 b, ∀ x i, u t x i =
    heatAverage g t (fun y => f y i) x + heatResponse g (forceComponent force i) t x

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Z : DrivenHeat g f b)

/-- The linear identity also holds on a terminal subinterval. -/
theorem DrivenHeat.restart {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hb : t + a ≤ b)
    (x : M) (i : Fin n) :
    Z.u (t + a) x i = heatAverage g t (fun y => Z.u a y i) x +
      heatResponse g (fun s => forceComponent Z.force i (s + a)) t x := by
  let l := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hF : ContinuousOn (forceComponent Z.force i) (Icc 0 b) := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    exact l.continuous.comp_continuousOn
      ((Z.continuous.comp continuous_fst.continuousOn (fun _ h => h.1)).eval
        continuous_snd.continuousOn)
  exact mild_shift g ha ht hb hF (f := l ∘ f) (l.continuous.comp f.continuous)
    (u := fun s => l ∘ Z.u s)
    (l.continuous.comp (Z.spatial.slices a ⟨ha, by linarith⟩).continuous)
    (congrArg (l ∘ ·) Z.initial) (fun _ h y => Z.integral _ h y i) x

/-- Reevaluate the nonlinear source on a linear heat path, extending
by zero outside the closed time interval. -/
def DrivenHeat.update (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)) (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a) (t : ℝ) :
    C(M, EuclideanSpace ℝ (Fin n)) :=
  if h : t ∈ Icc 0 b then
    ⟨_, (force_trace_continuous g hq hd Z.spatial).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨h, mem_univ _⟩)⟩
  else 0

theorem DrivenHeat.update_eq (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    {t : ℝ} (ht : t ∈ Icc 0 b) (x : M) :
    Z.update Q hq hd t x = forceTrace g Q (Z.u t) x := by
  rw [update, dite_eq_left ht]
  rfl

theorem DrivenHeat.update_continuous (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a) :
    ContinuousOn (Z.update Q hq hd) (Icc 0 b) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  exact (force_trace_continuous g hq hd Z.spatial).congr
    (fun p h => Z.update_eq hq hd h.1 p.2)

end RicciFlow.HarmonicMaps

end

/-! # Changing the source without changing the initial value -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {g} {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b)

variable [Nonempty M]

/-- Replacing the prescribed force adds exactly the heat response to its change.
This construction works also when the new initial slice is only C¹. -/
def MildArc.redrive (hb : b ∈ Icc (0 : ℝ) 1) (F : ℝ → C(M, EuclideanSpace ℝ (Fin n)))
    (hc : ContinuousOn F (Icc 0 b)) : DrivenHeat g f b := by
  have be := isCompact_Icc.exists_bound_of_continuousOn (hc.sub Y.continuous)
  let D := be.choose
  have hD := be.choose_spec
  have hh := hc.mono (Ioo_subset_Icc_self (a := 0) (b := b))
  have hy := Y.continuous.mono (Ioo_subset_Icc_self (a := 0) (b := b))
  have hu := vector_response_c1 g hb (hh.sub hy) (abs_nonneg D)
    (fun s hs => (hD _ (Ioo_subset_Icc_self hs)).trans (le_abs_self _))
  refine ⟨Y.u + vectorResponse g (F - Y.force), F, ?_, Y.spatial.add hu, hc, ?_⟩
  · rw [Pi.add_apply, vector_response_zero, add_zero, Y.initial]
  intro t ht x i
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn Y.continuous
  rw [Pi.add_apply, vector_response_sub g hh hy (fun s hs => hC s (Ioo_subset_Icc_self hs))
    (fun s hs => hB s (Ioo_subset_Icc_self hs)) ht.2]
  change Y.u t x i + (heatResponse g (forceComponent F i) t x -
    heatResponse g (forceComponent Y.force i) t x) = _
  rw [Y.integral t ht x i]
  ring

/-- The change in the solution is independent of the common initial map. -/
theorem MildArc.redrive_sub (hb : b ∈ Icc (0 : ℝ) 1) (hc : ContinuousOn F (Icc 0 b)) :
    (Y.redrive hb F hc).u - Y.u = vectorResponse g (F - Y.force) :=
  add_sub_cancel_left _ _

end RicciFlow.HarmonicMaps

end

/-! # Uniform contraction around an existing mild solution -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- On every sufficiently short window, compare the next force to the actual
one. The contraction radius depends only on the available bounds. -/
theorem picard_step [Nonempty M] (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    (A R : ℝ) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ q ∈ Ico (0 : ℝ) 1,
      ∀ b : ℝ, b ∈ Icc 0 δ → ∀ hb : b ∈ Icc (0 : ℝ) 1,
      ∀ {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b), JetBound g b A Y.u →
      ∀ F : ℝ → C(M, EuclideanSpace ℝ (Fin n)), ∀ hc : ContinuousOn F (Icc 0 b),
      ∀ d ∈ Icc 0 R, (∀ t ∈ Icc 0 b, ‖(F - Y.force) t‖ ≤ d) →
      let Z := Y.redrive hb F hc
      JetBound g b (A + 1) Z.u ∧ JetBound g b d (Z.u - Y.u) ∧
        ∀ t ∈ Icc 0 b, ‖(Z.update Q hq hd - Y.force) t‖ ≤ q * d := by
  obtain ⟨C, hc, hC⟩ := vector_response_gain g n
  obtain ⟨_, L, _, hl, hL⟩ := force_trace_bounds g hq (A + 1)
  obtain ⟨δ, hδ, hsize, hsmall⟩ := small_force_time C (L + 1) R
  have hq0 : 0 ≤ (L + 1) * (C * Real.sqrt δ) := by positivity
  refine ⟨δ, hδ, _, ⟨hq0, hsmall⟩, ?_⟩
  intro b ht hb f Y hj F hf d hd' hD Z
  have hm : C * Real.sqrt b ≤ C * Real.sqrt δ :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) hc
  have hs : C * Real.sqrt b ≤ 1 := by
    have : 0 ≤ L * (C * Real.sqrt δ) := by positivity
    linarith
  have hg : JetBound g b (C * Real.sqrt b * d) (Z.u - Y.u) := by
    rw [show Z = Y.redrive hb F hf from rfl, Y.redrive_sub]
    exact hC b d _ hb ((hf.sub Y.continuous).mono Ioo_subset_Icc_self) hd'.1
      (fun _ h => hD _ (Ioo_subset_Icc_self h))
  have hw := hg.mono ((mul_le_mul hm hd'.2 hd'.1 (by positivity)).trans hsize)
  have hy : JetBound g b (A + 1) Z.u := by
    rw [show Z.u = Y.u + (Z.u - Y.u) by abel]
    rw [show Z = Y.redrive hb F hf from rfl, Y.redrive_sub] at hw ⊢
    exact hj.add hw Y.spatial (vector_response_c1 g hb
      ((hf.sub Y.continuous).mono Ioo_subset_Icc_self) hd'.1
      (fun _ h => hD _ (Ioo_subset_Icc_self h)))
  refine ⟨hy, hg.mono (by simpa using mul_le_mul_of_nonneg_right hs hd'.1), ?_⟩
  intro t h
  rw [ContinuousMap.norm_le _ (mul_nonneg hq0 hd'.1)]
  intro x
  change ‖Z.update Q hq hd t x - Y.force t x‖ ≤ _
  rw [Z.update_eq hq hd h, Y.trace _ h]
  refine ((hL b Z.u hy t h x).2 Y.u (hj.mono (by linarith)) _
    (hg.difference Z.spatial Y.spatial h x)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hm (by positivity)
    (by positivity)) hd'.1

end RicciFlow.HarmonicMaps

end

/-! # Linear approximations to any bounded mild path -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

variable {n : ℕ} {b T A : ℝ} {F G : ℝ → C(M, EuclideanSpace ℝ (Fin n))}
  {Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack

/-- The time is independent of the solution and of all higher initial derivatives.
The approximations solve successive linear equations and converge even at the endpoint. -/
theorem picard_paths [Nonempty M] (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    (A R : ℝ) (hr : 0 ≤ R) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc 0 δ,
      ∀ {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b), JetBound g b A Y.u →
      (∀ t ∈ Icc 0 b, ‖Y.force t‖ ≤ R) → ∃ Z : ℕ → DrivenHeat g f b,
        (∀ j, JetBound g b (A + 1) (Z j).u) ∧ (Z 0).force = 0 ∧
        (∀ j t, t ∈ Icc 0 b → ∀ x, (Z (j+1)).force t x =
          forceTrace g Q ((Z j).u t) x) ∧
        ∀ t ∈ Icc 0 b, ∀ x, Tendsto (fun j => (Z j).u t x) atTop (𝓝 (Y.u t x)) := by
  obtain ⟨δ, hδ, q, hq', step⟩ := picard_step g hq hd A R
  refine ⟨δ, hδ, ?_⟩
  intro b hb f Y hj hR
  have h : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.trans hδ.2⟩
  let Z : ℕ → DrivenHeat g f b := Nat.rec (Y.redrive h 0 continuousOn_const)
    (fun _ z => Y.redrive h (z.update Q hq hd) (z.update_continuous hq hd))
  have hq0 := hq'.1
  have hh (j : ℕ) : JetBound g b (A + 1) (Z j).u ∧
      JetBound g b (q ^ j * R) ((Z j).u - Y.u) ∧
      ∀ t ∈ Icc 0 b, ‖((Z (j+1)).force - Y.force) t‖ ≤ q * (q ^ j * R) := by
    have hd' : q ^ j * R ∈ Icc 0 R :=
      ⟨by positivity, mul_le_of_le_one_left hr (pow_le_one₀ hq0 hq'.2.le)⟩
    induction j with
    | zero =>
      apply step b (Ioc_subset_Icc_self hb) h Y hj 0 continuousOn_const _ hd'
      intro t ht
      simpa using hR t ht
    | succ j ih =>
      apply step b (Ioc_subset_Icc_self hb) h Y hj _ ((Z j).update_continuous hq hd) _ hd'
      intro t ht
      rw [pow_succ', mul_assoc]
      exact (ih ⟨by positivity, mul_le_of_le_one_left hr
        (pow_le_one₀ hq0 hq'.2.le)⟩).2.2 t ht
  refine ⟨Z, fun j => (hh j).1, rfl, fun j t ht x => (Z j).update_eq hq hd ht x, ?_⟩
  intro t ht x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (show
    Tendsto (fun j : ℕ => q ^ j * R) atTop (𝓝 0) by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq'.2).mul_const R)
  intro j
  let v := smoothOrthoFrame g x 0 x
  have hv : g.inner x v v = 1 := by
    simpa [v] using smoothOrthoFrame_orthonormal_at_center g x 0 0
  have he := (hh j).2.1 t ht x v hv
  rw [Prod.norm_def, max_le_iff] at he
  exact he.1

end RicciFlow.HarmonicMaps

end

/-! # Measuring spatial derivatives at one scale -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U K : Set A} {W H : Set B} {k : ℕ} {D L S : ℝ} {u : A → B}

/-- Uniform bounds through order k, allowing a factor S per derivative.
Differentiability is required on an open neighborhood in our applications. -/
def ScaledJets (U K : Set A) (k : ℕ) (D S : ℝ) (u : A → B) : Prop :=
  ContDiffOn ℝ k u U ∧ ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j u x‖ ≤ D * S ^ j

theorem ScaledJets.enlarge (h : ScaledJets U K k D S u) (hd : D ≤ L) (hs : 0 ≤ S) :
    ScaledJets U K k L S u :=
  ⟨h.1, fun j hj x hx => (h.2 j hj x hx).trans (by gcongr)⟩

theorem ScaledJets.rescale (h : ScaledJets U K k D 1 u) (hd : 0 ≤ D) (hs : 1 ≤ S) :
    ScaledJets U K k D S u :=
  ⟨h.1, fun j hj x hx => (h.2 j hj x hx).trans (by gcongr)⟩

/-- Forget the scale by bounding each power by the last one. -/
theorem ScaledJets.unscale (h : ScaledJets U K k D S u) (hd : 0 ≤ D) (hs : 1 ≤ S) :
    ScaledJets U K k (D * S ^ k) 1 u := by
  refine ⟨h.1, fun j hj x hx => (h.2 j hj x hx).trans ?_⟩
  simp only [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hj) hd

/-- Each fixed smooth plot has a common bound for finitely many orders. -/
theorem scaled_jets_compact (ho : IsOpen U) (hc : IsCompact K) (hi : K ⊆ U)
    (hu : ContDiffOn ℝ ∞ u U) (k : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ScaledJets U K k D 1 u := by
  have h (j : ℕ) : ∃ D : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j u x‖ ≤ D := by
    have hh := hu.continuousOn_iteratedFDerivWithin (m := j) (by simp) ho.uniqueDiffOn
    exact hc.exists_bound_of_continuousOn ((hh.congr
      (iteratedFDerivWithin_of_isOpen j ho).symm).mono hi)
  choose D hD using h
  obtain ⟨L, hl⟩ := ((Set.finite_Iic k).image D).bddAbove
  refine ⟨max 1 L, le_max_left _ _, hu.of_le (by simp), fun j hj x hx => ?_⟩
  simp only [one_pow, mul_one]
  exact (hD j x hx).trans (le_max_of_le_right (hl (mem_image_of_mem D hj)))

end RicciFlow.HarmonicMaps

end

/-! # A chain rule estimate that retains the derivative scale -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U K : Set A} {W H : Set B} {k : ℕ} {D L S : ℝ} {u : A → B}

/-- A bounded smooth observation of a scaled jet retains its scale.
The bound for the outer function is used only linearly. -/
theorem ScaledJets.compose {p : B → C}
    (hp : ScaledJets W H k D 1 p) (hu : ScaledJets U K k L S u)
    (ho : IsOpen U) (hw : IsOpen W) (hi : K ⊆ U)
    (hm : MapsTo u U W) (hh : MapsTo u K H) (hd : 0 ≤ D) (hl : 1 ≤ L) (hs : 0 ≤ S) :
    ScaledJets U K k (k.factorial * D * L ^ k) S (p ∘ u) := by
  refine ⟨hp.1.comp hu.1 hm, ?_⟩
  intro j hj x hx
  have h₁ (i : ℕ) (h : i ≤ j) : ‖iteratedFDerivWithin ℝ i p W (u x)‖ ≤ D := by
    rw [iteratedFDerivWithin_of_isOpen i hw (hm (hi hx))]
    simpa using hp.2 i (h.trans hj) _ (hh hx)
  have h₂ (i : ℕ) (h : 1 ≤ i) (h' : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i u U x‖ ≤ (L * S) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i ho (hi hx), mul_pow]
    exact (hu.2 i (h'.trans hj) x hx).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hl (by omega)) (by positivity))
  rw [← iteratedFDerivWithin_of_isOpen j ho (hi hx)]
  have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  refine (norm_iteratedFDerivWithin_comp_le hp.1 hu.1 hj' hw.uniqueDiffOn
    ho.uniqueDiffOn hm (hi hx) h₁ h₂).trans ?_
  rw [mul_pow, ← mul_assoc]
  have hL : 0 ≤ L := by linarith
  gcongr

/-- Pair fields without changing either constant. -/
theorem ScaledJets.zip {v : A → C}
    (hu : ScaledJets U K k D S u) (hv : ScaledJets U K k D S v)
    (ho : IsOpen U) (hi : K ⊆ U) (hd : 0 ≤ D) (hs : 0 ≤ S) :
    ScaledJets U K k D S (fun x => (u x, v x)) := by
  let w := fun x => (u x, v x)
  have hw : ContDiffOn ℝ k w U := hu.1.prodMk hv.1
  refine ⟨hw, ?_⟩
  intro j hj x hx
  have hc := hw.contDiffAt (ho.mem_nhds (hi hx))
  have h : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  rw [Prod.norm_def]
  apply max_le
  · have he := (ContinuousLinearMap.fst ℝ B C).iteratedFDeriv_comp_left hc h
    have e : (iteratedFDeriv ℝ j w x m).1 = iteratedFDeriv ℝ j u x m :=
      congrArg (fun L => L m) he.symm
    rw [e]
    exact ((iteratedFDeriv ℝ j u x).le_opNorm m).trans
      (mul_le_mul_of_nonneg_right (hu.2 j hj x hx) (by positivity))
  · have he := (ContinuousLinearMap.snd ℝ B C).iteratedFDeriv_comp_left hc h
    have e : (iteratedFDeriv ℝ j w x m).2 = iteratedFDeriv ℝ j v x m :=
      congrArg (fun L => L m) he.symm
    rw [e]
    exact ((iteratedFDeriv ℝ j v x).le_opNorm m).trans
      (mul_le_mul_of_nonneg_right (hv.2 j hj x hx) (by positivity))

end RicciFlow.HarmonicMaps

end

/-! # A bound for smooth functions of the value and first derivative -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U K : Set A} {W H : Set B} {k : ℕ} {D L S : ℝ} {u : A → B}

/-- If the derivatives through order k are bounded and the last derivative
costs S^k, the same cost bounds the k-th derivatives of a smooth first-order
expression. Only one copy of the top order can enter a term. -/
theorem first_order_estimate [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (ho : IsOpen U) (hc : IsCompact K) (hi : K ⊆ U)
    {P : A × B × (A →L[ℝ] B) → C} (hp : ContDiffOn ℝ ∞ P (U ×ˢ univ))
    (hk : 1 ≤ k) (hd : 1 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ S : ℝ, 1 ≤ S → ∀ u : A → B,
      ScaledJets U K k D 1 u → ScaledJets U K (k+1) (S ^ k) 1 u →
      ScaledJets U K k (L * S ^ k) 1 (fun y => P (y, u y, fderiv ℝ u y)) := by
  let H := K ×ˢ Metric.closedBall (0 : B × (A →L[ℝ] B)) D
  have hh : H ⊆ U ×ˢ univ := fun _ h => ⟨hi h.1, mem_univ _⟩
  obtain ⟨C₀, hC, hP⟩ := scaled_jets_compact (ho.prod isOpen_univ)
    (hc.prod (isCompact_closedBall _ _)) hh hp k
  obtain ⟨I, hI, hf⟩ := scaled_jets_compact ho hc hi (contDiffOn_id (𝕜 := ℝ)) k
  let B₀ := max I D
  have hB : 1 ≤ B₀ := le_max_of_le_right hd
  have h0 : 0 ≤ B₀ := by linarith
  have hC₀ : 0 ≤ C₀ := by linarith
  refine ⟨k.factorial * C₀ * B₀ ^ k, by positivity, ?_⟩
  intro S hs u hu htop
  have hs₀ : 0 ≤ S := by linarith
  have hD : 0 ≤ D := by linarith
  have hj : ScaledJets U K k B₀ S (fderiv ℝ u) := by
    refine ⟨htop.1.fderiv_of_isOpen ho (by simp), ?_⟩
    intro j hj x hx
    rw [norm_iteratedFDeriv_fderiv]
    rcases hj.eq_or_lt with rfl | hj
    · have he := htop.2 (j+1) le_rfl x hx
      simp only [one_pow, mul_one] at he
      exact he.trans (le_mul_of_one_le_left (by positivity) hB)
    have he := hu.2 (j+1) hj x hx
    simp only [one_pow, mul_one] at he
    exact he.trans ((le_max_right I D).trans (le_mul_of_one_le_right h0 (one_le_pow₀ hs)))
  have hp' := ((hf.enlarge (le_max_left I D) zero_le_one).rescale h0 hs).zip
    (((hu.enlarge (le_max_right I D) zero_le_one).rescale h0 hs).zip hj ho hi h0 hs₀)
    ho hi h0 hs₀
  have hm : MapsTo (fun y => (id y, u y, fderiv ℝ u y)) K H := by
    intro x hx
    refine ⟨hx, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le
    · simpa [norm_iteratedFDeriv_zero] using hu.2 0 (Nat.zero_le _) x hx
    · simpa [norm_iteratedFDeriv_one] using hu.2 1 hk x hx
  exact (hP.compose hp' ho (ho.prod isOpen_univ) hi (fun _ h => ⟨h, mem_univ _⟩)
    hm hC₀ hB hs₀).unscale (by positivity) hs

end RicciFlow.HarmonicMaps

end

/-! # Use one neighborhood retraction to measure spatial derivatives -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

/-- An embedding with a smooth left inverse on an open neighborhood.
The estimates will be measured just on the compact image. -/
structure SourcePlot (E M A : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup A] [NormedSpace ℝ A] where
  embed : M → A
  read : A → M
  domain : Set A
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ embed
  opened : IsOpen domain
  inside : range embed ⊆ domain
  chart : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ read domain
  cancel : ∀ x, read (embed x) = x

variable (P : SourcePlot E M A)

/-- Spatial C^k control in this plot, including the zeroth order. -/
def SourcePlot.controls (k : ℕ) (D : ℝ) (u : M → B) : Prop :=
  ScaledJets P.domain (range P.embed) k D 1 (u ∘ P.read)

omit [FiniteDimensional ℝ A] [IsManifold 𝓘(ℝ, E) ∞ M] [NeZero (Module.finrank ℝ E)]
  [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
theorem SourcePlot.controls_mono {u : M → B} {L : ℝ} (h : P.controls k D u) (hd : D ≤ L) :
    P.controls k L u :=
  ScaledJets.enlarge h hd zero_le_one

/-- Bounds in the reference plot give bounds on any fixed compact subplot. -/
theorem SourcePlot.transfer {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U K : Set V} (ho : IsOpen U) (hc : IsCompact K) (hi : K ⊆ U)
    {a : V → M} (ha : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ a U) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 ≤ D → ∀ u : M → B, P.controls k D u →
      ScaledJets U K k (C * D) 1 (u ∘ a) := by
  have h := contMDiffOn_iff_contDiffOn.mp (P.smooth.comp_contMDiffOn ha)
  obtain ⟨L, hl, hL⟩ := scaled_jets_compact ho hc hi h k
  have h0 : 0 ≤ L := by linarith
  refine ⟨k.factorial * L ^ k, by positivity, ?_⟩
  intro D hd u hu
  have he : (u ∘ P.read) ∘ (P.embed ∘ a) = u ∘ a := by
    ext x
    simp [Function.comp_def, P.cancel]
  rw [← he, show (k.factorial : ℝ) * L ^ k * D = k.factorial * D * L ^ k by ring]
  exact ScaledJets.compose hu hL ho P.opened hi
    (fun _ _ => P.inside (mem_range_self _)) (fun _ _ => mem_range_self _) hd hl zero_le_one

end RicciFlow.HarmonicMaps

end

/-! # Write the trace as a smooth function of a Euclidean first jet -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

/-- Evaluate the trace using an independent value z and a trial linear map L.
Only the restriction of L to the embedded tangent space is used. -/
def SourcePlot.traceSymbol (Q : B → B → B) (p : A × B × (A →L[ℝ] B)) : B :=
  forceTrace g (fun _ => Q p.2.1) (p.2.2 ∘ P.embed) (P.read p.1)

omit [FiniteDimensional ℝ A] [CompactSpace M] [T2Space M] in
theorem SourcePlot.symbol_frame (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    (p : A × B × (A →L[ℝ] B)) (c : M)
    (h : P.read p.1 ∈ smoothOrthoFrameNeighborhood (I := 𝓘(ℝ, E)) c) :
    P.traceSymbol g Q p =
      ∑ i, Q p.2.1 (p.2.2 (pushVector (F := E) P.embed (P.read p.1)
        (smoothOrthoFrame g c i (P.read p.1)))) := by
  have he : ContDiff ℝ ∞ (Function.uncurry (fun _ : B => Q p.2.1)) :=
    hq.comp (contDiff_const.prodMk contDiff_snd)
  rw [traceSymbol, force_trace_frame g he (fun _ => hd p.2.1) _ _
    _ (smoothOrthoFrame_orthonormal g c h)]
  simp only [push_observe _ (P.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))]

omit [FiniteDimensional ℝ A] [CompactSpace M] in
theorem SourcePlot.symbol_smooth (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a) :
    ContDiffOn ℝ ∞ (P.traceSymbol g Q) (P.domain ×ˢ univ) := by
  intro p hp
  let c := P.read p.1
  have hs (i) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞
      (fun x => pushVector (F := E) P.embed x (smoothOrthoFrame g c i x)) :=
    (contMDiff_snd_tangentBundle_modelSpace A 𝓘(ℝ, A)).comp
      ((P.smooth.contMDiff_tangentMap (by simp)).comp (smoothOrthoFrame_smooth g c i))
  let T := fun q : A × B × (A →L[ℝ] B) =>
    ∑ i, Q q.2.1 (q.2.2 (pushVector (F := E) P.embed (P.read q.1)
      (smoothOrthoFrame g c i (P.read q.1))))
  have ht : ContDiffOn ℝ ∞ T (P.domain ×ˢ univ) := by
    apply ContDiffOn.sum
    intro i _
    have hw := contMDiffOn_iff_contDiffOn.mp ((hs i).comp_contMDiffOn P.chart)
    apply hq.comp_contDiffOn (f := fun q : A × B × (A →L[ℝ] B) =>
      (q.2.1, q.2.2 (pushVector (F := E) P.embed (P.read q.1)
        (smoothOrthoFrame g c i (P.read q.1)))))
    exact contDiffOn_snd.fst.prodMk (contDiffOn_snd.snd.clm_apply
      (hw.comp contDiffOn_fst (fun _ h => h.1)))
  apply (ht p hp).congr_of_eventuallyEq _ (P.symbol_frame g hq hd p c
    (mem_of_mem_nhds (smoothOrthoFrameNeighborhood_mem_nhds c)))
  have hc := P.chart.continuousOn.comp continuousOn_fst
    (show MapsTo Prod.fst (P.domain ×ˢ (univ : Set (B × (A →L[ℝ] B)))) P.domain
      from fun _ h => h.1)
  filter_upwards [(hc p hp) (smoothOrthoFrameNeighborhood_mem_nhds (I := 𝓘(ℝ, E)) c)]
    with q h
  exact P.symbol_frame g hq hd q c h

end RicciFlow.HarmonicMaps

end

/-! # The first-order bound for the intrinsic trace -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

omit [FiniteDimensional ℝ A] [CompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)] in
/-- Compute the true force by evaluating the first jet of the extension
at the embedded point. The identity only uses the tangent directions. -/
theorem SourcePlot.symbol_eq (u : M → B)
    (hu : ContDiffOn ℝ 1 (u ∘ P.read) P.domain) (x : M) :
    forceTrace g Q u x = P.traceSymbol g Q
      (P.embed x, (u ∘ P.read) (P.embed x), fderiv ℝ (u ∘ P.read) (P.embed x)) := by
  let L := fderiv ℝ (u ∘ P.read) (P.embed x)
  have h := (hu.contDiffAt (P.opened.mem_nhds (P.inside (mem_range_self x))))
  have ht := mfderiv_comp x (contMDiffAt_iff_contDiffAt.mpr h |>.mdifferentiableAt (by simp))
    (P.smooth.mdifferentiable (by simp) x)
  rw [show (u ∘ P.read) ∘ P.embed = u by ext; simp [Function.comp_def, P.cancel],
    mfderiv_eq_fderiv] at ht
  have he (v : TangentSpace 𝓘(ℝ, E) x) :
      pushVector (F := E) u x v = pushVector (F := E) (L ∘ P.embed) x v := by
    rw [← push_observe L (P.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))]
    exact congrArg (fun d : E →L[ℝ] B => d v) ht
  change forceTrace g Q u x = forceTrace g (fun _ => Q (u (P.read (P.embed x))))
    (L ∘ P.embed) (P.read (P.embed x))
  rw [P.cancel]
  simp only [forceTrace, Function.uncurry, jetPair, he]

variable [FiniteDimensional ℝ B]

/-- The estimate used for one Picard update. The constant is chosen before
the profile or the derivative scale, with no dependence on a time path. -/
theorem SourcePlot.force_estimate (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    (hk : 1 ≤ k) (hd' : 1 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ S : ℝ, 1 ≤ S → ∀ u : M → B,
      P.controls k D u → P.controls (k+1) (S ^ k) u →
      P.controls k (L * S ^ k) (forceTrace g Q u) := by
  have hc := isCompact_range P.smooth.continuous
  obtain ⟨C, hC, hp⟩ := first_order_estimate P.opened hc P.inside
    (P.symbol_smooth g hq hd) hk hd'
  have hh := contMDiffOn_iff_contDiffOn.mp (P.smooth.comp_contMDiffOn P.chart)
  obtain ⟨B₀, hB, he⟩ := scaled_jets_compact P.opened hc P.inside hh k
  have h0 : 0 ≤ B₀ := by linarith
  refine ⟨k.factorial * C * B₀ ^ k, by positivity, ?_⟩
  intro S hs u hu hv
  have hs₀ : 0 ≤ S := by linarith
  have ht : ContDiffOn ℝ 1 (u ∘ P.read) P.domain :=
    hu.1.of_le (by exact_mod_cast hk)
  have hj := hp S hs _ hu hv
  have h := hj.compose he P.opened P.opened P.inside
    (fun _ _ => P.inside (mem_range_self _)) (fun _ _ => mem_range_self _) (by positivity)
    hB zero_le_one
  rw [show (k.factorial : ℝ) * C * B₀ ^ k * S ^ k =
    k.factorial * (C * S ^ k) * B₀ ^ k by ring]
  unfold controls
  rw [show forceTrace g Q u ∘ P.read = (fun y => P.traceSymbol g Q
    (y, (u ∘ P.read) y, fderiv ℝ (u ∘ P.read) y)) ∘ (P.embed ∘ P.read)
    from funext fun x => P.symbol_eq g u ht (P.read x)]
  exact h

end RicciFlow.HarmonicMaps

end

/-! # Passing spatial derivatives under a square-root majorant -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U K : Set A} {W H : Set B} {k : ℕ} {D L S : ℝ} {u : A → B}

variable [FiniteDimensional ℝ A] {T : ℝ} {w : ℝ → A → B}

omit [FiniteDimensional ℝ A] in
/-- The same bounds control the spatial differential one order lower. -/
theorem ScaledJets.differential (ho : IsOpen U) (h : ScaledJets U K (k + 1) D 1 u) :
    ScaledJets U K k D 1 (fderiv ℝ u) := by
  refine ⟨h.1.fderiv_of_isOpen ho (by simp), ?_⟩
  intro j hj x hx
  simpa only [norm_iteratedFDeriv_fderiv, one_pow, mul_one] using
    h.2 (j + 1) (by omega) x hx

omit [FiniteDimensional ℝ A] in
/-- The integrand at a fixed point is measurable in time, even though
continuity at time zero is not assumed. -/
theorem SpatialJet.time_slice (h : SpatialJet T U 0 w k) {x : A} (hx : x ∈ U) :
    AEStronglyMeasurable (fun s => w s x) (volume.restrict (Ioo 0 T)) := by
  have hc : ContinuousOn (fun s => w s x) (Ioo 0 T) :=
    h.field.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ h => ⟨h, hx⟩)
  exact hc.aestronglyMeasurable measurableSet_Ioo

/-- Differentiate the actual integral under the local majorant. -/
theorem integral_jet_derivative (ho : IsOpen U) (ht : 0 ≤ T)
    (h : SpatialJet T U 0 w (k + 1))
    (hb : ∀ K : Set A, IsCompact K → K ⊆ U → ∃ D : ℝ, ∀ s ∈ Ioo 0 T,
      ScaledJets U K (k + 1) (D / Real.sqrt s) 1 (w s))
    {x : A} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ s in Ioo 0 T, w s y)
      (∫ s in Ioo 0 T, fderiv ℝ (w s) x) x := by
  obtain ⟨K, hk, hK, hi⟩ := exists_compact_subset ho hx
  obtain ⟨D, hD⟩ := hb K hk hi
  have hv (s) (hs : s ∈ Ioo 0 T) : ‖w s x‖ ≤ D / Real.sqrt s := by
    simpa [norm_iteratedFDeriv_zero] using
      (hD s hs).2 0 (Nat.zero_le _) x (interior_subset hK)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => w s y) (F' := fun y s => fderiv ℝ (w s) y)
    (mem_interior_iff_mem_nhds.mp hK) ?_ (integral_sqrt_bound ht (h.time_slice hx) hv).1
    (h.2.2.time_slice hx) ?_ (inv_sqrt_integrable ht D) ?_
  · filter_upwards [mem_interior_iff_mem_nhds.mp hK] with y hy
    exact h.time_slice (hi hy)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    intro y hy
    simpa [norm_iteratedFDeriv_one] using (hD s hs).2 1 (by omega) y hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact fun y hy => (h.2.1 s hs y (hi hy)).hasFDerivAt

end RicciFlow.HarmonicMaps

end

/-! # The full spatial estimate for an integrable time singularity -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U K : Set A} {W H : Set B} {k : ℕ} {D L S : ℝ} {u : A → B}

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {T : ℝ} {w : ℝ → A → B}

/-- The bound on the requested set K uses precisely its own constant.
The other compact sets supply neighborhoods for differentiation. -/
theorem integral_scaled_jets (ho : IsOpen U) (ht : 0 ≤ T)
    (h : SpatialJet T U 0 w k)
    (hb : ∀ K : Set A, IsCompact K → K ⊆ U → ∃ D : ℝ, ∀ s ∈ Ioo 0 T,
      ScaledJets U K k (D / Real.sqrt s) 1 (w s))
    (hi : K ⊆ U) (hL : ∀ s ∈ Ioo 0 T, ScaledJets U K k (L / Real.sqrt s) 1 (w s)) :
    ScaledJets U K k (2 * L * Real.sqrt T) 1 (fun y => ∫ s in Ioo 0 T, w s y) := by
  have hv (x) (hx : x ∈ K) :
      ‖∫ s in Ioo 0 T, w s x‖ ≤ 2 * L * Real.sqrt T :=
    (integral_sqrt_bound ht (h.time_slice (hi hx)) fun s hs => by
      simpa [norm_iteratedFDeriv_zero] using (hL s hs).2 0 (Nat.zero_le _) x hx).2
  induction k generalizing B with
  | zero =>
    refine ⟨?_, fun j hj x hx => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      intro x hx
      obtain ⟨J, hj, hJ, hu⟩ := exists_compact_subset ho hx
      obtain ⟨D, hd⟩ := hb J hj hu
      have hs := h.field.continuousOn
      have hc : ContinuousOn (fun y => ∫ s in Ioo 0 T, w s y) J := by
        apply continuous_moving_integral (τ := fun _ => T) (F := fun y s => w s y)
          continuousOn_const (fun _ _ => le_rfl) (inv_sqrt_integrable ht D)
        · intro s hh
          have he := (hd s hh).2 0 le_rfl x (interior_subset hJ)
          simpa using (norm_nonneg _).trans he
        · exact fun y hy => hs.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun _ h' => ⟨h', hu hy⟩)
        · intro y hy s hh
          simpa [norm_iteratedFDeriv_zero] using (hd s hh).2 0 le_rfl y hy
        · exact fun _ h' => hs.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun _ h'' => ⟨h', hu h''.1⟩)
      exact (hc.continuousAt (mem_interior_iff_mem_nhds.mp hJ)).continuousWithinAt
    · rw [show j = 0 by omega]
      simpa [norm_iteratedFDeriv_zero] using hv x hx
  | succ k ih =>
    let d := fun s => fderiv ℝ (w s)
    have hd (s) (hs : s ∈ Ioo 0 T) : ScaledJets U K k (L / Real.sqrt s) 1 (d s) :=
      (hL s hs).differential ho
    have hx (x) (hx : x ∈ K) :
        ‖∫ s in Ioo 0 T, d s x‖ ≤ 2 * L * Real.sqrt T :=
      (integral_sqrt_bound ht (h.2.2.time_slice (hi hx)) fun s hs => by
        simpa [norm_iteratedFDeriv_zero] using (hd s hs).2 0 (Nat.zero_le _) x hx).2
    have hI := ih (w := d) h.2.2 (by
      intro J hj hu
      obtain ⟨D, hD⟩ := hb J hj hu
      exact ⟨D, fun _ h' => (hD _ h').differential ho⟩) hd hx
    have he := fun x (h' : x ∈ U) => integral_jet_derivative ho ht h hb h'
    have eq : EqOn (fderiv ℝ (fun y => ∫ s in Ioo 0 T, w s y))
        (fun y => ∫ s in Ioo 0 T, d s y) U := fun x hx => (he x hx).fderiv
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
      exact ⟨fun x hx => (he x hx).differentiableAt.differentiableWithinAt,
        by simp, hI.1.congr eq⟩
    intro j hj x h'
    cases j with
    | zero => simpa [norm_iteratedFDeriv_zero] using hv x h'
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv,
        ← iteratedFDerivWithin_of_isOpen j ho (hi h'), iteratedFDerivWithin_congr eq (hi h') j,
        iteratedFDerivWithin_of_isOpen j ho (hi h')]
      simpa using hI.2 j (by omega) x h'

end RicciFlow.HarmonicMaps

end

/-! # Which scalar estimate is still needed? -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

/-- The remaining estimate is for ordinary, homogeneous scalar heat.
Only the single new derivative at each positive order is requested. -/
def SourcePlot.HigherHeatGain : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ D : ℝ, 0 ≤ D → ∀ f : C(M, ℝ),
    P.controls k D f → ∀ y ∈ range P.embed,
    ‖iteratedFDeriv ℝ (k + 1) (heatAverage g t f ∘ P.read) y‖ ≤ C * D / Real.sqrt t

omit [FiniteDimensional ℝ A] [IsManifold 𝓘(ℝ, E) ∞ M] [NeZero (Module.finrank ℝ E)]
  [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
theorem SourcePlot.lower_order {u : M → B} (h : P.controls (k + 1) D u) :
    P.controls k D u :=
  ⟨h.1.of_le (by simp), fun j hj => h.2 j (by omega)⟩

omit [FiniteDimensional ℝ A] [NeZero (Module.finrank ℝ E)]
    [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem SourcePlot.value_norm (f : C(M, ℝ)) (hd : 0 ≤ D) (h : P.controls k D f) :
    ‖f‖ ≤ D := by
  rw [ContinuousMap.norm_le _ hd]
  intro x
  simpa [Function.comp_def, norm_iteratedFDeriv_zero, P.cancel] using
    h.2 0 (Nat.zero_le _) (P.embed x) (mem_range_self x)

/-- Add the already proved zeroth and first orders by heat contraction
and the scalar gradient estimate. -/
theorem SourcePlot.heat_one :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ f : C(M, ℝ),
      P.controls 1 (C * ‖f‖ / Real.sqrt t) (heatAverage g t f) := by
  obtain ⟨C, hc, hC⟩ := heat_plot_gain g P.opened P.chart
    (isCompact_range P.smooth.continuous) P.inside
  refine ⟨max C 1, by positivity, ?_⟩
  intro t ht f
  have ht₀ := ht.1
  refine ⟨fun y hy => ((heat_plot_smooth g P.opened P.chart hy ht.1 f.continuous).of_le
    (by simp)).contDiffWithinAt, ?_⟩
  intro j hj y hy
  simp only [one_pow, mul_one]
  interval_cases j
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h : 0 < Real.sqrt t := by positivity
    refine (heat_average_bound g ht.1 (f := f) (fun x => f.norm_coe_le_norm x) _).trans ?_
    rw [le_div_iff₀ h, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_one.mpr ht.2).trans (le_max_right _ _)) (norm_nonneg _)
  rw [norm_iteratedFDeriv_one]
  exact (hC t ht f y hy).trans (by gcongr; exact le_max_left _ _)

end RicciFlow.HarmonicMaps

end

/-! # One derivative at a time for the scalar heat operator -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

/-- One scalar constant controls every derivative through k+1. -/
theorem SourcePlot.heat_gain (reg : P.HigherHeatGain g) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ D : ℝ, 0 ≤ D → ∀ f : C(M, ℝ),
      P.controls k D f → P.controls (k + 1) (C * D / Real.sqrt t) (heatAverage g t f) := by
  induction k with
  | zero =>
    obtain ⟨C, hc, hC⟩ := P.heat_one g
    refine ⟨C, hc, fun t ht D hd f hf => P.controls_mono (hC t ht f) ?_⟩
    gcongr
    exact P.value_norm f hd hf
  | succ k ih =>
    obtain ⟨C, hc, hC⟩ := ih
    obtain ⟨L, hl, hL⟩ := reg (k + 1) (by omega)
    refine ⟨max C L, by positivity, ?_⟩
    intro t ht D hd f hf
    refine ⟨fun y hy => ((heat_plot_smooth g P.opened P.chart hy ht.1 f.continuous).of_le
      (by simp)).contDiffWithinAt, ?_⟩
    intro j hj y hy
    simp only [one_pow, mul_one]
    rcases hj.eq_or_lt with rfl | hj
    · exact (hL t ht D hd f hf y hy).trans (by gcongr; exact le_max_right _ _)
    have hh := (hC t ht D hd f (P.lower_order hf)).2 j (by omega) y hy
    simp only [one_pow, mul_one] at hh
    exact hh.trans (by gcongr; exact le_max_left _ _)

/-- Uniform smoothing away from elapsed time zero, with no derivatives
of the input. The semigroup splits off one half-step per order. -/
theorem SourcePlot.heat_after (reg : P.HigherHeatGain g) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a 1, ∀ f : C(M, ℝ),
      P.controls k (C * ‖f‖) (heatAverage g t f) := by
  induction k generalizing a with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intro t ht f
    have hp := ha.trans_le ht.1
    refine ⟨fun y hy => ((heat_plot_smooth g P.opened P.chart hy hp f.continuous).of_le
      (by simp)).contDiffWithinAt, ?_⟩
    intro j hj y _
    rw [show j = 0 by omega, norm_iteratedFDeriv_zero, Real.norm_eq_abs, one_mul,
      pow_zero, mul_one]
    exact heat_average_bound g hp (f := f) (fun x => f.norm_coe_le_norm x) _
  | succ k ih =>
    obtain ⟨C, hc, hC⟩ := ih (half_pos ha)
    obtain ⟨L, hl, hL⟩ := P.heat_gain g reg k
    refine ⟨L * C / Real.sqrt (a / 2), by positivity, ?_⟩
    intro t ht f
    have h0 : 0 < t / 2 := half_pos (ha.trans_le ht.1)
    have h1 : t / 2 ≤ 1 := by linarith [ht.2]
    let u : C(M, ℝ) := ⟨heatAverage g (t / 2) f, (heat_average_smooth g h0 f.continuous).continuous⟩
    have hu := hC (t / 2) ⟨by linarith [ht.1], h1⟩ f
    have he := hL (t / 2) ⟨h0, h1⟩ _ (mul_nonneg hc (norm_nonneg _)) u hu
    change P.controls (k + 1) _ (heatAverage g (t / 2) (heatAverage g (t / 2) f)) at he
    rw [heat_average_add_time g h0 h0 f.continuous, add_halves] at he
    apply P.controls_mono he
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.sqrt_le_sqrt (by linarith [ht.1]))

end RicciFlow.HarmonicMaps

end

/-! # Spatial jets of heat with moving continuous input -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

variable {T : ℝ} {F : ℝ → C(M, ℝ)}

/-- The input need only vary continuously in the uniform norm. Away
from zero heat time, compactness gives continuity of every spatial derivative. -/
theorem SourcePlot.heated_jets (reg : P.HigherHeatGain g) (ht : T ≤ 1)
    (hf : ContinuousOn F (Ioo 0 T)) (hd : 0 ≤ D) (hD : ∀ s ∈ Ioo 0 T, ‖F s‖ ≤ D)
    (n : ℕ) :
    SpatialJet T P.domain 0 (fun s => heatAverage g s (F s) ∘ P.read) n := by
  apply continuous_spatial_jets P.opened
  · intro s hs y hy
    exact (heat_plot_smooth g P.opened P.chart hy hs.1 (F s).continuous).contDiffWithinAt
  · exact heat_average_continuous g continuousOn_fst (fun _ h => h.1.1)
      (hf.comp continuousOn_fst (fun _ h => h.1))
      (P.chart.continuousOn.comp continuousOn_snd (fun _ h => h.2))
  intro t ht'
  have hp := ht'.1
  refine ⟨Ioo (t / 2) T, Ioo_mem_nhds (by linarith) ht'.2,
    Ioo_subset_Ioo_left (by linarith), ?_⟩
  intro k K hk hi
  obtain ⟨C, hc, hC⟩ := P.heat_after g reg k (half_pos hp)
  obtain ⟨L, hl, hL⟩ := P.transfer (B := ℝ) P.opened hk hi P.chart k
  refine ⟨L * (C * D), ?_⟩
  intro s hs y hy
  have hu := hC s ⟨hs.1.le, hs.2.le.trans ht⟩ (F s)
  have hv := P.controls_mono hu (mul_le_mul_of_nonneg_left
    (hD s ⟨by linarith [hs.1], hs.2⟩) hc)
  simpa using (hL (C * D) (by positivity) _ hv).2 k le_rfl y hy

/-- The higher estimate for scalar Duhamel integrals follows from
homogeneous heat. All scales and times are uniform in the input. -/
theorem SourcePlot.response_gain (reg : P.HigherHeatGain g) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Ioc (0 : ℝ) 1, ∀ D : ℝ, 0 ≤ D →
      ∀ F : ℝ → C(M, ℝ), ContinuousOn F (Ioo 0 T) →
      (∀ s ∈ Ioo 0 T, P.controls k D (F s)) →
      P.controls (k + 1) (C * D * Real.sqrt T) (heatResponse g F T) := by
  obtain ⟨C, hc, hC⟩ := P.heat_gain g reg k
  refine ⟨2 * C, by positivity, ?_⟩
  intro T ht D hd F hf hD
  have hv (s) (hs : s ∈ Ioo 0 T) := hD (T - s) (show T - s ∈ Ioo 0 T from
    ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩)
  have hj := P.heated_jets g reg ht.2 (forcing_delay hf le_rfl) hd
    (fun s h => P.value_norm _ hd (hv s h)) (k + 1)
  have he (s) (hs : s ∈ Ioo 0 T) :=
    hC s (show s ∈ Ioc (0 : ℝ) 1 from ⟨hs.1, hs.2.le.trans ht.2⟩) D hd _ (hv s hs)
  rw [mul_assoc 2 C D]
  refine integral_scaled_jets P.opened ht.1.le hj ?_ P.inside he
  intro K hk hi
  obtain ⟨L, hl, hL⟩ := P.transfer (B := ℝ) P.opened hk hi P.chart (k + 1)
  refine ⟨L * (C * D), ?_⟩
  intro s hs
  rw [mul_div_assoc]
  exact hL _ (by positivity) _ (he s hs)

end RicciFlow.HarmonicMaps

end

/-! # Passing between coordinates and vector estimates -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

variable {n : ℕ}

/-- Add estimates at each order on the original compact set. -/
theorem SourcePlot.sum_control {u v : M → B} {L : ℝ}
    (hu : P.controls k D u) (hv : P.controls k L v) :
    P.controls k (D + L) (u + v) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  intro j hj x hx
  have hm := P.opened.mem_nhds (P.inside hx)
  have h : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j ((u ∘ P.read) + (v ∘ P.read)) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hu.1.contDiffAt hm).of_le h)
    ((hv.1.contDiffAt hm).of_le h), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hu.2 j hj x hx) (hv.2 j hj x hx))

theorem SourcePlot.component_control {u : M → EuclideanSpace ℝ (Fin n)}
    (hu : P.controls k D u) (i : Fin n) :
    P.controls k D (fun x => u x i) := by
  let L := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  refine ⟨L.contDiff.comp_contDiffOn hu.1, ?_⟩
  intro j hj x hx
  have hm := P.opened.mem_nhds (P.inside hx)
  have h : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (L ∘ (u ∘ P.read)) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left (hu.1.contDiffAt hm) h]
  apply le_trans _ (hu.2 j hj x hx)
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro m
  exact (PiLp.norm_apply_le (iteratedFDeriv ℝ j (u ∘ P.read) x m) i).trans
    ((iteratedFDeriv ℝ j (u ∘ P.read) x).le_opNorm m)

theorem SourcePlot.vector_control {u : M → EuclideanSpace ℝ (Fin n)}
    (hd : 0 ≤ D) (hu : ∀ i, P.controls k D (fun x => u x i)) :
    P.controls k (Real.sqrt n * D) u := by
  have hc : ContDiffOn ℝ k (u ∘ P.read) P.domain :=
    (contDiffOn_piLp 2).mpr (fun i => (hu i).1)
  refine ⟨hc, ?_⟩
  intro j hj x hx
  have hm := P.opened.mem_nhds (P.inside hx)
  have h : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  simp only [one_pow, mul_one]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  rw [mul_assoc]
  apply norm_components (by positivity)
  intro i
  let L := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have e := L.iteratedFDeriv_comp_left (hc.contDiffAt hm) h
  have eq : iteratedFDeriv ℝ j (L ∘ (u ∘ P.read)) x m =
      iteratedFDeriv ℝ j (u ∘ P.read) x m i := congrArg (fun d => d m) e
  rw [← eq]
  exact ((iteratedFDeriv ℝ j (L ∘ (u ∘ P.read)) x).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right (by simpa [L, Function.comp_def] using (hu i).2 j hj x hx)
      (by positivity))

end RicciFlow.HarmonicMaps

end

/-! # The one-order estimate on a later time window -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

/-- Apply the two scalar estimates to any final subinterval.
No information about the source outside that subinterval enters the bound. -/
theorem SourcePlot.driven_gain (reg : P.HigherHeatGain g) (k n : ℕ) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
    ∀ {b : ℝ} {f : C(M, EuclideanSpace ℝ (Fin n))} (Z : DrivenHeat g f b)
      (a t : ℝ), 0 ≤ a → t ∈ Ioc (0 : ℝ) 1 → t + a ≤ b →
      ∀ D R : ℝ, 0 ≤ D → 0 ≤ R → P.controls k D (Z.u a) →
      (∀ s ∈ Ioo a (t + a), P.controls k R (Z.force s)) →
      P.controls (k + 1) (C * D / Real.sqrt t + L * R * Real.sqrt t) (Z.u (t + a)) := by
  obtain ⟨C, hc, hC⟩ := P.heat_gain g reg k
  obtain ⟨L, hl, hL⟩ := P.response_gain g reg k
  refine ⟨Real.sqrt n * C, Real.sqrt n * L, by positivity, by positivity, ?_⟩
  intro b f Z a t ha ht hb D R hd hr hu hv
  rw [show Real.sqrt n * C * D / Real.sqrt t + Real.sqrt n * L * R * Real.sqrt t =
    Real.sqrt n * (C * D / Real.sqrt t + L * R * Real.sqrt t) by ring]
  apply P.vector_control (by positivity)
  intro i
  let l := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  let u : C(M, ℝ) := ⟨fun x => Z.u a x i, l.continuous.comp
    (Z.spatial.slices _ ⟨ha, by linarith [ht.1]⟩).continuous⟩
  let F := fun s => forceComponent Z.force i (s + a)
  have hm : MapsTo (fun s => s + a) (Ioo 0 t) (Ioo 0 b) :=
    fun s h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hf : ContinuousOn F (Ioo 0 t) :=
    (force_component_continuous (Z.continuous.mono Ioo_subset_Icc_self) i).comp
      (continuous_id.add continuous_const).continuousOn hm
  have h₁ := hC t ht D hd u (P.component_control hu i)
  have h₂ := hL t ht R hr F hf (fun s h => P.component_control
    (hv (s + a) ⟨by linarith [h.1], by linarith [h.2]⟩) i)
  rw [show (fun x => Z.u (t + a) x i) = heatAverage g t u + heatResponse g F t from
    funext fun x => Z.restart ha ht.1 hb x i]
  exact P.sum_control h₁ h₂

end RicciFlow.HarmonicMaps

end

/-! # An elementary half-interval estimate -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B C V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U K : Set A} {W H : Set B} {k : ℕ} {D L S : ℝ} {u : A → B}

/-- Work with the weight h⁻ᵏ. On the last half interval the preceding
iterate has already waited h/2. The small factor √(h/2) absorbs both costs. -/
theorem half_step_time {k : ℕ} (hk : 1 ≤ k) (C D L R : ℝ)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hl : 0 ≤ L) (hr : 0 ≤ R) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ h ∈ Ioc 0 δ,
      C * D / Real.sqrt (h / 2) + L * (R * (1 / (h / 2)) ^ k) * Real.sqrt (h / 2) ≤
        (1 / h) ^ k := by
  let A := 2 * C * D + L * R * 2 ^ k
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨δ, hδ, he, _⟩ := small_force_time 1 0 A
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  have hp := hh.1
  have ht := hh.2.trans hδ.2
  let r := Real.sqrt (h / 2)
  have hr' : 0 < r := Real.sqrt_pos.mpr (half_pos hp)
  have hs : r ^ 2 = h / 2 := Real.sq_sqrt (half_pos hp).le
  have hm : r * A ≤ 1 := by
    rw [one_mul] at he
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show h / 2 ≤ δ by
      linarith [hh.2])) ha).trans he
  have h1 : 1 ≤ 1 / h := (one_le_div hp).mpr ht
  have heq : C * D / r = 2 * C * D * r * (1 / h) := by
    field_simp
    nlinarith [congrArg (fun t : ℝ => C * D * t) hs]
  calc
    _ = 2 * C * D * r * (1 / h) + L * (R * ((2 * (1 / h)) ^ k)) * r := by
      rw [show 1 / (h / 2) = 2 * (1 / h) by ring]
      exact congrArg (· + L * (R * ((2 * (1 / h)) ^ k)) * r) heq
    _ ≤ 2 * C * D * r * (1 / h) ^ k + L * (R * ((2 * (1 / h)) ^ k)) * r :=
      add_le_add_left (mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (by omega))
        (by positivity)) _
    _ = (r * A) * (1 / h) ^ k := by unfold A; rw [mul_pow]; ring
    _ ≤ (1 / h) ^ k := mul_le_of_le_one_left (by positivity) hm

end RicciFlow.HarmonicMaps

end

/-! # Start the derivative induction with the uniform first jet -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

variable {n : ℕ} {b : ℝ} {f : C(M, EuclideanSpace ℝ (Fin n))}

/-- Every driven path in the given first-jet ball obeys a common
first-order bound in the reference plot. -/
theorem SourcePlot.driven_one (D : ℝ) (hd : 0 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f : C(M, EuclideanSpace ℝ (Fin n))} {b : ℝ}
      (Z : DrivenHeat g f b), JetBound g b D Z.u → ∀ t ∈ Icc 0 b, P.controls 1 B (Z.u t) := by
  obtain ⟨L, hl, hL⟩ := plot_speed_bound g P.opened P.chart
    (isCompact_range P.smooth.continuous) P.inside
  refine ⟨max 1 (max D (L * D)), le_max_left _ _, ?_⟩
  intro f b Z hj t ht
  have hu := Z.spatial.slices _ ht
  have ha := P.chart.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  refine ⟨by simpa using contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn ha), ?_⟩
  intro j hj' y hy
  simp only [one_pow, mul_one]
  apply le_max_of_le_right
  interval_cases j
  · apply le_max_of_le_left
    rw [norm_iteratedFDeriv_zero]
    let v := smoothOrthoFrame g (P.read y) 0 (P.read y)
    have hv : g.inner (P.read y) v v = 1 := by
      simpa [v] using smoothOrthoFrame_orthonormal_at_center g (P.read y) 0 0
    have h := hj t ht _ v hv
    rw [Prod.norm_def, max_le_iff] at h
    exact h.1
  apply le_max_of_le_right
  rw [norm_iteratedFDeriv_one]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  have h := mfderiv_comp y (hu.mdifferentiable (by simp) (P.read y))
    ((ha.contMDiffAt (P.opened.mem_nhds (P.inside hy))).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  let v : TangentSpace 𝓘(ℝ, E) (P.read y) :=
    mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) P.read y w
  have he : fderiv ℝ (Z.u t ∘ P.read) y w =
      pushVector (F := E) (Z.u t) (P.read y) v :=
    congrArg (fun d : A →L[ℝ] EuclideanSpace ℝ (Fin n) => d w) h
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hL y hy w hw) hd)
  change ‖_‖ ≤ Real.sqrt (g.inner (P.read y) v v) * D
  generalize P.read y = x at v ⊢
  by_cases hv : v = 0
  · simp [hv]
  have hp := g.pos x v hv
  let s := Real.sqrt (g.inner x v v)
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hss : s ^ 2 = g.inner x v v := Real.sq_sqrt hp.le
  have hw : g.inner x (s⁻¹ • v) (s⁻¹ • v) = 1 := by
    rw [metric_smul2, ← hss]
    field_simp
  have h := hj t ht x _ hw
  rw [Prod.norm_def, max_le_iff] at h
  have hvd : ‖pushVector (F := E) (Z.u t) x (s⁻¹ • v)‖ ≤ D := h.2
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs] at hvd
  exact hvd

end RicciFlow.HarmonicMaps

end

/-! # One full spatial derivative, uniformly in the iteration -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ}

variable (P : SourcePlot E M A)

variable {n : ℕ} {b : ℝ} {Q : EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- At distance h from the left edge, test the last h/2 units of time.
This avoids any integration of a power singularity at that edge. -/
theorem SourcePlot.picard_gain (reg : P.HigherHeatGain g)
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a) (hk : 1 ≤ k) (hd' : 1 ≤ D) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ {b : ℝ} {f : C(M, EuclideanSpace ℝ (Fin n))}
      (Z : ℕ → DrivenHeat g f b), (Z 0).force = 0 →
      (∀ j t, t ∈ Icc 0 b → ∀ x, (Z (j + 1)).force t x =
        forceTrace g Q ((Z j).u t) x) →
      ∀ a : ℝ, 0 ≤ a → (∀ j t, t ∈ Icc a b → P.controls k D ((Z j).u t)) →
      ∀ j h, h ∈ Ioc 0 δ → ∀ t ∈ Icc (a + h) b,
        P.controls (k + 1) ((1 / h) ^ k) ((Z j).u t) := by
  obtain ⟨C, L, hc, hl, hlin⟩ := P.driven_gain g reg k n
  obtain ⟨R, hr, hforce⟩ := P.force_estimate g hq hd hk hd'
  have hd₀ : 0 ≤ D := by linarith
  obtain ⟨δ, hδ, small⟩ := half_step_time hk C D L R hc hd₀ hl hr
  refine ⟨δ, hδ, ?_⟩
  intro b f Z h₀ hn a ha low j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro h hh t ht
    have hp := hh.1
    have he : h / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hp, by linarith [hδ.2, hh.2]⟩
    have hm : t - h / 2 ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have eq : h / 2 + (t - h / 2) = t := by ring
    have hl' := hlin (Z j) (t - h / 2) (h / 2) (ha.trans hm.1) he (eq.le.trans ht.2)
      D (R * (1 / (h / 2)) ^ k) hd₀ (by positivity) (low j _ hm)
    apply P.controls_mono _ (small h hh)
    rw [eq] at hl'
    apply hl'
    intro s hs
    cases j with
    | zero =>
      rw [h₀]
      refine ⟨contDiffOn_const, ?_⟩
      intro j hj x hx
      change ‖iteratedFDeriv ℝ j (fun _ : A => (0 : EuclideanSpace ℝ (Fin n))) x‖ ≤ _
      simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      positivity
    | succ j =>
      have hi : s ∈ Icc (a + h / 2) b :=
        ⟨by linarith [ht.1, hs.1], hs.2.le.trans ht.2⟩
      have hz : s ∈ Icc a b := ⟨hm.1.trans hs.1.le, hi.2⟩
      rw [show ⇑((Z (j + 1)).force s) = forceTrace g Q ((Z j).u s) from
        funext (hn j s ⟨ha.trans hz.1, hi.2⟩)]
      exact hforce _ ((one_le_div he.1).mpr he.2) _ (low j s hz)
        (ih j (Nat.lt_succ_self _) _ ⟨he.1, by linarith [hh.2]⟩ s hi)

end RicciFlow.HarmonicMaps

end

/-! # All spatial orders on positive time strips -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ}

variable (P : SourcePlot E M A)

variable {n : ℕ} {b : ℝ} {Q : EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- The order and the waiting time are fixed before the initial map or
the iteration index. Higher orders may use successively shorter intervals. -/
theorem SourcePlot.picard_estimates (reg : P.HigherHeatGain g)
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a) (hd' : 0 ≤ D) (k : ℕ) :
    ∀ a : ℝ, 0 < a → ∃ L : ℝ, 1 ≤ L ∧ ∀ {b : ℝ} {f : C(M, EuclideanSpace ℝ (Fin n))}
      (Z : ℕ → DrivenHeat g f b), (Z 0).force = 0 →
      (∀ j t, t ∈ Icc 0 b → ∀ x, (Z (j + 1)).force t x =
        forceTrace g Q ((Z j).u t) x) →
      (∀ j, JetBound g b D (Z j).u) →
      ∀ j t, t ∈ Icc a b → P.controls (k + 1) L ((Z j).u t) := by
  induction k with
  | zero =>
    obtain ⟨B, hb, hB⟩ := P.driven_one (n := n) g D hd'
    refine fun a ha => ⟨B, hb, ?_⟩
    intro b f Z h₀ hn hj j t ht
    exact hB (Z j) (hj j) t ⟨ha.le.trans ht.1, ht.2⟩
  | succ k ih =>
    intro a ha
    obtain ⟨B, hb, hB⟩ := ih (a / 2) (half_pos ha)
    obtain ⟨δ, hδ, gain⟩ := P.picard_gain g reg hq hd (Nat.succ_pos k) hb
    let h := min (a / 2) δ
    have hp : h ∈ Ioc 0 δ := ⟨lt_min (half_pos ha) hδ.1, min_le_right _ _⟩
    have h1 : 1 ≤ 1 / h := (one_le_div hp.1).mpr (hp.2.trans hδ.2)
    refine ⟨(1 / h) ^ (k + 1), one_le_pow₀ h1, ?_⟩
    intro b f Z h₀ hn hj j t ht
    exact gain Z h₀ hn (a / 2) (half_pos ha).le (hB Z h₀ hn hj) j h hp t
      ⟨by linarith [ht.1, show h ≤ a / 2 from min_le_left _ _], ht.2⟩

end RicciFlow.HarmonicMaps

end

/-! # Passing compact spatial estimates to the pointwise limit -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

open DifferentialGeometry.CheegerGromovCompactness

variable [FiniteDimensional ℝ B]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [CompactSpace M] [FiniteDimensional ℝ E] in
/-- Bounds in a single plot, at all orders, pass to the limit with their
original constants. The limit is smooth as a map on the manifold. -/
theorem SourcePlot.smooth_limit {v : ℕ → M → B} {u : M → B}
    (h : ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ j, P.controls (k + 1) D (v j))
    (ht : ∀ x, Tendsto (fun j => v j x) atTop (𝓝 (u x))) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ u ∧
    ∀ k D, (∀ j, P.controls k D (v j)) → P.controls k D u := by
  let F := fun j => v j ∘ P.read
  let f := u ∘ P.read
  have hs (j) : ContDiffOn ℝ ∞ (F j) P.domain := by
    apply contDiffOn_infty.mpr
    intro k
    obtain ⟨D, _, hD⟩ := h k
    exact (P.lower_order (hD j)).1
  have hb (k : ℕ) (K) (hk : IsCompact K) (hi : K ⊆ P.domain) :
      ∃ C : ℝ, ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ k (F j) x‖ ≤ C := by
    obtain ⟨D, hd, hD⟩ := h k
    obtain ⟨C, _, hC⟩ := P.transfer (B := B) P.opened hk hi P.chart k
    refine ⟨C * D, ?_⟩
    intro j x hx
    simpa only [one_pow, mul_one] using (hC D hd _ (P.lower_order (hD j))).2 k le_rfl x hx
  have hv (y) (_ : y ∈ P.domain) : Tendsto (fun j => F j y) atTop (𝓝 (f y)) :=
    ht (P.read y)
  obtain ⟨σ, z, hσ, hz, hconv⟩ := exists_cInf_subseq_on P.opened F hs hb
  have he : EqOn f z P.domain := by
    intro y hy
    have h' := (tendstoUniformlyOn_of_cPConvergence
      (hconv {y} isCompact_singleton (singleton_subset_iff.mpr hy) 0)).tendsto_at
        (mem_singleton y)
    exact tendsto_nhds_unique ((hv y hy).comp hσ.tendsto_atTop) h'
  have hu := hz.congr he
  constructor
  · have h' := (contMDiffOn_iff_contDiffOn.mpr hu).comp P.smooth.contMDiffOn
      (show MapsTo P.embed univ P.domain from fun _ _ => P.inside (mem_range_self _))
    rw [contMDiffOn_univ, show f ∘ P.embed = u by ext; simp [f, Function.comp_def, P.cancel]]
      at h'
    exact h'
  intro k D hd
  refine ⟨hu.of_le (by simp), ?_⟩
  intro i hi x hx
  exact iteratedFDeriv_norm_le_of_pointwise_of_local_jet_bounds P.opened F f hs hu
    hb hv i (P.inside hx) (Eventually.of_forall (fun j => (hd j).2 i hi x hx))

end RicciFlow.HarmonicMaps

end

/-! # Bounds on the actual solution after any fixed positive wait -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ}

variable (P : SourcePlot E M A)

variable {n : ℕ} {b : ℝ} {Q : EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

variable [Nonempty M] {R : ℝ}

/-- Apply the iteration in equal windows ending at arbitrary observation
times. The initial map need only have the regularity in MildArc itself. -/
theorem SourcePlot.strip_control (reg : P.HigherHeatGain g) (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hd : ∀ z a, ∀ s : ℝ, Q z (s • a) = s ^ 2 • Q z a)
    (hd' : 0 ≤ D) (hr : 0 ≤ R) (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {b : ℝ}, ∀ {f : C(M, EuclideanSpace ℝ (Fin n))} (Y : MildArc g Q f b),
      JetBound g b D Y.u → (∀ t ∈ Icc 0 b, ‖Y.force t‖ ≤ R) →
      ∀ t ∈ Icc a b, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Y.u t) ∧
        P.controls k L (Y.u t) := by
  obtain ⟨δ, hδ, hp⟩ := picard_paths g hq hd D R hr
  let d := min δ a
  have hh : d ∈ Ioc 0 δ := ⟨lt_min hδ.1 ha, min_le_left _ _⟩
  have h1 : 0 ≤ D + 1 := by positivity
  obtain ⟨L, hl, hL⟩ := P.picard_estimates g reg hq hd h1 k d hh.1
  refine ⟨L, hl, ?_⟩
  intro b f Y hj hR t ht
  have hs : t - d ∈ Icc 0 b :=
    ⟨sub_nonneg.mpr ((min_le_right _ _).trans ht.1), by linarith [hh.1, ht.2]⟩
  have hb : d + (t - d) ≤ b := by linarith [ht.2]
  have hB := Y.window_bounds hs hb hj hR
  obtain ⟨Z, hZ, h₀, hn, he⟩ := hp _ hh (Y.window hs hb) hB.1 hB.2
  have hv (x) : Tendsto (fun j => (Z j).u d x) atTop (𝓝 (Y.u t x)) := by
    have h := he d ⟨hh.1.le, le_rfl⟩ x
    change Tendsto _ _ (𝓝 (Y.u (d + (t - d)) x)) at h
    rwa [add_sub_cancel] at h
  have hu := P.smooth_limit (v := fun j => (Z j).u d) (by
    intro l
    obtain ⟨C, hc, hC⟩ := P.picard_estimates g reg hq hd h1 l d hh.1
    exact ⟨C, by linarith, fun j => hC Z h₀ hn hZ j d ⟨le_rfl, le_rfl⟩⟩) hv
  exact ⟨hu.1, hu.2 k L (fun j => P.lower_order (hL Z h₀ hn hZ j d ⟨le_rfl, le_rfl⟩))⟩

end RicciFlow.HarmonicMaps

end

/-! # Recovering the snapshot from a scalar estimate -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- It suffices to have the higher homogeneous heat estimates in one
fixed spatial measurement on a nonempty source. -/
def ScalarHeatGain : Prop :=
  Nonempty M → ∃ (m : ℕ) (P : SourcePlot E M (EuclideanSpace ℝ (Fin m))),
    P.HigherHeatGain g

/-- Full family smoothing at quarter time from homogeneous scalar heat alone. -/
theorem snapshot_of_scalar (reg : ScalarHeatGain g) : SnapshotSmoothing g := by
  intro n Q hq hd _ b hb D R hD hr f _ Y hj hR
  cases isEmpty_or_nonempty M with
  | inl h =>
    refine ⟨fun _ x => isEmptyElim x, fun _ _ _ a => isEmptyElim (a 0)⟩
  | inr h =>
    obtain ⟨_, P, hp⟩ := reg h
    have ht : 0 < b / 2 / 2 := half_pos (half_pos hb.1)
    have hm : b / 2 / 2 ∈ Icc (b / 2 / 2) b := ⟨le_rfl, by linarith [hb.1]⟩
    constructor
    · obtain ⟨_, _, h⟩ := P.strip_control g hp hq hd hD hr _ ht 1
      exact fun j => (h (Y j) (hj j) (hR j) _ hm).1
    intro m U ho a hc k _ K hk hi
    obtain ⟨B, hB, h⟩ := P.strip_control g hp hq hd hD hr _ ht k
    obtain ⟨L, _, hL⟩ := P.transfer (B := EuclideanSpace ℝ (Fin n)) ho hk hi hc k
    refine ⟨L * B, ?_⟩
    intro j x hx
    have hv := (h (Y j) (hj j) (hR j) _ hm).2
    simpa only [one_pow, mul_one] using (hL B (by linarith) _ hv).2 k le_rfl x hx

end RicciFlow.HarmonicMaps

end

/-! # Smooth approximation in a finite number of spatial derivatives -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap Function
open scoped Topology ContDiff Convolution

namespace RicciFlow.HarmonicMaps

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

omit [CompleteSpace B] [MeasurableSpace A] [BorelSpace A] in
/-- Preserve the entire germ on the compact set before averaging. -/
theorem finite_order_extension {k : ℕ} {K U : Set A} (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U)
    {v : A → B} (hv : ContDiffOn ℝ k v U) :
    ∃ q : A → B, ContDiff ℝ k q ∧ HasCompactSupport q ∧ ∀ y ∈ K, q =ᶠ[𝓝 y] v := by
  obtain ⟨V, hV, hkv, hcl, hc⟩ := exists_open_between_and_isCompact_closure hk ho hs
  obtain ⟨W, hW, hkw, hclw, hcw⟩ := exists_open_between_and_isCompact_closure hk hV hkv
  obtain ⟨χ, hχ, _, hd, he⟩ := exists_contDiff_support_eq_eq_one_iff (n := k)
    hV hcw.isClosed hclw
  let q := fun y => χ y • v y
  have sub : tsupport q ⊆ closure V := by
    apply closure_mono
    rw [← hd]
    intro x hx
    exact fun hz => hx (by simp [q, show χ x = 0 from hz])
  refine ⟨q, contDiff_iff_contDiffAt.mpr fun y => ?_,
    hc.of_isClosed_subset (isClosed_tsupport _) sub, fun y hy => ?_⟩
  · by_cases hy : y ∈ closure V
    · exact hχ.contDiffAt.smul (hv.contDiffAt (ho.mem_nhds (hcl hy)))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@sub y) hy))
  · filter_upwards [hW.mem_nhds (hkw hy)] with z hz
    simp [q, (he z).mp (subset_closure hz)]

/-- Derivatives of a compactly supported function commute with convolution
through every available order. Here we keep just the norms needed for bounds. -/
theorem average_norm_limit {k : ℕ} {q : A → B}
    (hq : ContDiff ℝ k q) (hk : HasCompactSupport q) (φ : ℕ → ContDiffBump (0 : A))
    (ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0)) (x : A) :
    Tendsto (fun p : ℕ × A =>
      ‖iteratedFDeriv ℝ k ((φ p.1).normed volume ⋆[lsmul ℝ ℝ, volume] q) p.2‖)
      (atTop ×ˢ 𝓝 x) (𝓝 ‖iteratedFDeriv ℝ k q x‖) := by
  induction k generalizing B with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact (average_limit hq.continuous φ ht x).norm
  | succ k ih =>
    have hd (j) := average_derivative (hq.of_le (by simp : (1 : ℕ∞ω) ≤ ↑(k + 1)))
      hk (φ j)
    simp_rw [← norm_iteratedFDeriv_fderiv, hd]
    exact ih (hq.fderiv_right (by simp)) (hk.fderiv ℝ)

end RicciFlow.HarmonicMaps

end

/-! # Approximate rough data without losing the finite-order bound -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

open ContinuousLinearMap Function
open scoped Convolution

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [NeZero (Module.finrank ℝ E)]
    [T2Space M] [FiniteDimensional ℝ E] in
/-- Approximate a scalar input in the uniform norm with bounded smooth
inputs. The loss depends on the plot and order alone. -/
theorem SourcePlot.approximate (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ D : ℝ, 0 < D → ∀ f : C(M, ℝ), P.controls k D f →
      ∃ w : ℕ → C(M, ℝ), (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (w j)) ∧
        Tendsto w atTop (𝓝 f) ∧ ∀ j, P.controls k (L * D) (w j) := by
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  have hc := isCompact_range P.smooth.continuous
  have ha := contMDiffOn_iff_contDiffOn.mp (P.smooth.comp_contMDiffOn P.chart)
  obtain ⟨B₀, hb, hB⟩ := scaled_jets_compact P.opened hc P.inside ha k
  have hb₀ : 0 ≤ B₀ := by linarith
  refine ⟨k.factorial * 2 * B₀ ^ k, by positivity, ?_⟩
  intro D hd f hf
  obtain ⟨q, hq, hk, he⟩ := finite_order_extension hc P.opened P.inside hf.1
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let φ := fun n => (⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩ :
    ContDiffBump (0 : A))
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let v := fun j => (φ j).normed volume ⋆[lsmul ℝ ℝ, volume] q
  have hv (j) : ContDiff ℝ ∞ (v j) :=
    ((φ j).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (lsmul ℝ ℝ) (φ j).contDiff_normed hq.continuous.locallyIntegrable
  let w := fun j => (⟨v j ∘ P.embed, (hv j).continuous.comp P.smooth.continuous⟩ : C(M, ℝ))
  have hm (x) : Tendsto (fun p : ℕ × M => (p.1, P.embed p.2))
      (atTop ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (P.embed x)) :=
    tendsto_fst.prodMk ((P.smooth.continuous.tendsto x).comp tendsto_snd)
  have hw : Tendsto w atTop (𝓝 f) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    apply compact_uniform f.continuous
    intro x
    have h := (average_limit hq.continuous φ ht (P.embed x)).comp (hm x)
    rw [(he _ (mem_range_self x)).eq_of_nhds, Function.comp_apply, P.cancel] at h
    exact h
  have hF : ∀ᶠ j in atTop, ∀ i ∈ Iic k, ∀ x,
      ‖iteratedFDeriv ℝ i (v j) (P.embed x)‖ ≤ 2 * D := by
    apply (eventually_all_finite (Set.finite_Iic k)).mpr
    intro i hi
    apply uniform_eventually
    intro x
    have hi' : (i : ℕ∞ω) ≤ k := by exact_mod_cast (show i ≤ k from hi)
    have h := (average_norm_limit (k := i) (hq.of_le hi') hk φ ht (P.embed x)).comp (hm x)
    have eq := ((he _ (mem_range_self x)).iteratedFDeriv ℝ i).eq_of_nhds
    rw [eq] at h
    have hl := hf.2 i hi (P.embed x) (mem_range_self x)
    simp only [one_pow, mul_one] at hl
    exact (h.eventually (gt_mem_nhds (show ‖iteratedFDeriv ℝ i (f ∘ P.read) (P.embed x)‖
      < 2 * D by linarith))).mono (fun _ h' => le_of_lt h')
  obtain ⟨N, hN⟩ := eventually_atTop.1 hF
  refine ⟨fun j => w (j + N), fun j =>
    (contMDiff_iff_contDiff.mpr (hv _)).comp P.smooth, hw.comp (tendsto_add_atTop_nat N), ?_⟩
  intro j
  have hs : ScaledJets univ (range P.embed) k (2 * D) 1 (v (j + N)) := by
    refine ⟨(hv _).contDiffOn.of_le (by simp), ?_⟩
    rintro i hi _ ⟨x, rfl⟩
    simpa using hN (j + N) (by omega) i hi x
  rw [show (k.factorial : ℝ) * 2 * B₀ ^ k * D = k.factorial * (2 * D) * B₀ ^ k by ring]
  exact hs.compose hB P.opened isOpen_univ P.inside (fun _ _ => mem_univ _)
    (fun _ _ => mem_range_self _) (by positivity) hb zero_le_one

end RicciFlow.HarmonicMaps

end

/-! # Reducing the homogeneous heat estimate to smooth scalar inputs -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

open ContinuousLinearMap Function
open scoped Convolution

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

open DifferentialGeometry.CheegerGromovCompactness

/-- Restrict the one-derivative estimate to smooth scalar initial data. -/
def SourcePlot.SmoothHeatGain : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ D : ℝ, 0 ≤ D → ∀ f : C(M, ℝ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f → P.controls k D f → ∀ y ∈ range P.embed,
    ‖iteratedFDeriv ℝ (k + 1) (heatAverage g t f ∘ P.read) y‖ ≤ C * D / Real.sqrt t

/-- Repeated halving with smooth intermediate profiles gives estimates
of all orders at any one positive time for merely continuous data. -/
theorem SourcePlot.smooth_after (reg : P.SmoothHeatGain g) (k : ℕ)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C(M, ℝ),
      P.controls (k + 1) (C * ‖f‖) (heatAverage g t f) := by
  have ht₀ := ht.1
  induction k generalizing t with
  | zero =>
    obtain ⟨C, hc, hC⟩ := P.heat_one g
    refine ⟨C / Real.sqrt t, by positivity, ?_⟩
    intro f
    rw [div_mul_eq_mul_div]
    exact hC t ht f
  | succ k ih =>
    have hh := half_pos ht₀
    have ht' : t / 2 ∈ Ioc (0 : ℝ) 1 := ⟨hh, by linarith [ht.2]⟩
    obtain ⟨C, hc, hC⟩ := ih ht ht₀
    obtain ⟨B, hb, hB⟩ := ih ht' hh
    obtain ⟨L, hl, hL⟩ := reg (k + 1) (Nat.succ_pos k)
    refine ⟨max C (L * B / Real.sqrt (t / 2)), by positivity, ?_⟩
    intro f
    refine ⟨fun y hy => ((heat_plot_smooth g P.opened P.chart hy ht₀ f.continuous).of_le
      (by simp)).contDiffWithinAt, ?_⟩
    intro j hj y hy
    simp only [one_pow, mul_one]
    rcases hj.eq_or_lt with rfl | hj
    · have hu := heat_average_smooth g hh f.continuous
      let u : C(M, ℝ) := ⟨heatAverage g (t / 2) f, hu.continuous⟩
      have he := hL _ ht' _ (mul_nonneg hb (norm_nonneg _)) u hu (hB f) y hy
      change ‖iteratedFDeriv ℝ _ (heatAverage g (t / 2) (heatAverage g (t / 2) f) ∘ P.read) y‖ ≤ _
        at he
      rw [heat_average_add_time g hh hh f.continuous, add_halves, ← mul_assoc,
        ← div_mul_eq_mul_div] at he
      exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have he := (hC f).2 j (by omega) y hy
    simp only [one_pow, mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end RicciFlow.HarmonicMaps

end

/-! # Removing the smoothness requirement by approximation -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

open ContinuousLinearMap Function
open scoped Convolution

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Analysis.Parabolic.Harnack
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {k : ℕ} {D S : ℝ} {Q : B → B → B}

variable (P : SourcePlot E M A)

open DifferentialGeometry.CheegerGromovCompactness

/-- Only smooth profiles need to be tested in the homogeneous estimate.
Fix the positive heat time before passing to the limit. -/
theorem SourcePlot.higher_of_smooth (reg : P.SmoothHeatGain g) :
    P.HigherHeatGain g := by
  intro k hk
  obtain ⟨C, hc, hC⟩ := reg k hk
  obtain ⟨L, hl, hL⟩ := P.approximate k
  refine ⟨C * L, by positivity, ?_⟩
  intro t ht D hd f hf y hy
  rcases hd.eq_or_lt with h | h
  · have hz : heatAverage g t f ∘ P.read = fun _ => 0 := by
      ext x
      exact abs_nonpos_iff.mp ((heat_average_bound g ht.1 (f := f)
        (fun z => f.norm_coe_le_norm z) _).trans ((P.value_norm f hd hf).trans h.ge))
    rw [hz, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity
  obtain ⟨w, hw, hv, hb⟩ := hL D h f hf
  let u := fun i => heatAverage g t (w i) ∘ P.read
  let v := heatAverage g t f ∘ P.read
  have ht' := ht.1
  have hs (i) : ContDiffOn ℝ ∞ (u i) P.domain :=
    fun _ hx => (heat_plot_smooth g P.opened P.chart hx ht' (w i).continuous).contDiffWithinAt
  have hs' : ContDiffOn ℝ ∞ v P.domain :=
    fun _ hx => (heat_plot_smooth g P.opened P.chart hx ht' f.continuous).contDiffWithinAt
  have hu (x) (_ : x ∈ P.domain) : Tendsto (fun j => u j x) atTop (𝓝 (v x)) :=
    ((heatObservation g t ht' (P.read x)).continuous.tendsto f).comp hv
  have hu' (r : ℕ) (K) (hc : IsCompact K) (hi : K ⊆ P.domain) :
      ∃ B : ℝ, ∀ j x, x ∈ K → ‖iteratedFDeriv ℝ r (u j) x‖ ≤ B := by
    obtain ⟨B, hB, hh⟩ := P.smooth_after g reg r ht
    obtain ⟨A₀, ha, hA⟩ := P.transfer (B := ℝ) P.opened hc hi P.chart r
    refine ⟨A₀ * (B * (L * D)), ?_⟩
    intro j x hx
    have he := P.controls_mono (P.lower_order (hh (w j)))
      (mul_le_mul_of_nonneg_left (P.value_norm _ (by positivity) (hb j)) hB)
    simpa only [one_pow, mul_one] using (hA _ (by positivity) _ he).2 r le_rfl x hx
  rw [mul_assoc C L D]
  exact iteratedFDeriv_norm_le_of_pointwise_of_local_jet_bounds P.opened u v hs hs'
    hu' hu (k + 1) (P.inside hy) (Eventually.of_forall fun j =>
      hC t ht _ (mul_nonneg hl hd) (w j) (hw j) (hb j) y hy)

end RicciFlow.HarmonicMaps

end

/-! # Eells–Sampson from a smooth scalar heat estimate -/

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- Only homogeneous heat on smooth real functions is tested. -/
def SmoothScalarGain : Prop :=
  Nonempty M → ∃ (m : ℕ) (P : SourcePlot E M (EuclideanSpace ℝ (Fin m))),
    P.SmoothHeatGain g

/-- Recover the uniform spatial snapshot, including all test plots. -/
theorem snapshot_of_smooth_gain (reg : SmoothScalarGain g) : SnapshotSmoothing g := by
  apply snapshot_of_scalar g
  intro h
  obtain ⟨m, P, hp⟩ := reg h
  exact ⟨m, P, P.higher_of_smooth g hp⟩

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N] [Nonempty N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

local instance smoothScalarMeasurable : MeasurableSpace M := borel M
local instance smoothScalarBorel : BorelSpace M := ⟨rfl⟩

/-- The conditional Eells–Sampson theorem with a smooth scalar heat estimate. -/
theorem exists_minimizer_of_smooth_gain (f₀ : C(M, N)) (hk : NonpositiveSectional h)
    (reg : SmoothScalarGain g) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v :=
  exists_minimizer_of_snapshot g h f₀ hk (snapshot_of_smooth_gain g reg)

end RicciFlow.HarmonicMaps

end

/-! # A spanning family of spatial derivatives -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

variable (P : SourcePlot E M A)

/-- Differentiate a function read back to the ambient space, then restrict to
the embedded manifold. This family of derivations needs no global frame. -/
def SourcePlot.direction (a : A) (u : M → B) (x : M) : B :=
  fderiv ℝ (u ∘ P.read) (P.embed x) a

/-- Reading a smooth function in the neighborhood gives a smooth function
on the open domain of the retraction. -/
theorem SourcePlot.read_smooth {u : M → B} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ u) :
    ContDiffOn ℝ ∞ (u ∘ P.read) P.domain :=
  contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn P.chart)

/-- The derivatives in constant ambient directions are smooth functions. -/
theorem SourcePlot.direction_smooth {u : M → B} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ u)
    (a : A) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ (P.direction a u) := by
  have h := ((P.read_smooth hu).fderiv_of_isOpen P.opened
    (by simp : ∞ + 1 ≤ ∞)).clm_apply (contDiffOn_const (c := a))
  exact (contMDiffOn_iff_contDiffOn.mpr h).comp_contMDiff P.smooth
    (fun x => P.inside (mem_range_self x))

/-- Differentiate the retraction identity on its open domain. -/
theorem SourcePlot.direction_read {u : M → B} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ u)
    {z : A} (hz : z ∈ P.domain) (a : A) :
    fderiv ℝ (u ∘ P.read) z a =
      P.direction (fderiv ℝ (P.embed ∘ P.read) z a) u (P.read z) := by
  have hd := (P.read_smooth hu).contDiffAt
    (P.opened.mem_nhds (P.inside (mem_range_self (P.read z))))
  have hp := (P.read_smooth P.smooth).contDiffAt (P.opened.mem_nhds hz)
  have h : u ∘ P.read = (u ∘ P.read) ∘ (P.embed ∘ P.read) := by
    funext y
    simp only [comp_apply, P.cancel]
  have hh := fderiv_comp z (g := u ∘ P.read) (f := P.embed ∘ P.read)
    (hd.differentiableAt (by simp)) (hp.differentiableAt (by simp))
  rw [← h] at hh
  exact DFunLike.congr_fun hh a

private theorem ambient_second {R : A → A} {F : A → B} {z : A}
    (hR : ContDiffAt ℝ ∞ R z) (hF : ContDiffAt ℝ ∞ F z)
    (hz : R z = z) (he : F ∘ R = F) (v w : A) :
    fderiv ℝ (fderiv ℝ F) z v w =
      fderiv ℝ F z (fderiv ℝ (fderiv ℝ R) z v w) +
        fderiv ℝ (fderiv ℝ F) z (fderiv ℝ R z v) (fderiv ℝ R z w) := by
  have hp : ContDiffAt ℝ ∞ F (R z) := by rwa [hz]
  have hr := hR.differentiableAt (by simp)
  have hh : (fun y => fderiv ℝ F y w) =ᶠ[𝓝 z]
      fun y => ((fderiv ℝ F ∘ R) y) (fderiv ℝ R y w) := by
    filter_upwards [(hR.of_le (by simp : 1 ≤ ∞)).eventually (by simp),
      hR.continuousAt.eventually ((hp.of_le (by simp : 1 ≤ ∞)).eventually (by simp))] with y hy hy'
    have e := fderiv_comp y (hy'.differentiableAt_one) (hy.differentiableAt_one)
    rw [he] at e
    exact DFunLike.congr_fun e w
  have dc := hasFDerivAt_const (𝕜 := ℝ) w z
  have dl := ((hF.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply dc
  have dp := ((hp.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt
    (by simp)).hasFDerivAt.comp z hr.hasFDerivAt
  have dw := ((hR.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply dc
  have eq := hh.fderiv_eq (𝕜 := ℝ)
  rw [dl.fderiv, (dp.clm_apply dw).fderiv] at eq
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add, comp_apply, hz]
    using DFunLike.congr_fun eq v

private theorem ambient_derivative {R : A → A} {F : A → B} {z : A}
    (hR : ContDiffAt ℝ ∞ R z) (hF : ContDiffAt ℝ ∞ F z)
    (hz : R z = z) (v w : A) :
    fderiv ℝ (fun y => fderiv ℝ F (R y) w) z v =
      fderiv ℝ (fderiv ℝ F) z (fderiv ℝ R z v) w := by
  have hp : ContDiffAt ℝ ∞ F (R z) := by rwa [hz]
  have dp := ((hp.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt
    (by simp)).hasFDerivAt.comp z (hR.differentiableAt (by simp)).hasFDerivAt
  have dc := hasFDerivAt_const (𝕜 := ℝ) w z
  have hh := (dp.clm_apply dc).fderiv
  simp only [comp_apply] at hh
  rw [hh]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add, hz]

/-- Brackets of ambient derivatives are again first-order. The vector on
the right is obtained by applying the bracket to the embedding itself. -/
theorem SourcePlot.direction_bracket {u : M → B} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ u)
    (a b : A) (x : M) :
    P.direction a (P.direction b u) x - P.direction b (P.direction a u) x =
      P.direction (P.direction a (P.direction b P.embed) x -
        P.direction b (P.direction a P.embed) x) u x := by
  let R := P.embed ∘ P.read
  let F := u ∘ P.read
  let z := P.embed x
  have nh := P.opened.mem_nhds (P.inside (mem_range_self x))
  have hr : ContDiffAt ℝ ∞ R z := (P.read_smooth P.smooth).contDiffAt nh
  have hf : ContDiffAt ℝ ∞ F z := (P.read_smooth hu).contDiffAt nh
  have hz : R z = z := by simp only [R, z, comp_apply, P.cancel]
  have he : F ∘ R = F := by funext y; simp only [F, R, comp_apply, P.cancel]
  have hfix : R ∘ R = R := by funext y; simp only [R, comp_apply, P.cancel]
  have hm (v : A) : fderiv ℝ R z (fderiv ℝ R z v) = fderiv ℝ R z v := by
    have h := hr.differentiableAt (by simp)
    have h' : DifferentiableAt ℝ R (R z) := by rwa [hz]
    have hh := fderiv_comp z h' h
    rw [hfix, hz] at hh
    exact (DFunLike.congr_fun hh v).symm
  have ha := ambient_second hr hf hz he (fderiv ℝ R z a) b
  have hb := ambient_second hr hf hz he (fderiv ℝ R z b) a
  rw [hm] at ha hb
  have hsym := hf.isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ F (R y) b) z a -
    fderiv ℝ (fun y => fderiv ℝ F (R y) a) z b =
      fderiv ℝ F z (fderiv ℝ (fun y => fderiv ℝ R (R y) b) z a -
        fderiv ℝ (fun y => fderiv ℝ R (R y) a) z b)
  rw [ambient_derivative hr hf hz, ambient_derivative hr hf hz,
    ambient_derivative hr hr hz, ambient_derivative hr hr hz, ha, hb,
    hsym.eq (fderiv ℝ R z a) (fderiv ℝ R z b), add_sub_add_right_eq_sub, map_sub]

end RicciFlow.HarmonicMaps

end

/-! # A scalar Laplacian formula in spanning directions -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {ι : Type*} [Fintype ι]

variable (P : SourcePlot E M A)

/-- A scalar component of the embedding in a fixed ambient direction. -/
def SourcePlot.component (a : A) : M → ℝ :=
  (innerSL ℝ a) ∘ P.embed

theorem SourcePlot.component_smooth (a : A) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (P.component a) :=
  (innerSL ℝ a).contMDiff.comp P.smooth

/-- Expand the action of a tangent vector on a smooth function in terms of
ambient derivatives. The coefficients are the differentials of the coordinates. -/
theorem SourcePlot.differential_sum (b : OrthonormalBasis ι ℝ A)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv (I := 𝓘(ℝ, E)) u x v =
      ∑ i, P.direction (b i) u x * mvfderiv (I := 𝓘(ℝ, E)) (P.component (b i)) x v := by
  have hd := (P.read_smooth hu).contDiffAt (P.opened.mem_nhds (P.inside (mem_range_self x)))
  have he := P.smooth.mdifferentiable (by simp) x
  have ht := mfderiv_comp x (contMDiffAt_iff_contDiffAt.mpr hd |>.mdifferentiableAt
    (by simp)) he
  rw [show (u ∘ P.read) ∘ P.embed = u by funext; simp only [comp_apply, P.cancel],
    mfderiv_eq_fderiv] at ht
  let w : A := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) P.embed x v
  have hc (i) : mvfderiv (I := 𝓘(ℝ, E)) (P.component (b i)) x v = b.repr w i := by
    have hp := mfderiv_comp x ((innerSL ℝ (b i)).hasMFDerivAt.mdifferentiableAt) he
    rw [(innerSL ℝ (b i)).hasMFDerivAt.mfderiv] at hp
    rw [OrthonormalBasis.repr_apply_apply]
    exact DFunLike.congr_fun hp v
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) u x v = _
  rw [ht]
  change fderiv ℝ (u ∘ P.read) (P.embed x) w = _
  conv_lhs => rw [← b.sum_repr w, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hc, map_smul, smul_eq_mul, mul_comm]; rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- The component gradients span, with the ambient derivatives as coefficients. -/
theorem SourcePlot.gradient_sum (b : OrthonormalBasis ι ℝ A)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) (x : M) :
    gradientFun g u x = ∑ i, P.direction (b i) u x • gradientFun g (P.component (b i)) x := by
  apply gradientFun_eq_of_flat g
  ext v
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, metricFlatEquiv_apply,
    inner_gradientFun]
  exact P.differential_sum b hu x v

omit [FiniteDimensional ℝ E] [Fintype ι] in
private theorem divergence_sum_smooth
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (X : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (X i)))
    (s : Finset ι) (x : M) :
    divergence cov (∑ i ∈ s, X i) x = ∑ i ∈ s, divergence cov (X i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, divergence_zero]
  | insert a s ha ih =>
    have ht : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (∑ i ∈ s, X i)) := by
      simpa only [Finset.sum_apply] using ContMDiff.sum_section
        (s := s) (t := X) (fun i _ => hs i)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, divergence_add cov inferInstance
      ((hs a).mdifferentiable (by simp) x) (ht.mdifferentiable (by simp) x), ih]

/-- In a fixed spanning family the Laplacian is a sum of first and second
derivatives with scalar coefficients. No orthogonality on the manifold is used. -/
theorem SourcePlot.laplacian_sum (b : OrthonormalBasis ι ℝ A)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) (x : M) :
    laplacian (LeviCivita g) g u x = ∑ i,
      (P.direction (b i) u x * laplacian (LeviCivita g) g (P.component (b i)) x +
       ∑ j, P.direction (b j) (P.direction (b i) u) x *
        g.inner x (gradientFun g (P.component (b j)) x) (gradientFun g (P.component (b i)) x)) := by
  let X : ι → (y : M) → TangentSpace 𝓘(ℝ, E) y := fun i =>
    P.direction (b i) u • gradientFun g (P.component (b i))
  have hs (i) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% (X i)) :=
    (P.direction_smooth hu (b i)).smul_section
      (gradientFun_smooth g (P.component_smooth (b i)))
  have he : gradientFun g u = ∑ i, X i := by
    funext y
    rw [Finset.sum_apply, P.gradient_sum g b hu]
    rfl
  change divergence (LeviCivita g) (gradientFun g u) x = _
  rw [he, divergence_sum_smooth _ X hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hg := gradientFun_smooth g (P.component_smooth (b i))
  have ht := P.direction_smooth hu (b i)
  have hd := divergence_smul_gradientFun_pair (LeviCivita g) g
    (ht.mdifferentiable (by simp) x) (hg.mdifferentiable (by simp) x)
  refine hd.trans (congrArg₂ (· + ·) rfl ?_)
  simp only [inner_gradientFun]
  exact P.differential_sum b ht x (gradientFun g (P.component (b i)) x)

end RicciFlow.HarmonicMaps

end

/-! # Differential order in a family of scalar derivations -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type*}

variable (P : SourcePlot E M A) (b : ι → A)

namespace SourcePlot

/-- A word acts from the right. The empty word leaves the function alone. -/
def word : List ι → (M → ℝ) → M → ℝ
  | [], u => u
  | i :: w, u => P.direction (b i) (word w u)

theorem word_smooth (w : List ι) {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (P.word b w u) := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact P.direction_smooth ih (b i)

theorem word_append (v w : List ι) (u : M → ℝ) :
    P.word b (v ++ w) u = P.word b v (P.word b w u) := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [List.cons_append, word, ih]

private theorem diff_read_at {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) (x : M) :
    DifferentiableAt ℝ (u ∘ P.read) (P.embed x) :=
  ((P.read_smooth hu).contDiffAt
    (P.opened.mem_nhds (P.inside (mem_range_self x)))).differentiableAt (by simp)

theorem direction_zero (a : A) : P.direction a (0 : M → ℝ) = 0 := by
  funext x
  change fderiv ℝ (fun _ : A => (0 : ℝ)) (P.embed x) a = 0
  rw [fderiv_const_apply, zero_apply]

variable {u v : M → ℝ}

theorem direction_add (a : A) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v) :
    P.direction a (u + v) = P.direction a u + P.direction a v := by
  funext x
  change fderiv ℝ ((u ∘ P.read) + (v ∘ P.read)) (P.embed x) a = _
  rw [fderiv_add (P.diff_read_at hu x) (P.diff_read_at hv x)]
  rfl

theorem direction_sub (a : A) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v) :
    P.direction a (u - v) = P.direction a u - P.direction a v := by
  funext x
  change fderiv ℝ ((u ∘ P.read) - (v ∘ P.read)) (P.embed x) a = _
  rw [fderiv_sub (P.diff_read_at hu x) (P.diff_read_at hv x)]
  rfl

theorem direction_mul (a : A) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v) :
    P.direction a (u * v) = u * P.direction a v + v * P.direction a u := by
  funext x
  change fderiv ℝ ((u ∘ P.read) * (v ∘ P.read)) (P.embed x) a = _
  rw [fderiv_mul (P.diff_read_at hu x) (P.diff_read_at hv x)]
  simp only [comp_apply, P.cancel]
  rfl

/-- Scalar differential expressions of order at most k in the given fields.
Equality is tested only on smooth inputs. -/
inductive Order (k : ℕ) : ((M → ℝ) → M → ℝ) → Prop
  | zero : Order k (fun _ => 0)
  | basic (w : List ι) (hw : w.length ≤ k) : Order k (P.word b w)
  | add {F G} : Order k F → Order k G → Order k (fun u => F u + G u)
  | mul {a : M → ℝ} {F} (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ a) :
      Order k F → Order k (fun u => a * F u)
  | congr {F G} : Order k F → (∀ u, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u → F u = G u) → Order k G

variable {P b} {k : ℕ} {F G : (M → ℝ) → M → ℝ}

theorem Order.smooth (h : P.Order b k F) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F u) := by
  induction h with
  | zero => exact contMDiff_const
  | basic w _ => exact P.word_smooth b w hu
  | add _ _ ih ih' => exact ih.add ih'
  | mul ha _ ih => exact ha.mul ih
  | congr _ he ih => rwa [← he u hu]

theorem Order.mono {j : ℕ} (h : P.Order b k F) (hle : k ≤ j) : P.Order b j F := by
  induction h with
  | zero => exact .zero
  | basic w hw => exact .basic w (hw.trans hle)
  | add _ _ ih ih' => exact ih.add ih'
  | mul ha _ ih => exact .mul ha ih
  | congr _ he ih => exact ih.congr he

theorem Order.sum {κ : Type*} (s : Finset κ) {H : κ → (M → ℝ) → M → ℝ}
    (h : ∀ i, P.Order b k (H i)) : P.Order b k (fun u => ∑ i ∈ s, H i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem Order.sub (h : P.Order b k F) (h' : P.Order b k G) :
    P.Order b k (fun u => F u - G u) := by
  have hm : P.Order b k (fun u => (-1 : M → ℝ) * G u) :=
    .mul (contMDiff_const (c := (-1 : ℝ))) h'
  exact (h.add hm).congr fun u _ => by simp only [neg_one_mul, sub_eq_add_neg]

theorem Order.differentiate (h : P.Order b k F) (i : ι) :
    P.Order b (k+1) (fun u => P.direction (b i) (F u)) := by
  induction h with
  | zero =>
    simp only [direction_zero]
    exact .zero
  | basic w hw => exact .basic (i :: w) (by simp [hw])
  | add hf hg ih ih' =>
    exact (ih.add ih').congr fun _ hu => (P.direction_add _ (hf.smooth hu) (hg.smooth hu)).symm
  | @mul a F ha hf ih =>
    have ht := Order.mul (P.direction_smooth ha (b i)) (hf.mono (Nat.le_succ k))
    refine ((Order.mul ha ih).add ht).congr ?_
    intro u hu
    rw [P.direction_mul _ ha (hf.smooth hu), mul_comm (P.direction (b i) a)]
  | congr _ he ih => exact ih.congr fun u hu => by rw [he u hu]

theorem Order.append (h : P.Order b k F) (w : List ι) :
    P.Order b (k + w.length) (fun u => F (P.word b w u)) := by
  induction h with
  | zero => exact .zero
  | basic v hv =>
    refine (Order.basic (P := P) (b := b) (k := k + w.length)
      (v ++ w) (by rw [List.length_append]; omega)).congr ?_
    exact fun u _ => P.word_append b v w u
  | add _ _ ih ih' => exact ih.add ih'
  | mul ha _ ih => exact .mul ha ih
  | congr _ he ih => exact ih.congr fun _ hu => he _ (P.word_smooth b w hu)

/-- On a compact manifold a uniform bound on the words controls a fixed
differential expression, with a constant independent of the input and the point. -/
theorem Order.bound [CompactSpace M] (h : P.Order b k F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u →
    ∀ (x : M) (D : ℝ), 0 ≤ D → (∀ w : List ι, w.length ≤ k → |P.word b w u x| ≤ D) →
      |F u x| ≤ C * D := by
  induction h with
  | zero =>
    refine ⟨0, le_rfl, fun _ _ _ _ _ _ => ?_⟩
    simp
  | basic w hw =>
    refine ⟨1, zero_le_one, fun _ _ _ _ _ hh => ?_⟩
    simpa only [one_mul] using hh w hw
  | add _ _ ih ih' =>
    obtain ⟨C, hc, hC⟩ := ih
    obtain ⟨L, hl, hL⟩ := ih'
    refine ⟨C+L, add_nonneg hc hl, fun u hu x D hd hw => ?_⟩
    simp only [Pi.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hC u hu x D hd hw) (hL u hu x D hd hw))
  | mul ha _ ih =>
    obtain ⟨C, hc, hC⟩ := ih
    obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuous.continuousOn
    refine ⟨max L 0 * C, mul_nonneg (le_max_right _ _) hc, fun u hu x D hd hw => ?_⟩
    simp only [Pi.mul_apply, abs_mul, mul_assoc]
    apply mul_le_mul _ (hC u hu x D hd hw) (abs_nonneg _) (le_max_right _ _)
    simpa only [Real.norm_eq_abs] using (hL x (mem_univ x)).trans (le_max_left L 0)
  | congr _ he ih =>
    obtain ⟨C, hc, hC⟩ := ih
    refine ⟨C, hc, fun u hu => ?_⟩
    rw [← he u hu]
    exact hC u hu

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # Commuting repeated derivatives with scalar operators -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {ι : Type*} [Fintype ι]

namespace SourcePlot

variable (P : SourcePlot E M A) (b : OrthonormalBasis ι ℝ A)

/-- Express brackets in the original directions, without assuming that
they are independent or nonvanishing. -/
theorem order_bracket (a c : A) :
    P.Order b 1 (fun u => P.direction a (P.direction c u) -
      P.direction c (P.direction a u)) := by
  let V := P.direction a (P.direction c P.embed) - P.direction c (P.direction a P.embed)
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ V :=
    (P.direction_smooth (P.direction_smooth P.smooth c) a).sub
      (P.direction_smooth (P.direction_smooth P.smooth a) c)
  have hc (i : ι) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => b.repr (V x) i) := by
    simp only [OrthonormalBasis.repr_apply_apply]
    exact (innerSL ℝ (b i)).contMDiff.comp hv
  have ho (i : ι) : P.Order b 1 (fun u => (fun x => b.repr (V x) i) * P.direction (b i) u) :=
    .mul (hc i) (.basic [i] le_rfl)
  refine (Order.sum Finset.univ ho).congr ?_
  intro u hu
  funext x
  rw [Pi.sub_apply, P.direction_bracket hu]
  change (∑ i, (fun y => b.repr (V y) i) * P.direction (b i) u) x =
    fderiv ℝ (u ∘ P.read) (P.embed x) (V x)
  conv_rhs => rw [← b.sum_repr (V x), map_sum]
  simp only [Finset.sum_apply, Pi.mul_apply, map_smul, smul_eq_mul, direction]

/-- Commuting one field with a word of length p gives order at most p. -/
theorem order_word_bracket (a : A) (w : List ι) :
    P.Order b w.length (fun u => P.direction a (P.word b w u) -
      P.word b w (P.direction a u)) := by
  induction w with
  | nil =>
    simp only [word, sub_self]
    exact .zero
  | cons i w ih =>
    have h := (P.order_bracket b a (b i)).append w
    rw [Nat.add_comm] at h
    rw [List.length_cons]
    refine (h.add (ih.differentiate i)).congr ?_
    intro u hu
    simp only [word]
    rw [P.direction_sub _ (P.direction_smooth (P.word_smooth b w hu) a)
      (P.word_smooth b w (P.direction_smooth hu a))]
    abel

variable {P b} {k : ℕ} {F : (M → ℝ) → M → ℝ}

/-- Commuting a first derivative through a smooth coefficient may differentiate
the coefficient, but does not increase the order acting on the input. -/
theorem Order.commute (h : P.Order b k F) (a : A) :
    P.Order b k (fun u => P.direction a (F u) - F (P.direction a u)) := by
  induction h with
  | zero =>
    simp only [direction_zero, sub_self]
    exact .zero
  | basic w hw => exact (P.order_word_bracket b a w).mono hw
  | add hf hg ih ih' =>
    refine (ih.add ih').congr ?_
    intro u hu
    rw [P.direction_add a (hf.smooth hu) (hg.smooth hu)]
    exact sub_add_sub_comm _ _ _ _
  | @mul c H hc hh ih =>
    refine ((Order.mul hc ih).add (Order.mul (P.direction_smooth hc a) hh)).congr ?_
    intro u hu
    rw [P.direction_mul a hc (hh.smooth hu), mul_sub, mul_comm (H u)]
    abel
  | congr _ he ih =>
    exact ih.congr fun u hu => by rw [he u hu, he _ (P.direction_smooth hu a)]

/-- A word of length p commuted with a second order operator has order at
most p + 1. The stated bound includes the empty word. -/
theorem Order.commute_word (h : P.Order b 2 F) (w : List ι) :
    P.Order b (w.length+1) (fun u => P.word b w (F u) - F (P.word b w u)) := by
  induction w with
  | nil =>
    simp only [word, sub_self]
    exact .zero
  | cons i w ih =>
    have hx := (h.commute (b i)).append w
    rw [show 2 + w.length = w.length + 1 + 1 by omega] at hx
    rw [List.length_cons]
    refine ((ih.differentiate i).add hx).congr ?_
    intro u hu
    simp only [word]
    rw [P.direction_sub (b i) (P.word_smooth b w (h.smooth hu))
      (h.smooth (P.word_smooth b w hu))]
    abel

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # The order of the scalar heat commutator -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {ι : Type*} [Fintype ι]

namespace SourcePlot

variable (P : SourcePlot E M A) (b : OrthonormalBasis ι ℝ A)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- The scalar Laplacian has order two in the directions obtained from
any neighborhood retraction. -/
theorem laplacian_order :
    P.Order b 2 (laplacian (LeviCivita g) g) := by
  let f := fun i => P.component (b i)
  let a := fun i => laplacian (LeviCivita g) g (f i)
  let c := fun i j x => g.inner x (gradientFun g (f j) x) (gradientFun g (f i) x)
  have hf (i : ι) := P.component_smooth (b i)
  have ha (i) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (a i) := by
    have he : a i = ΔG g ⟨f i, hf i⟩ := funext (laplacian_levi_eq g (hf i))
    rw [he]
    exact Δ_g_contMDiff g _
  have hc (i j) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (c i j) :=
    contMDiff_g_inner_of_smooth_sections g
      ⟨_, gradientFun_smooth g (hf j)⟩ ⟨_, gradientFun_smooth g (hf i)⟩
  have h₁ (i : ι) : P.Order b 2 (fun u => a i * P.direction (b i) u) :=
    .mul (ha i) (.basic [i] (by simp))
  have h₂ (i j : ι) : P.Order b 2 (fun u => c i j * P.direction (b j) (P.direction (b i) u)) :=
    .mul (hc i j) (.basic [j,i] le_rfl)
  refine (Order.sum Finset.univ fun i => (h₁ i).add (Order.sum Finset.univ (h₂ i))).congr ?_
  intro u hu
  funext x
  rw [P.laplacian_sum g b hu]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (mul_comm _ _) ?_
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The commutator costs at most one more derivative than the word, with
a uniform coefficient on a compact spatial domain. -/
theorem commutator_bound [CompactSpace M] (w : List ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u →
    ∀ (x : M) (D : ℝ), 0 ≤ D → (∀ v : List ι, v.length ≤ w.length + 1 →
      |P.word b v u x| ≤ D) →
      |P.word b w (laplacian (LeviCivita g) g u) x -
        laplacian (LeviCivita g) g (P.word b w u) x| ≤ C * D :=
  ((P.laplacian_order b g).commute_word w).bound

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # Sums of squares and one additional derivative -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {ι : Type*} [Fintype ι]

namespace SourcePlot

variable (P : SourcePlot E M A) (b : OrthonormalBasis ι ℝ A)

/-- The finite index set of all words of length at most k. -/
def words (ι : Type*) [Fintype ι] (k : ℕ) : Finset (List ι) :=
  (List.finite_length_le ι k).toFinset

theorem mem_words {k : ℕ} {w : List ι} : w ∈ words ι k ↔ w.length ≤ k :=
  Set.Finite.mem_toFinset _

/-- Sum of the squares of all derivatives through the indicated order. -/
def squares (k : ℕ) (u : M → ℝ) (x : M) : ℝ :=
  ∑ w ∈ words ι k, (P.word b w u x) ^ 2

theorem squares_nonneg (k : ℕ) (u : M → ℝ) (x : M) :
    0 ≤ P.squares b k u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem word_le_squares {k : ℕ} {w : List ι} (hw : w.length ≤ k)
    (u : M → ℝ) (x : M) : (P.word b w u x)^2 ≤ P.squares b k u x :=
  Finset.single_le_sum (f := fun v => (P.word b v u x)^2)
    (fun _ _ => sq_nonneg _) (mem_words.mpr hw)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- Sum of squared intrinsic gradients of the same scalar functions. -/
def gradients (k : ℕ) (u : M → ℝ) (x : M) : ℝ :=
  ∑ w ∈ words ι k, normGradSqFun g (P.word b w u) x

theorem gradients_nonneg (k : ℕ) (u : M → ℝ) (x : M) :
    0 ≤ P.gradients b g k u x :=
  Finset.sum_nonneg fun _ _ => normGradSqFun_nonneg g _ _

theorem gradient_le_sum {k : ℕ} {w : List ι} (hw : w.length ≤ k)
    (u : M → ℝ) (x : M) :
    normGradSqFun g (P.word b w u) x ≤ P.gradients b g k u x :=
  Finset.single_le_sum (f := fun v => normGradSqFun g (P.word b v u) x)
    (fun _ _ => normGradSqFun_nonneg g _ _) (mem_words.mpr hw)

omit [Fintype ι] in
/-- A derivative in a unit ambient direction is controlled by the metric
gradient. Compactness supplies the same constant at all base points. -/
theorem direction_bound [CompactSpace M] [FiniteDimensional ℝ A] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u →
      ∀ a : A, ‖a‖ = 1 → ∀ x, (P.direction a u x)^2 ≤ C * normGradSqFun g u x := by
  obtain ⟨D, hd, hD⟩ := plot_speed_bound g P.opened P.chart
    (isCompact_range P.smooth.continuous) P.inside
  refine ⟨D^2, sq_nonneg _, fun u hu a ha x => ?_⟩
  let y := P.embed x
  have hy := P.inside (mem_range_self x)
  let v := mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) P.read y a
  have h : P.direction a u x = mvfderiv (I := 𝓘(ℝ, E)) u (P.read y) v := by
    have e := mfderiv_comp y (hu.mdifferentiable (by simp) (P.read y))
      ((P.chart.contMDiffAt (P.opened.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    exact congrArg (fun d : A →L[ℝ] ℝ => d a) e
  have hg : |P.direction a u x| ≤ Real.sqrt (normGradSqFun g u (P.read y)) * D := by
    rw [h, ← inner_gradientFun]
    exact (abs_inner_le_sqrt_mul_sqrt g _ _ _).trans
      (mul_le_mul_of_nonneg_left (hD y (mem_range_self x) a ha) (Real.sqrt_nonneg _))
  rw [show P.read y = x from P.cancel x] at hg
  have hh := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (normGradSqFun_nonneg g u x), mul_comm] at hh

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The first letter and the remaining word enumerate each nonempty word
exactly once. -/
theorem squares_succ (k : ℕ) (u : M → ℝ) (x : M) :
    P.squares b (k+1) u x = u x ^ 2 + ∑ i,
      ∑ w ∈ words ι k, (P.direction (b i) (P.word b w u) x)^2 := by
  classical
  have ht : ([] : List ι) ∈ words ι (k+1) := mem_words.mpr (Nat.zero_le _)
  unfold squares
  rw [← Finset.add_sum_erase _ _ ht, ← Finset.sum_product Finset.univ (words ι k)
    (fun z : ι × List ι => (P.direction (b z.1) (P.word b z.2 u) x)^2)]
  refine congrArg₂ (· + ·) rfl (Eq.symm ?_)
  refine Finset.sum_bij (fun z _ => z.1 :: z.2) ?_ ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_erase.mpr ⟨List.cons_ne_nil _ _,
      mem_words.mpr (Nat.succ_le_succ (mem_words.mp (Finset.mem_product.mp hz).2))⟩
  · intro z _ w _ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
  · intro w hw
    obtain ⟨hne, h⟩ := Finset.mem_erase.mp hw
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons i w =>
      have hw' : w.length ≤ k := Nat.le_of_succ_le_succ (mem_words.mp h)
      exact ⟨(i,w), Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_words.mpr hw'⟩, rfl⟩
  · intro z _
    rfl

/-- Pay for all nonempty words with the gradients of the words of one
lower order. The cost does not depend on the order. -/
theorem squares_step [CompactSpace M] [FiniteDimensional ℝ A] :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ, ∀ u, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u →
      ∀ x, P.squares b (k+1) u x ≤ P.squares b k u x + B * P.gradients b g k u x := by
  obtain ⟨C, hc, hC⟩ := P.direction_bound g
  refine ⟨1 + Fintype.card ι * C, le_add_of_nonneg_right (by positivity),
    fun k u hu x => ?_⟩
  rw [P.squares_succ]
  apply add_le_add (P.word_le_squares b (w := []) (Nat.zero_le k) u x)
  have hx := P.gradients_nonneg b g k u x
  calc
    _ ≤ ∑ _i : ι, C * P.gradients b g k u x := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold gradients
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun w _ => hC _ (P.word_smooth b w hu) _ (b.norm_eq_one i) x
    _ = (Fintype.card ι * C) * P.gradients b g k u x := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hx

/-- The error in commuting the scalar Laplacian past one word. -/
def commutator (w : List ι) (u : M → ℝ) (x : M) : ℝ :=
  P.word b w (laplacian (LeviCivita g) g u) x - laplacian (LeviCivita g) g (P.word b w u) x

/-- A single constant controls the errors for all words through order k. -/
theorem error_squares [T2Space M] [CompactSpace M] (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u →
      ∀ x, (∑ w ∈ words ι k, (P.commutator b g w u x)^2) ≤ A * P.squares b (k+1) u x := by
  choose C hC h using P.commutator_bound b g
  refine ⟨∑ w ∈ words ι k, C w ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _,
    fun u hu x => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w hw => ?_
  have hv (v : List ι) (hle : v.length ≤ w.length + 1) :
      |P.word b v u x| ≤ Real.sqrt (P.squares b (k+1) u x) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact P.word_le_squares b (hle.trans (Nat.succ_le_succ (mem_words.mp hw))) u x
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h w u hu x _ (Real.sqrt_nonneg _) hv) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (P.squares_nonneg b _ u x)] at hh
  exact hh

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # Absorbing the scalar heat commutators -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {ι : Type*} [Fintype ι]

namespace SourcePlot

variable (P : SourcePlot E M A) (b : OrthonormalBasis ι ℝ A)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- Spend at most one copy of the gradient sum to control the error
pairing. Multiplying by a positive constant avoids a zero-denominator case. -/
private theorem absorb_errors {κ : Type*} (s : Finset κ) (v e q : κ → ℝ)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 1 ≤ B)
    (hq : 0 ≤ ∑ i ∈ s, q i)
    (he : (∑ i ∈ s, e i ^ 2) ≤ A * ((∑ i ∈ s, v i ^ 2) + B * ∑ i ∈ s, q i)) :
    let D := 1 + A * B
    (∑ i ∈ s, (2 * v i * e i - 2 * q i)) ≤
      ((D^2+A)/D) * (∑ i ∈ s, v i ^ 2) - ∑ i ∈ s, q i := by
  let D := 1 + A * B
  have hb' : 0 ≤ B := zero_le_one.trans hb
  have hd : 0 < D := by unfold D; positivity
  apply le_of_mul_le_mul_left _ hd
  change D * _ ≤ D * (((D^2+A)/D) * _ - _)
  calc
    _ ≤ (∑ i ∈ s, (D^2 * (v i ^ 2) + e i ^ 2 - 2*D * q i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith only [sq_nonneg (D * v i - e i)]
    _ = D^2 * (∑ i ∈ s, v i ^ 2) + (∑ i ∈ s, e i ^ 2) - 2*D * ∑ i ∈ s, q i := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
      dsimp [D]
      linarith only [he, hq]

/-- The estimate for the heat operator of the sum of squares. Its left
side is the expression given by the product rule for a scalar heat solution. -/
theorem square_reaction [T2Space M] [CompactSpace M] [FiniteDimensional ℝ A] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u →
      ∀ x, (∑ w ∈ words ι k, (2 * P.word b w u x * P.commutator b g w u x -
        2 * normGradSqFun g (P.word b w u) x)) ≤
          C * P.squares b k u x - P.gradients b g k u x := by
  obtain ⟨A, ha, he⟩ := P.error_squares b g k
  obtain ⟨B, hb, hs⟩ := P.squares_step b g
  have hb' : 0 ≤ B := zero_le_one.trans hb
  refine ⟨((1+A*B)^2+A)/(1+A*B), by positivity, fun u hu x => ?_⟩
  exact absorb_errors (words ι k) (fun w => P.word b w u x)
    (fun w => P.commutator b g w u x) (fun w => normGradSqFun g (P.word b w u) x)
    ha hb (P.gradients_nonneg b g k u x)
    ((he u hu x).trans (mul_le_mul_of_nonneg_left (hs k u hu x) ha))

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # Spatial differentiation on a closed time interval -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A spatial derivative costs no time regularity at an endpoint of a
smooth slab. The derivative in the ambient spatial variable is unrestricted. -/
theorem spatial_letter_smooth {S : Set ℝ} {U : Set A} (hs : UniqueDiffOn ℝ S)
    (ho : IsOpen U) {u : ℝ → A → ℝ}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (S ×ˢ U)) (a : A) :
    ContDiffOn ℝ ∞ (fun z : ℝ × A => fderiv ℝ (u z.1) z.2 a) (S ×ˢ U) := by
  have h := hu.fderivWithin (hs.prod ho.uniqueDiffOn) (by simp : ∞ + 1 ≤ ∞)
  apply (h.clm_apply (contDiffOn_const (c := ((0 : ℝ), a)))).congr
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hp : ∀ᶠ y in 𝓝 x, (t, y) ∈ S ×ˢ U := by
    filter_upwards [ho.mem_nhds hx] with y hy using ⟨ht, hy⟩
  have he := (hu.differentiableOn (by simp) (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hd := he.comp_hasFDerivAt x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x) hp
  exact DFunLike.congr_fun hd.fderiv a

private theorem slice_spatial {u : ℝ → A → ℝ} {t : ℝ} {x : A}
    (h : DifferentiableAt ℝ (uncurry u) (t, x)) (a : A) :
    fderiv ℝ (u t) x a = fderiv ℝ (uncurry u) (t, x) (0, a) := by
  have hp := h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  exact DFunLike.congr_fun hp.fderiv a

private theorem slice_time {u : ℝ → A → ℝ} {t : ℝ} {x : A}
    (h : DifferentiableAt ℝ (uncurry u) (t, x)) :
    HasDerivAt (fun s => u s x) (fderiv ℝ (uncurry u) (t, x) (1, 0)) t := by
  have hp := (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact h.hasFDerivAt.comp_hasDerivAt t hp

/-- Commuting a spatial derivative with the time derivative on the open
part of the slab uses only symmetry of the ordinary second derivative. -/
theorem spatial_letter_time {u : ℝ → A → ℝ} {t : ℝ} {x : A} {v : A → ℝ}
    (hu : ContDiffAt ℝ ∞ (uncurry u) (t, x))
    (hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => u s y) (v y) t) (a : A) :
    HasDerivAt (fun s => fderiv ℝ (u s) x a) (fderiv ℝ v x a) t := by
  let F := uncurry u
  let G := fun w : ℝ × A => fun y => fderiv ℝ F y w
  have hd (w) : DifferentiableAt ℝ (G w) (t, x) :=
    ((hu.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt
      (by simp)).clm_apply (differentiableAt_const w)
  have he (w q) : fderiv ℝ (G w) (t, x) q = fderiv ℝ (fderiv ℝ F) (t, x) q w := by
    have hh := ((hu.fderiv_right (by simp : ∞ + 1 ≤ ∞)).differentiableAt
      (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w (t, x))
    simpa only [add_apply, zero_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, map_zero, zero_add] using DFunLike.congr_fun hh.fderiv q
  have hh := (hu.of_le (by simp : 1 ≤ ∞)).eventually (by simp)
  have hvt : v =ᶠ[𝓝 x] (fun y => G (1, 0) (t, y)) := by
    filter_upwards [hv, (continuousAt_const.prodMk_nhds continuousAt_id) hh]
      with y hy hy' using hy.unique (slice_time hy'.differentiableAt_one)
  have eq : fderiv ℝ v x a = fderiv ℝ (G (0, a)) (t, x) (1, 0) := by
    rw [hvt.fderiv_eq, slice_spatial (u := fun s y => G (1, 0) (s, y)) (hd _)]
    change fderiv ℝ (G (1, 0)) (t, x) (0, a) = _
    rw [he, he]
    exact hu.isSymmSndFDerivAt (by simp) _ _
  rw [eq]
  refine (slice_time (u := fun s y => G (0, a) (s, y)) (hd _)).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_id.prodMk_nhds continuousAt_const) hh]
    with s hs using slice_spatial hs.differentiableAt_one a

end RicciFlow.HarmonicMaps

end

/-! # Mixed derivatives and the initial edge -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {ι : Type*}

variable (P : SourcePlot E M A) (b : ι → A)

namespace SourcePlot

variable {S : Set ℝ} {u : ℝ → M → ℝ}

/-- Restrict smooth spacetime data to a fixed read-back map. -/
theorem slab_read
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × A => u z.1 (P.read z.2)) (S ×ˢ P.domain) := by
  have ht := contMDiffOn_iff_contDiffOn.mpr
    (contDiffOn_fst (𝕜 := ℝ) (n := ∞) (s := S ×ˢ P.domain))
  have ha := contMDiffOn_iff_contDiffOn.mpr
    (contDiffOn_snd (𝕜 := ℝ) (n := ∞) (s := S ×ˢ P.domain))
  have hr := P.chart.comp ha (fun _ hz => hz.2)
  exact contMDiffOn_iff_contDiffOn.mp (hu.comp (ht.prodMk hr) (fun _ hz => ⟨hz.1, mem_univ _⟩))

/-- Smoothness of repeated spatial derivatives on the whole slab, including
the initial edge. -/
theorem word_slab (hs : UniqueDiffOn ℝ S) (w : List ι)
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (S ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × M => P.word b w (u z.1) z.2) (S ×ˢ univ) := by
  induction w with
  | nil => exact hu
  | cons i w ih =>
    have hp := P.slab_read (u := fun t => P.word b w (u t)) ih
    have h := spatial_letter_smooth (u := fun t y => P.word b w (u t) (P.read y))
      hs P.opened hp (b i)
    have ht : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × A) ∞
        (fun z : ℝ × M => (z.1, P.embed z.2)) :=
      contMDiff_fst.prodMk_space (P.smooth.comp contMDiff_snd)
    exact (contMDiffOn_iff_contDiffOn.mpr h).comp ht.contMDiffOn
      (fun z hz => ⟨hz.1, P.inside (mem_range_self z.2)⟩)

/-- Time differentiation commutes with the fixed spatial fields in the
interior. The spatial derivative of the rate is derived by symmetry. -/
theorem word_time (hs : UniqueDiffOn ℝ S) (w : List ι)
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (S ×ˢ univ))
    {t : ℝ} (ht : S ∈ 𝓝 t) {v : M → ℝ} (hv : ∀ x, HasDerivAt (fun s => u s x) (v x) t)
    (x : M) :
    HasDerivAt (fun s => P.word b w (u s) x) (P.word b w v x) t := by
  induction w generalizing x with
  | nil => exact hv x
  | cons i w ih =>
    have h := P.slab_read (u := fun s => P.word b w (u s)) (P.word_slab b hs w hu)
    have hh := h.contDiffAt (prod_mem_nhds ht
      (P.opened.mem_nhds (P.inside (mem_range_self x))))
    exact spatial_letter_time (u := fun s y => P.word b w (u s) (P.read y))
      (v := P.word b w v ∘ P.read) hh
      (Eventually.of_forall (fun y => ih (P.read y))) (b i)

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # Differentiating the sum of squares -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {ι : Type*} [Fintype ι]

namespace SourcePlot

variable (P : SourcePlot E M A) (b : OrthonormalBasis ι ℝ A)

/-- Variation of the sum of squares, with v the velocity of the scalar
profile u. This expression only differentiates in space. -/
def squareRate (k : ℕ) (u v : M → ℝ) (x : M) : ℝ :=
  ∑ w ∈ words ι k, 2 * P.word b w u x * P.word b w v x

theorem squares_smooth (k : ℕ) {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (P.squares b k u) := by
  unfold squares
  exact ContMDiff.sum fun w _ => (P.word_smooth b w hu).pow 2

variable {S : Set ℝ} {u : ℝ → M → ℝ}

theorem squares_slab (hs : UniqueDiffOn ℝ S) (k : ℕ)
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (S ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × M => P.squares b k (u z.1) z.2) (S ×ˢ univ) := by
  classical
  unfold squares
  induction words ι k using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contMDiffOn_const
  | insert w s hw ih =>
    simp only [Finset.sum_insert hw]
    exact ((P.word_slab b hs w hu).pow 2).add ih

theorem squares_rate (hs : UniqueDiffOn ℝ S) (k : ℕ)
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (S ×ˢ univ))
    {t : ℝ} (ht : S ∈ 𝓝 t) {v : M → ℝ} (hv : ∀ x, HasDerivAt (fun s => u s x) (v x) t)
    (x : M) :
    HasDerivAt (fun s => P.squares b k (u s) x) (P.squareRate b k (u t) v x) t := by
  unfold squares squareRate
  refine HasDerivAt.fun_sum (A := fun w t => P.word b w (u t) x ^ 2) ?_
  intro w _
  simpa using! (P.word_time b hs w hu ht hv x).pow 2

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

omit [Fintype ι] in
private theorem lap_sum (s : Finset ι) (F : ι → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F i)) (x : M) :
    laplacian (LeviCivita g) g (fun y => ∑ i ∈ s, F i y) x =
      ∑ i ∈ s, laplacian (LeviCivita g) g (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact laplacian_const _ _ _ _
  | insert i s hi ih =>
    have ht : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => ∑ j ∈ s, F j y) :=
      ContMDiff.sum fun j _ => hf j
    simp only [Finset.sum_insert hi]
    exact (laplacian_add_at (LeviCivita g) g (Eventually.of_forall
      ((hf i).mdifferentiable (by simp))) (Eventually.of_forall (ht.mdifferentiable (by simp)))
      (gradientFun_mdiffAt g (hf i) x) (gradientFun_mdiffAt g ht x)).trans
      (congrArg₂ (· + ·) rfl ih)

private theorem lap_square {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (x : M) :
    laplacian (LeviCivita g) g (fun y => f y ^ 2) x =
      2 * f x * laplacian (LeviCivita g) g f x + 2 * normGradSqFun g f x := by
  have hd := hf.mdifferentiable (by simp)
  have hs := (hf.smul_section (gradientFun_smooth g hf)).mdifferentiable (by simp) x
  have h := half_laplacian_mul_self (LeviCivita g) g hd (hd x) (gradientFun_mdiffAt g hf x) hs
  rw [show (fun y => f y ^ 2) = fun y => f y * f y by funext; exact sq _]
  change _ = _ + 2 * g.inner x (gradientFun g f x) (gradientFun g f x)
  linarith only [h]

/-- The Laplacian product rule supplies two copies of the negative squares.
The commutators consume at most one of them. -/
theorem square_inequality [T2Space M] [CompactSpace M] [FiniteDimensional ℝ A] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
      ∀ x, P.squareRate b k f (laplacian (LeviCivita g) g f) x -
        laplacian (LeviCivita g) g (P.squares b k f) x ≤
          C * P.squares b k f x - P.gradients b g k f x := by
  obtain ⟨C, hc, hC⟩ := P.square_reaction b g k
  refine ⟨C, hc, fun f hf x => le_trans (le_of_eq ?_) (hC f hf x)⟩
  have he := lap_sum g (words ι k) (fun w y => P.word b w f y ^ 2)
    (fun w => (P.word_smooth b w hf).pow 2) x
  unfold squareRate squares
  rw [he, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lap_square g (P.word_smooth b w hf)]
  unfold commutator
  ring

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # Paying for one derivative with a time weight -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {ι : Type*} [Fintype ι]

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack

namespace SourcePlot

variable (P : SourcePlot E M A) (b : OrthonormalBasis ι ℝ A)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- The last derivative is free at time zero. -/
def weighted (k : ℕ) (B t : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  B * P.squares b k f x + t * P.squares b (k+1) f x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem weighted_smooth (k : ℕ) (B t : ℝ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (P.weighted b k B t f) :=
  (contMDiff_const.mul (P.squares_smooth b k hf)).add
    (contMDiff_const.mul (P.squares_smooth b (k+1) hf))

theorem weighted_laplacian (k : ℕ) (B t : ℝ) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (x : M) :
    laplacian (LeviCivita g) g (P.weighted b k B t f) x =
      B * laplacian (LeviCivita g) g (P.squares b k f) x +
      t * laplacian (LeviCivita g) g (P.squares b (k+1) f) x := by
  have hh (j : ℕ) := P.squares_smooth b j hf
  have hs (j) (a : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (a • P.squares b j f) :=
    contMDiff_const.mul (hh j)
  have hd (j) (a : ℝ) := laplacian_smul_at (LeviCivita g) g a
    (Eventually.of_forall ((hh j).mdifferentiable (by simp))) (gradientFun_mdiffAt g (hh j) x)
  exact (laplacian_add_at (LeviCivita g) g
    (Eventually.of_forall ((hs k B).mdifferentiable (by simp)))
    (Eventually.of_forall ((hs (k+1) t).mdifferentiable (by simp)))
    (gradientFun_mdiffAt g (hs k B) x) (gradientFun_mdiffAt g (hs (k+1) t) x)).trans
    (congrArg₂ (· + ·) (hd k B) (hd (k+1) t))

variable {S : Set ℝ} {u : ℝ → M → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem weighted_slab (hs : UniqueDiffOn ℝ S) (k : ℕ) (B : ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (S ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun z : ℝ × M => P.weighted b k B z.1 (u z.1) z.2) (S ×ˢ univ) :=
  (contMDiffOn_const.mul (P.squares_slab b hs k hu)).add
    (contMDiff_fst.contMDiffOn.mul (P.squares_slab b hs (k+1) hu))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem weighted_rate (hs : UniqueDiffOn ℝ S) (k : ℕ) (B : ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (S ×ˢ univ))
    {t : ℝ} (ht : S ∈ 𝓝 t) {v : M → ℝ} (hv : ∀ x, HasDerivAt (fun s => u s x) (v x) t)
    (x : M) :
    HasDerivAt (fun s => P.weighted b k B s (u s) x)
      (B * P.squareRate b k (u t) v x + (P.squares b (k+1) (u t) x +
        t * P.squareRate b (k+1) (u t) v x)) t := by
  have h := (P.squares_rate b hs k hu ht hv x).const_mul B
  have hh := (hasDerivAt_id' t).mul (P.squares_rate b hs (k+1) hu ht hv x)
  rw [one_mul] at hh
  exact h.add hh

private theorem weight_arithmetic {C D B t V W Q R f h p q : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hb : 1 ≤ B) (ht : 0 ≤ t)
    (hv : 0 ≤ V) (hw : 0 ≤ W) (hr : 0 ≤ R)
    (hf : f - p ≤ C * V - Q) (hh : h - q ≤ D * W - R)
    (hs : W ≤ V + B * Q) :
    B * f + (W + t * h) ≤ B * p + t * q + 2 * (1+C+D) * (B * V + t * W) := by
  have hb' := zero_le_one.trans hb
  have h1 : B*C*V + V ≤ 2*(1+C+D)*(B*V) := by
    nlinarith only [hv, mul_le_mul_of_nonneg_right hb hv, mul_nonneg (mul_nonneg hb' hc) hv,
      mul_nonneg (mul_nonneg hb' hd) hv]
  have h2 : t*D*W ≤ 2*(1+C+D)*(t*W) := by
    nlinarith only [mul_nonneg ht hw, mul_nonneg hc (mul_nonneg ht hw),
      mul_nonneg hd (mul_nonneg ht hw)]
  linarith only [mul_le_mul_of_nonneg_left hf hb', mul_le_mul_of_nonneg_left hh ht,
    mul_nonneg ht hr, hs, h1, h2]

variable [T2Space M] [CompactSpace M] [FiniteDimensional ℝ A]

/-- An integrating factor independent of the input and the time interval
works for the time-weighted sum of squares. -/
theorem weighted_subsolution (k : ℕ) :
    ∃ B K : ℝ, 1 ≤ B ∧ 0 ≤ K ∧ ∀ T : ℝ, ∀ hT : 0 < T, ∀ u : ℝ → M → ℝ,
      IsHeatOnStationary (RealTimeInterval.closed 0 T hT.le) g u →
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry u) (Icc 0 T ×ˢ univ) →
      IsHeatPotSubsolutionOn (RealTimeInterval.closed 0 T hT.le) (stationaryMetricFamily g)
        (fun _ _ => 2 * K) (fun t => P.weighted b k B t (u t)) := by
  obtain ⟨B, hb, hB⟩ := P.squares_step b g
  obtain ⟨C, hc, hC⟩ := P.square_inequality b g k
  obtain ⟨D, hd, hD⟩ := P.square_inequality b g (k+1)
  refine ⟨B, 1+C+D, hb, by positivity, fun T hT u hu hs => ?_⟩
  have hr {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M) :=
    P.weighted_rate b (uniqueDiffOn_Icc hT) k B hs (Icc_mem_nhds ht.1 ht.2)
      (v := laplacian (LeviCivita g) g (u t)) (fun y => by
        have h := hu.equation t ht y
        rw [zero_mul, add_zero] at h
        exact h) x
  have hz := P.weighted_slab b (uniqueDiffOn_Icc hT) k B hs
  refine ⟨hz.mono (prod_mono Ioo_subset_Icc_self Subset.rfl), hz.continuousOn,
    fun t h => P.weighted_smooth b k B t (hu.sliceSmooth t h),
    fun _ h x => (hr h x).differentiableAt, ?_⟩
  intro t ht x
  have hf := hu.sliceSmooth t ((RealTimeInterval.closed 0 T hT.le).regular_subset ht)
  rw [(hr ht x).deriv]
  change _ ≤ laplacian (LeviCivita g) g (P.weighted b k B t (u t)) x +
    2 * (1+C+D) * P.weighted b k B t (u t) x
  rw [P.weighted_laplacian b g k B t hf]
  exact weight_arithmetic hc hd hb (show t ∈ Ioo 0 T from ht).1.le
    (P.squares_nonneg b k _ x) (P.squares_nonneg b (k+1) _ x)
    (P.gradients_nonneg b g (k+1) _ x) (hC _ hf x) (hD _ hf x) (hB k _ hf x)

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # A full derivative for smooth scalar heat -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {ι : Type*} [Fintype ι]

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack

namespace SourcePlot

variable (P : SourcePlot E M A) (b : OrthonormalBasis ι ℝ A)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [CompactSpace M] [FiniteDimensional ℝ A] [NeZero (Module.finrank ℝ E)]

local instance wordMeasurable : MeasurableSpace M := borel M
local instance wordBorel : BorelSpace M := ⟨rfl⟩

/-- Bernstein's weighted maximum principle for the whole family, including
the empty word. The bound on the input stops at order k. -/
theorem heat_squares (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ D : ℝ, 0 ≤ D →
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f → (∀ x, P.squares b k f x ≤ D) →
      ∀ x, t * P.squares b (k+1) (heatAverage g t f) x ≤ C * D := by
  obtain ⟨B, K, hb, hk, h⟩ := P.weighted_subsolution b g k
  have hb₀ := zero_le_one.trans hb
  refine ⟨Real.exp (2*K) * B, by positivity, ?_⟩
  intro t ht D hd f hf hD x
  let F : SmoothScalar g := ⟨f, hf⟩
  let u := scalarHeatFlow g (smoothToLp g F)
  have he : u 0 = f := funext (scalarHeatFlow_smoothInitial_zero_apply g F)
  have hf' : heatAverage g t f = u t :=
    funext (integral_heatKernel_mul_smoothScalar_eq_scalarHeatFlow g F ht.1)
  have hu := h t ht.1 u (scalarHeatFlow_isHeatOnStationary_smoothInitial g F ht.1.le)
    (scalarHeatFlow_smoothInitial_contMDiffOn_closed g F ht.1)
  have h₀ (y : M) : P.weighted b k B 0 (u 0) y ≤ B * D := by
    rw [weighted, he, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (hD y) hb₀
  rw [hf', mul_assoc]
  refine (le_add_of_nonneg_left
    (mul_nonneg hb₀ (P.squares_nonneg b k (u t) x))).trans ?_
  refine (finite_time_bound g ht.1.le _ hu h₀ x).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by positivity) ht.2)) (mul_nonneg hb₀ hd)

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # From ambient jets to strings of derivatives -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {ι : Type} [Fintype ι]

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack

namespace SourcePlot

variable (P : SourcePlot E M A) (b : OrthonormalBasis ι ℝ A)

variable [CompactSpace M]

/-- Read the derivative on the embedded copy. Every derivative of the
change of variables is fixed independently of the input function. -/
theorem control_direction (a : A) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 ≤ D → ∀ u : M → ℝ, P.controls (k+1) D u →
      P.controls k (C * D) (P.direction a u) := by
  obtain ⟨L, hl, hL⟩ := scaled_jets_compact P.opened
    (isCompact_range P.smooth.continuous) P.inside (P.read_smooth P.smooth) k
  have hl₀ := zero_le_one.trans hl
  let F := ContinuousLinearMap.apply ℝ ℝ a
  refine ⟨‖F‖ * (k.factorial * L^k), by positivity, ?_⟩
  intro D hd u hu
  have h := (ScaledJets.differential P.opened hu).compose hL P.opened P.opened P.inside
    (fun _ _ => P.inside (mem_range_self _)) (fun _ _ => mem_range_self _) hd hl zero_le_one
  let v := fderiv ℝ (u ∘ P.read) ∘ (P.embed ∘ P.read)
  refine ⟨F.contDiff.comp_contDiffOn h.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (F ∘ v) x‖ ≤ _
  rw [F.iteratedFDeriv_comp_left (h.1.contDiffAt (P.opened.mem_nhds (P.inside hx))) hj']
  refine (F.norm_compContinuousMultilinearMap_le _).trans ?_
  convert mul_le_mul_of_nonneg_left (h.2 j hj x hx) (norm_nonneg F) using 1
  ring

/-- Each fixed string of derivatives is bounded by the ambient jet norm.
The induction takes the innermost letter first. -/
theorem control_word (w : List ι) (k : ℕ) (hw : w.length ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 ≤ D → ∀ u : M → ℝ, P.controls k D u →
      ∀ x, |P.word b w u x| ≤ C * D := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    refine ⟨1, zero_le_one, fun D _ u hu x => ?_⟩
    simpa [word, norm_iteratedFDeriv_zero, P.cancel, Real.norm_eq_abs] using
      hu.2 0 (Nat.zero_le _) _ (mem_range_self (f := P.embed) x)
  | append_singleton w i ih =>
    simp only [List.length_append, List.length_singleton] at hw
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨C, hc, hC⟩ := ih k (by omega)
      obtain ⟨L, hl, hL⟩ := P.control_direction (b i) k
      refine ⟨C * L, by positivity, fun D hd u hu x => ?_⟩
      rw [word_append, mul_assoc]
      exact hC _ (mul_nonneg hl hd) _ (hL _ hd _ hu) x

/-- The square sum is at most a fixed multiple of the squared initial norm. -/
theorem control_squares (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 ≤ D → ∀ u : M → ℝ, P.controls k D u →
      ∀ x, P.squares b k u x ≤ C * D^2 := by
  choose C hc hC using fun w : ↥(words ι k) => P.control_word b w.val k (mem_words.mp w.property)
  refine ⟨∑ w, (C w)^2, Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  intro D hd u hu x
  rw [squares, ← Finset.sum_attach, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← mul_pow]
  exact sq_le_sq.mpr ((hC w D hd u hu x).trans (le_abs_self _))

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # Products and sums at unit scale -/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RicciFlow.HarmonicMaps

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {ι : Type*} [Fintype ι]

variable {U K : Set A} {k : ℕ} {D L : ℝ}

/-- A fixed smooth coefficient preserves linear dependence on the input.
The binomial coefficients at order j have sum 2^j. -/
theorem ScaledJets.multiply {v : A → ℝ} {q : A → B}
    (hv : ScaledJets U K k D 1 v) (hq : ScaledJets U K k L 1 q)
    (ho : IsOpen U) (hi : K ⊆ U) (hd : 0 ≤ D) (hl : 0 ≤ L) :
    ScaledJets U K k (2^k * D * L) 1 (fun z => v z • q z) := by
  refine ⟨hv.1.smul hq.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  rw [← iteratedFDerivWithin_of_isOpen j ho (hi hx), one_pow, mul_one]
  refine (norm_iteratedFDerivWithin_smul_le hv.1 hq.1 ho.uniqueDiffOn (hi hx) hj').trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * D * L := by
      refine Finset.sum_le_sum fun i hi' => ?_
      have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
      rw [iteratedFDerivWithin_of_isOpen i ho (hi hx),
        iteratedFDerivWithin_of_isOpen (j-i) ho (hi hx)]
      have hv' := hv.2 i (hij.trans hj) x hx
      have hq' := hq.2 (j-i) (by omega) x hx
      simp only [one_pow, mul_one] at hv' hq'
      gcongr
    _ = 2^j * D * L := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp
    _ ≤ _ := by gcongr; norm_num

/-- Finite sums are controlled by the sum of the bounds. -/
theorem ScaledJets.total {f : ι → A → B} {C : ι → ℝ}
    (h : ∀ i, ScaledJets U K k (C i) 1 (f i)) (ho : IsOpen U) (hi : K ⊆ U) :
    ScaledJets U K k (∑ i, C i) 1 (fun z => ∑ i, f i z) := by
  refine ⟨ContDiffOn.sum (fun i _ => (h i).1), ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  rw [iteratedFDeriv_fun_sum_apply (f := f)
    (fun i _ => ((h i).1.contDiffAt (ho.mem_nhds (hi hx))).of_le hj'), Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i).2 j hj x hx)

end RicciFlow.HarmonicMaps

end

/-! # Recovering ambient derivatives from strings -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  {ι : Type} [Fintype ι]

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack

namespace SourcePlot

variable (P : SourcePlot E M A) (b : OrthonormalBasis ι ℝ A)

/-- One of the covectors in the differential of the fixed projection. -/
def projectionRow (i : ι) (z : A) : A →L[ℝ] ℝ :=
  (innerSL ℝ (b i)).comp (fderiv ℝ (P.embed ∘ P.read) z)

theorem row_smooth (i : ι) : ContDiffOn ℝ ∞ (P.projectionRow b i) P.domain :=
  contDiffOn_const.clm_comp ((P.read_smooth P.smooth).fderiv_of_isOpen P.opened (by simp))

/-- The formula must hold on the open set, since it will be differentiated.
On the image alone it would not determine the transverse derivatives. -/
theorem read_expansion {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    EqOn (fderiv ℝ (u ∘ P.read)) (fun z =>
      ∑ i, P.direction (b i) u (P.read z) • P.projectionRow b i z) P.domain := by
  intro z hz
  ext a
  rw [P.direction_read hu hz, sum_apply]
  let w := fderiv ℝ (P.embed ∘ P.read) z a
  change fderiv ℝ (u ∘ P.read) (P.embed (P.read z)) w = _
  conv_lhs => rw [← b.sum_repr w, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
    OrthonormalBasis.repr_apply_apply, mul_comm]
  rfl

variable [CompactSpace M]

/-- If the first derivatives along the spanning fields are controlled
through k, the ambient differential is controlled through k as well. -/
theorem recover_differential (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ D : ℝ, 0 ≤ D → ∀ u : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u →
      (∀ i, P.controls k D (P.direction (b i) u)) →
      ScaledJets P.domain (range P.embed) k (L * D) 1 (fderiv ℝ (u ∘ P.read)) := by
  choose C hc hC using fun i => scaled_jets_compact P.opened
    (isCompact_range P.smooth.continuous) P.inside (P.row_smooth b i) k
  have hc₀ (i) := zero_le_one.trans (hc i)
  refine ⟨∑ i, 2^k * C i, Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hc₀ i), ?_⟩
  intro D hd u hu h
  have he := ScaledJets.total (fun i =>
    ScaledJets.multiply (h i) (hC i) P.opened P.inside hd (hc₀ i)) P.opened P.inside
  refine ⟨(P.read_smooth hu).fderiv_of_isOpen P.opened (by simp), ?_⟩
  intro j hj x hx
  have hh := P.inside hx
  have hx' := P.read_expansion b hu
  rw [← iteratedFDerivWithin_of_isOpen j P.opened hh,
    iteratedFDerivWithin_congr hx' hh, iteratedFDerivWithin_of_isOpen j P.opened hh]
  refine (he.2 j hj x hx).trans ?_
  simp only [one_pow, mul_one, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by ring)

/-- All words through order k recover the entire ambient jet. The empty
word controls values, including when the ambient basis is empty. -/
theorem recover_jets (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 ≤ D → ∀ u : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u →
      (∀ w : List ι, w.length ≤ k → ∀ x, |P.word b w u x| ≤ D) → P.controls k (C * D) u := by
  have hv {j : ℕ} {u : M → ℝ} {D : ℝ}
      (h : ∀ w : List ι, w.length ≤ j → ∀ x, |P.word b w u x| ≤ D) (y : A) :
      ‖iteratedFDeriv ℝ 0 (u ∘ P.read) y‖ ≤ D := by
    simpa [word, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h [] (Nat.zero_le _) (P.read y)
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun D _ u hu h => ⟨(P.read_smooth hu).of_le (by simp), ?_⟩⟩
    intro j hj y _
    have he : j = 0 := by omega
    subst j
    simpa only [one_mul, one_pow, mul_one] using hv h y
  | succ k ih =>
    obtain ⟨C, hc, hC⟩ := ih
    obtain ⟨L, hl, hL⟩ := P.recover_differential b k
    refine ⟨max 1 (L*C), by positivity, ?_⟩
    intro D hd u hu h
    have h₁ (i) : P.controls k (C * D) (P.direction (b i) u) := by
      refine hC _ hd _ (P.direction_smooth hu _) fun w hw x => ?_
      rw [← show P.word b [i] u = P.direction (b i) u from rfl, ← word_append]
      exact h _ (by simpa using hw) x
    have h₂ := hL _ (mul_nonneg hc hd) _ hu h₁
    refine ⟨(P.read_smooth hu).of_le (by simp), ?_⟩
    intro j hj y hy
    simp only [one_pow, mul_one]
    cases j with
    | zero => exact (hv h y).trans (le_mul_of_one_le_left hd (le_max_left _ _))
    | succ j =>
      have h₃ := h₂.2 j (Nat.le_of_succ_le_succ hj) y hy
      rw [norm_iteratedFDeriv_fderiv, one_pow, mul_one, ← mul_assoc] at h₃
      exact h₃.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # The scalar heat estimate at every order -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.Harnack

namespace SourcePlot

variable (P : SourcePlot E M A)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

variable [T2Space M] [CompactSpace M] [FiniteDimensional ℝ A] [NeZero (Module.finrank ℝ E)]

/-- One full derivative at cost t^(-1/2), even with no derivative on the input.
The bound includes every lower derivative. -/
theorem heat_derivative (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ D : ℝ, 0 ≤ D →
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f → P.controls k D f →
        P.controls (k+1) (C * D / Real.sqrt t) (heatAverage g t f) := by
  let b := stdOrthonormalBasis ℝ A
  obtain ⟨B, hb, hB⟩ := P.control_squares b k
  obtain ⟨C, hc, hC⟩ := P.heat_squares b g k
  obtain ⟨L, hl, hL⟩ := P.recover_jets b (k+1)
  refine ⟨L * Real.sqrt (C * B), by positivity, ?_⟩
  intro t ht D hd f hf hu
  have ht' := ht.1
  have h := hC t ht _ (mul_nonneg hb (sq_nonneg _)) f hf (hB _ hd _ hu)
  rw [mul_assoc L, mul_div_assoc]
  apply hL _ (by positivity) _ (heat_average_smooth g ht' hf.continuous)
  intro w hw x
  have hh := (mul_le_mul_of_nonneg_left
    (P.word_le_squares b hw (heatAverage g t f) x) ht'.le).trans (h x)
  rw [← mul_assoc] at hh
  have hs := Real.sqrt_le_sqrt ((le_div_iff₀' ht').mpr hh)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_div (by positivity),
    Real.sqrt_mul (mul_nonneg hc hb), Real.sqrt_sq hd] at hs

/-- This discharges the last higher-order scalar estimate used in the
approximation and interior regularity argument. -/
theorem smooth_heat_gain : P.SmoothHeatGain g := by
  intro k _
  obtain ⟨C, hc, hC⟩ := P.heat_derivative g k
  refine ⟨C, hc, ?_⟩
  intro t ht D hd f hf hu y hy
  simpa only [one_pow, mul_one] using (hC t ht D hd f hf hu).2 (k+1) le_rfl y hy

end SourcePlot

end RicciFlow.HarmonicMaps

end

/-! # The Eells–Sampson theorem -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)

/-- The last scalar input, now without hypotheses about the heat operator. -/
theorem smooth_scalar_gain [NeZero (Module.finrank ℝ E)] : SmoothScalarGain g := by
  intro hM
  obtain ⟨m, e, r, U, he, _, _, ho, hi, hr, h⟩ :=
    exists_compact_embedding_and_retraction (E := E) (M := M)
  let P : SourcePlot E M (EuclideanSpace ℝ (Fin m)) := ⟨e, r, U, he, ho, hi, hr, h⟩
  exact ⟨m, P, P.smooth_heat_gain g⟩

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [T2Space N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N] (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

/-- Eells–Sampson for closed manifolds. Every continuous homotopy class
has a smooth harmonic representative of least energy among all C¹ competitors
in that class. Neither manifold needs to be connected. -/
theorem eells_sampson (f₀ : C(M, N)) (hk : NonpositiveSectional h) :
    ∃ u : C(M, N), f₀.Homotopic u ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u ∧
      (∀ x, mapTension g h u x = 0) ∧
      ∀ v : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 v → f₀.Homotopic v →
        mapEnergy g h u ≤ mapEnergy g h v := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    refine ⟨f₀, .refl _, fun x => isEmptyElim x, fun x => isEmptyElim x, ?_⟩
    intro v _ _
    rw [Subsingleton.elim v f₀]
  | inr hM =>
    by_cases h₀ : Module.finrank ℝ E = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp h₀
      have : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [h₀]; infer_instance
      refine ⟨f₀, .refl _, ?_, fun x => by simp [mapTension], ?_⟩
      · intro x
        apply (contMDiffAt_const (c := f₀ x)).congr_of_eventuallyEq
        filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
        exact congrArg f₀ ((chartAt E x).injOn hy (mem_chart_source E x)
          (Subsingleton.elim _ _))
      · intro v _ _
        simp [mapEnergy, mapDensity]
    have : NeZero (Module.finrank ℝ E) := ⟨h₀⟩
    have : Nonempty N := hM.map f₀
    obtain ⟨n, e, _, he, _⟩ := exists_compact_smooth_embedding (E := F) (M := N)
    have : TopologicalSpace.MetrizableSpace N := he.isEmbedding.metrizableSpace
    let : MetricSpace N := TopologicalSpace.metrizableSpaceMetric N
    exact exists_minimizer_of_smooth_gain g h f₀ hk (smooth_scalar_gain g)

end RicciFlow.HarmonicMaps

end

/-! # The diagonal as a constraint -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

variable {B D : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] (T : D ≃L[ℝ] B × B)

/-- Run two copies of the same equation, using one inner product space for the pair. -/
def pairForce (Q : B → B → B) (z a : D) : D :=
  T.symm (Q (T z).1 (T a).1, Q (T z).2 (T a).2)

/-- Keep the first component and replace the second by it. -/
def diagonalCopy : D →L[ℝ] D :=
  let L := (ContinuousLinearMap.fst ℝ B B).comp T.toContinuousLinearMap
  T.symm.toContinuousLinearMap.comp (L.prod L)

/-- Equality of two copies is a preserved constraint. The projected value and
projected velocity must both be used in the force. -/
theorem defect_diagonal (Q : B → B → B) (z a : D) :
    defectTerm (diagonalCopy T) (pairForce T Q)
      (diagonalCopy T z, fderiv ℝ (diagonalCopy T) z a) = 0 := by
  have hd : fderiv ℝ (diagonalCopy T) = fun _ => diagonalCopy T :=
    funext fun _ => (diagonalCopy T).hasFDerivAt.fderiv
  unfold defectTerm
  rw [hd]
  simp [diagonalCopy, pairForce]

/-- Smoothness of the force on the product tube. -/
theorem pair_force_smooth {V : Set B} {Q : B → B → B}
    (hq : ∀ p : B × B, p.1 ∈ V → ContDiffAt ℝ ∞ (uncurry Q) p)
    (p : D × D) (hp : p.1 ∈ T ⁻¹' (V ×ˢ V)) :
    ContDiffAt ℝ ∞ (uncurry (pairForce T Q)) p := by
  have ha := (T.contDiff (n := ∞)).contDiffAt.comp p contDiffAt_fst
  have hb := (T.contDiff (n := ∞)).contDiffAt.comp p contDiffAt_snd
  have h₁ := (hq ((T p.1).1, (T p.2).1) hp.1).comp p (ha.fst.prodMk hb.fst)
  have h₂ := (hq ((T p.1).2, (T p.2).2) hp.2).comp p (ha.snd.prodMk hb.snd)
  exact (T.symm.contDiff (n := ∞)).contDiffAt.comp p (h₁.prodMk h₂)

end RicciFlow.HarmonicMaps

end

/-! # Testing an ambient heat equation componentwise -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}

variable {B D : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] in
/-- A linear observation commutes with spatial differentiation. -/
theorem observe_vector (L : D →L[ℝ] B) {u : M → D} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ u)
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    pushVector (F := E) (L ∘ u) x v = L (pushVector (F := E) u x v) := by
  unfold pushVector
  rw [mfderiv_comp _ L.hasMFDerivAt.mdifferentiableAt (hu.mdifferentiable (by simp) x),
    L.hasMFDerivAt.mfderiv]
  rfl

/-- Linear observation of a smooth curve commutes with both derivatives. -/
theorem observe_curve (L : D →L[ℝ] B) {c : ℝ → D} (hc : ContDiff ℝ ∞ c) :
    deriv (L ∘ c) = L ∘ deriv c ∧
    deriv (deriv (L ∘ c)) 0 = L (deriv (deriv c) 0) := by
  have eq : deriv (L ∘ c) = L ∘ deriv c := funext fun t =>
    (L.hasFDerivAt.comp_hasDerivAt t (hc.differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨eq, ?_⟩
  rw [eq]
  have hd : Differentiable ℝ (deriv c) :=
    ((hc.fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := (1 : ℝ)))).differentiable (by simp)
  exact (L.hasFDerivAt.comp_hasDerivAt 0 (hd 0).hasDerivAt).deriv

variable {V : Set B} {Q : B → B → B}
  {f : C(M, B)} {b : ℝ}

/-- To check an equation component by component, test the proposed vector identity
against a linear observation intertwining the two forces. -/
theorem AmbientArc.test_equation (Y : AmbientArc g V Q f b) (L : D →L[ℝ] B)
    {R : D → D → D} (hR : ∀ z a, L (R z a) = Q (L z) (L a))
    {w : ℝ → M → D} (hw : ∀ s, L ∘ w s = Y.u s)
    (t : ℝ) (ht : t ∈ Ioo 0 b) (x : M)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ (w t))
    (hd : DifferentiableAt ℝ (fun s => w s x) t) :
    L (deriv (fun s => w s x) t) =
      L (∑ i, let c := w t ∘ maximalGeodesic g x (smoothOrthoFrame g x i x)
              deriv (deriv c) 0 + R (c 0) (deriv c 0)) := by
  have he : L ∘ (fun s => w s x) = fun s => Y.u s x := funext fun s => congrFun (hw s) x
  rw [← (L.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv, he, Y.equation t ht x,
    map_sum, ← hw t]
  refine Finset.sum_congr rfl fun i _ => ?_
  let c := w t ∘ maximalGeodesic g x (smoothOrthoFrame g x i x)
  have hc : ContDiff ℝ ∞ c := contMDiff_iff_contDiff.mp (hs.comp (launch_data g x _).1)
  change deriv (deriv (L ∘ c)) 0 + Q (L (c 0)) (deriv (L ∘ c) 0) = _
  rw [(observe_curve L hc).2, (observe_curve L hc).1, map_add, hR]
  rfl

end RicciFlow.HarmonicMaps

end

/-! # The product of two ambient solutions -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {B D : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] (T : D ≃L[ℝ] B × B)

variable {V : Set B} {Q : B → B → B} {f : C(M, B)} {b : ℝ}

/-- Running two solutions side by side gives one classical solution in the product.
The identification T lets us use the inner product norm on the product. -/
theorem AmbientArc.pair (U W : AmbientArc g V Q f b) :
    ∃ f' : C(M, D), ∃ Y : AmbientArc g (T ⁻¹' (V ×ˢ V)) (pairForce T Q) f' b,
      ∀ s y, T (Y.u s y) = (U.u s y, W.u s y) := by
  let w (s : ℝ) (y : M) := T.symm (U.u s y, W.u s y)
  let A := (ContinuousLinearMap.fst ℝ B B).comp T.toContinuousLinearMap
  let C := (ContinuousLinearMap.snd ℝ B B).comp T.toContinuousLinearMap
  have eq (s) (y) : T (w s y) = (U.u s y, W.u s y) := T.apply_symm_apply _
  have ha (s) : A ∘ w s = U.u s := funext fun y => congrArg Prod.fst (eq s y)
  have hc (s) : C ∘ w s = W.u s := funext fun y => congrArg Prod.snd (eq s y)
  have he : ContMDiff 𝓘(ℝ, B × B) 𝓘(ℝ, D) ∞ T.symm :=
    contMDiff_iff_contDiff.mpr T.symm.contDiff
  have hs (s) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ (w s) :=
    he.comp ((U.slices s).prodMk_space (W.slices s))
  have hr (p : ℝ × M) (hp : p.1 ∈ Ioo 0 b) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, D) ∞ (fun z : ℝ × M => w z.1 z.2) p :=
    he.contMDiffAt.comp p ((U.regular p hp).prodMk_space (W.regular p hp))
  let u : ℝ → C(M, D) := fun s => ⟨_, (hs s).continuous⟩
  refine ⟨u 0, ⟨u, rfl, ?_, hs, ?_, ?_, hr, ?_⟩, eq⟩
  · intro t x
    change T (w t x) ∈ V ×ˢ V
    rw [eq]
    exact ⟨U.inside _ _, W.inside _ _⟩
  · exact T.symm.continuous.comp_continuousOn (U.joint.prodMk W.joint)
  · refine (T.symm.continuous.comp_continuousOn (U.spatial.prodMk W.spatial)).congr ?_
    intro p _
    change pushVector (F := E) (w p.1) p.2.1 p.2.2 = T.symm _
    apply T.injective
    rw [T.apply_symm_apply]
    have h₁ := observe_vector A (hs p.1) p.2.1 p.2.2
    have h₂ := observe_vector C (hs p.1) p.2.1 p.2.2
    rw [ha] at h₁
    rw [hc] at h₂
    exact Prod.ext h₁.symm h₂.symm
  · intro t ht x
    have hd : DifferentiableAt ℝ (fun s => w s x) t :=
      (contMDiffAt_iff_contDiffAt.mp ((hr (t, x) ht).comp t
        (contMDiffAt_id.prodMk contMDiffAt_const))).differentiableAt (by simp)
    have h₁ (z a : D) : A (pairForce T Q z a) = Q (A z) (A a) := by
      simp [A, pairForce]
    have h₂ (z a : D) : C (pairForce T Q z a) = Q (C z) (C a) := by
      simp [C, pairForce]
    apply T.injective
    exact Prod.ext (U.test_equation A h₁ ha t ht x (hs t) hd)
      (W.test_equation C h₂ hc t ht x (hs t) hd)

end RicciFlow.HarmonicMaps

end

/-! # Embedding a short intrinsic solution -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NeZero (Module.finrank ℝ F)] {V : Set B} {e : N → B} {r : B → N}
  {b : ℝ} {f : C(M, N)} (P : HeatArc g h f b)

/-- Push the intrinsic equation through an arbitrary smooth embedding with a
smooth retraction. No isometry condition is needed. -/
theorem HeatArc.embedded_equation (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (hv : range e ⊆ V)
    (hid : ∀ y, r (e y) = y) (t : ℝ) (ht : t ∈ Ioo 0 b) (x : M) :
    deriv (e ∘ fun s => P.u s x) t =
      ∑ i, let c := (e ∘ P.u t) ∘ maximalGeodesic g x (smoothOrthoFrame g x i x)
           deriv (deriv c) 0 + tubeForce h e r (c 0) (deriv c 0) := by
  have hc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F) ∞ (fun s => P.u s x) t :=
    (P.regular (t, x) ht).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
  rw [← model_speed, mfderiv_comp t (he.mdifferentiable (by simp) _)
    (hc.mdifferentiableAt (by simp))]
  change pushVector (F := F) e (P.u t x)
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => P.u s x) t (1 : ℝ)) = _
  rw [P.equation t ht x, mapTension, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (corrected_acceleration g h ho he hr hv hid (P.interior_data t ht).1 x _).symm

/-- Stop before the last endpoint so every retained slice is smooth. Outside
the smaller slab repeat the initial slice. -/
theorem HeatArc.embedded (ho : IsOpen V) (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e)
    (hr : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, F) ∞ r V) (hv : range e ⊆ V)
    (hid : ∀ y, r (e y) = y) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {d : ℝ} (hd : d ∈ Ioo 0 b) :
    ∃ Y : AmbientArc g V (tubeForce h e r) ((⟨e, he.continuous⟩ : C(N, B)).comp f) d,
      ∀ t ∈ Icc 0 d, (Y.u t : M → B) = e ∘ P.u t := by
  let k := fun s : ℝ => if s ∈ Icc 0 d then s else 0
  have hk (s : ℝ) (hs : s ∈ Icc 0 d) : k s = s := ite_eq_left hs
  have hin (s : ℝ) : k s ∈ Icc 0 d := by
    unfold k
    split
    · assumption
    · exact ⟨le_rfl, hd.1.le⟩
  have hs (s : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (P.u (k s)) := by
    rcases (hin s).1.eq_or_lt with h0 | h0
    · rw [← h0, P.initial]
      exact hf
    exact (P.interior_data _ ⟨h0, (hin s).2.trans_lt hd.2⟩).1
  let j : C(N, B) := ⟨e, he.continuous⟩
  let u : ℝ → C(M, B) := fun s => j.comp (P.u (k s))
  have hi {s : ℝ} (h : s ∈ Ioo 0 d) : s ∈ Ioo 0 b := ⟨h.1, h.2.trans hd.2⟩
  have sub : Icc 0 d ⊆ Icc 0 b := Icc_subset_Icc_right hd.2.le
  refine ⟨⟨u, ?_, fun _ _ => hv (mem_range_self _), fun s => he.comp (hs s),
    ?_, ?_, ?_, ?_⟩, fun t ht => ?_⟩
  · change j.comp (P.u (k 0)) = j.comp f
    rw [hk 0 ⟨le_rfl, hd.1.le⟩, P.initial]
  · exact (he.continuous.comp_continuousOn
      (P.joint.mono (Set.prod_mono sub Subset.rfl))).congr fun p hp =>
        congrArg (fun s => e (P.u s p.2)) (hk _ hp.1)
  · have ha := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, B)).continuous.snd.comp
      (he.continuous_tangentMap (by simp))
    refine (ha.comp_continuousOn (P.spatial.mono (Set.prod_mono sub Subset.rfl))).congr ?_
    intro p hp
    have eq := tangentMap_comp_at p.2 (he.mdifferentiable (by simp) _)
      ((hs p.1).mdifferentiable (by simp) _)
    have eq := congrArg (fun z => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, B) z).2) eq
    refine eq.trans ?_
    rw [hk p.1 hp.1]
    rfl
  · intro p hp
    apply ((he.contMDiffAt).comp p (P.regular p (hi hp))).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto p) (isOpen_Ioo.mem_nhds hp)] with z hz
    exact congrArg (fun s => e (P.u s z.2)) (hk _ (Ioo_subset_Icc_self hz))
  · intro t ht x
    have eq : (fun s => u s x) =ᶠ[𝓝 t] e ∘ fun s => P.u s x := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      exact congrArg (fun a => e (P.u a x)) (hk _ (Ioo_subset_Icc_self hs'))
    rw [eq.deriv_eq, P.embedded_equation ho he hr hv hid t (hi ht) x]
    dsimp [u]
    rw [hk t (Ioo_subset_Icc_self ht)]
    rfl
  · change e ∘ P.u (k t) = _
    rw [hk t ht]

end RicciFlow.HarmonicMaps

end

/-! # Uniqueness from preservation of the diagonal -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {V : Set B} {Q : B → B → B} {w : C(M, B)} {b : ℝ}

/-- The constraint theorem applied to the diagonal gives uniqueness, with
no curvature sign or convexity assumption on the tube. -/
theorem AmbientArc.unique (U W : AmbientArc g V Q w b) (hb : 0 < b)
    (hq : ∀ p : B × B, p.1 ∈ V → ContDiffAt ℝ ∞ (uncurry Q) p)
    (t : ℝ) (ht : t ∈ Icc 0 b) : U.u t = W.u t := by
  let T := WithLp.prodContinuousLinearEquiv 2 ℝ B B
  obtain ⟨f, Y, hy⟩ := AmbientArc.pair T U W
  have hd (z) : T (diagonalCopy T z) = ((T z).1, (T z).1) := T.apply_symm_apply _
  have hm : MapsTo (diagonalCopy T) (T ⁻¹' (V ×ˢ V)) (T ⁻¹' (V ×ˢ V)) := by
    intro z hz
    change T (diagonalCopy T z) ∈ V ×ˢ V
    rw [hd]
    exact ⟨hz.1, hz.1⟩
  have hi (x) : diagonalCopy T (f x) = f x := by
    apply T.injective
    rw [hd, ← Y.initial, hy, U.initial, W.initial]
  ext x
  have he := Y.fixed hb (fun _ _ => (diagonalCopy T).contDiff.contDiffAt) hm
    (pair_force_smooth T hq) (fun z _ a => defect_diagonal T Q z a) hi t ht x
  have eq := congrArg T he
  rw [hd, hy] at eq
  exact congrArg Prod.snd eq

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {c : ℝ}

/-- Smooth initial data determine a unique map heat solution on overlapping
intervals. The argument takes place in the interior before passing to the end. -/
theorem HeatArc.unique (U : HeatArc g h f b) (W : HeatArc g h f c)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (hb : 0 < b) (hc : 0 < c)
    (t : ℝ) (ht : t ∈ Icc 0 b) (ht' : t ∈ Icc 0 c) : U.u t = W.u t := by
  by_cases hn : Nonempty N
  case neg =>
    ext x
    exact (hn ⟨f x⟩).elim
  by_cases hF : Module.finrank ℝ F = 0
  · have : Subsingleton F := Module.finrank_zero_iff.mp hF
    have : DiscreteTopology N := by
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro x
      have he : {x} = (chartAt F x).source := by
        ext y
        refine ⟨fun h => by rw [mem_singleton_iff.mp h]; exact mem_chart_source F x, fun hy => ?_⟩
        exact (chartAt F x).injOn hy (mem_chart_source F x) (Subsingleton.elim _ _)
      rw [he]
      exact (chartAt F x).open_source
    have same {d : ℝ} (P : HeatArc g h f d) (hs : t ∈ Icc 0 d) : P.u t = f := by
      ext x
      have hc : ContinuousOn (fun s => P.u s x) (Icc 0 d) :=
        P.joint.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ h => ⟨h, mem_univ _⟩)
      have he := (isPreconnected_Icc.image _ hc).subsingleton (mem_image_of_mem _ hs)
        (mem_image_of_mem _ (left_mem_Icc.mpr (hs.1.trans hs.2)))
      simpa only [P.initial] using he
    exact (same U ht).trans (same W ht').symm
  have : NeZero (Module.finrank ℝ F) := ⟨hF⟩
  obtain ⟨n, e, r, V, he, _, _, ho, hv, hr, hid⟩ :=
    exists_compact_embedding_and_retraction (E := F) (M := N)
  have small (s : ℝ) (hs : s ∈ Ioo 0 (min b c)) : U.u s = W.u s := by
    obtain ⟨A, ha⟩ := U.embedded ho he hr hv hid hf (d := s)
      ⟨hs.1, (lt_min_iff.mp hs.2).1⟩
    obtain ⟨C, hc⟩ := W.embedded ho he hr hv hid hf (d := s)
      ⟨hs.1, (lt_min_iff.mp hs.2).2⟩
    have hss : s ∈ Icc 0 s := ⟨hs.1.le, le_rfl⟩
    have h := A.unique C hs.1 (tube_force_smooth h ho he hr) s hss
    have hh := (ha s hss).symm.trans ((congrArg DFunLike.coe h).trans (hc s hss))
    ext x
    simpa only [comp_apply, hid] using congrArg r (congrFun hh x)
  have hmin := lt_min hb hc
  have : (𝓝[Ioo 0 (min b c)] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo hmin.ne]
      exact ⟨ht.1, le_min ht.2 ht'.2⟩)
  ext x
  have hj {b : ℝ} (P : HeatArc g h f b) : ContinuousOn (fun s => P.u s x) (Icc 0 b) :=
    P.joint.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h, mem_univ _⟩)
  refine tendsto_nhds_unique ((hj U t ht).mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_left b c)))) ?_
  refine ((hj W t ht').mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_right b c)))).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rw [small s hs]

end RicciFlow.HarmonicMaps

end

/-! # Locality of the map heat equation -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}

/-- Continuity in time and a second variable can be read on translated
windows, including the ends. The second variable may itself be a tangent vector. -/
theorem window_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a c : ℝ} {u v : ℝ → X → Y} (p : ℝ × X) (hp : p.1 ∈ Icc 0 b)
    (hv : ContinuousOn (fun z : ℝ × X => v z.1 z.2) (Icc 0 c ×ˢ univ))
    (he : ∀ᶠ s in 𝓝[Icc 0 b] p.1, s + a ∈ Icc 0 c ∧ u s = v (s + a)) :
    ContinuousWithinAt (fun z : ℝ × X => u z.1 z.2) (Icc 0 b ×ˢ univ) p := by
  have hf : Tendsto Prod.fst (𝓝[Icc 0 b ×ˢ (univ : Set X)] p) (𝓝[Icc 0 b] p.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h => h.1⟩
  let T := fun z : ℝ × X => (z.1 + a, z.2)
  have ht : Tendsto T (𝓝[Icc 0 b ×ˢ univ] p) (𝓝[Icc 0 c ×ˢ univ] (T p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_fst.add continuous_const).prodMk
      continuous_snd).continuousWithinAt, (hf.eventually he).mono fun _ h => ⟨h.1, mem_univ _⟩⟩
  have hm : T p ∈ Icc 0 c ×ˢ (univ : Set X) := ⟨(he.self_of_nhdsWithin hp).1, mem_univ _⟩
  have h : ContinuousWithinAt (fun z : ℝ × X => v (z.1 + a) z.2) (Icc 0 b ×ˢ univ) p :=
    (hv (T p) hm).tendsto.comp ht
  exact h.congr_of_eventuallyEq_of_mem
    ((hf.eventually he).mono fun z hz => congrFun hz.2 z.2) ⟨hp, mem_univ _⟩

/-- A path which locally agrees with translated classical solutions is a
classical solution. At an interior time use a window containing it in its interior. -/
theorem heat_windows {u : ℝ → C(M, N)} (hi : u 0 = f)
    (hw : ∀ t ∈ Icc 0 b, ∃ (a c : ℝ) (v : C(M, N)) (P : HeatArc g h v c),
      (∀ᶠ s in 𝓝[Icc 0 b] t, s + a ∈ Icc 0 c ∧ u s = P.u (s + a)) ∧
      (t ∈ Ioo 0 b → t + a ∈ Ioo 0 c)) :
    ∃ P : HeatArc g h f b, P.u = u := by
  refine ⟨⟨u, hi, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro p hp
    obtain ⟨a, c, v, P, he, _⟩ := hw p.1 hp.1
    exact window_continuous (u := fun s => u s) (v := fun s => P.u s) p hp.1 P.joint
      (a := a) (he.mono fun s h => ⟨h.1, by rw [h.2]⟩)
  · intro p hp
    obtain ⟨a, c, v, P, he, _⟩ := hw p.1 hp.1
    exact window_continuous (u := fun s => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (u s))
      (v := fun s => tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (P.u s)) p hp.1 P.spatial
      (a := a) (he.mono fun s h => ⟨h.1, by rw [h.2]⟩)
  · intro p hp
    obtain ⟨a, c, v, P, he, ht⟩ := hw p.1 (Ioo_subset_Icc_self hp)
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hp.1 hp.2)] at he
    have ha : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s => s + a) p.1 :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
    apply ((P.regular (p.1 + a, p.2) (ht hp)).comp p
      ((ha.comp p contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto p).eventually he] with z hz
    exact congrArg (fun w : C(M, N) => w z.2) hz.2
  · intro t ht x
    obtain ⟨a, c, v, P, he, hs⟩ := hw t (Ioo_subset_Icc_self ht)
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)] at he
    have heq : (fun s => u s x) =ᶠ[𝓝 t] (fun s => P.u s x) ∘ fun s => s + a :=
      he.mono fun s h => congrArg (fun w : C(M, N) => w x) h.2
    have hd : HasDerivAt (fun s : ℝ => s + a) 1 t := (hasDerivAt_id' t).add_const a
    have hD := mdifferentiableAt_iff_differentiableAt.mpr hd.differentiableAt
    have h₁ : (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s => s + a) t (1 : ℝ) : ℝ) = 1 := by
      rw [mfderiv_eq_fderiv]
      exact hd.deriv
    change (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => u s x) t (1 : ℝ) : F) = (mapTension g h (u t) x : F)
    rw [heq.mfderiv_eq, mfderiv_comp t ((P.interior_data _ (hs ht)).2.1 x) hD]
    change (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => P.u s x) (t + a)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s => s + a) t (1 : ℝ) : ℝ) : F) = _
    rw [h₁, (he.self_of_nhds).2]
    exact P.equation _ (hs ht) x

end RicciFlow.HarmonicMaps

end

/-! # Restart and overlap -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}

/-- Restart on any subinterval, with its own time zero. -/
theorem HeatArc.window (P : HeatArc g h f b) {a d : ℝ} (ha : 0 ≤ a) (hd : a + d ≤ b) :
    ∃ Q : HeatArc g h (P.u a) d, ∀ s, Q.u s = P.u (s + a) := by
  obtain ⟨Q, hQ⟩ := heat_windows (g := g) (h := h) (b := d)
    (u := fun s => P.u (s + a)) (f := P.u a) (by simp) (by
      intro t _
      refine ⟨a, b, f, P, ?_, ?_⟩
      · filter_upwards [eventually_mem_nhdsWithin] with s hs
        exact ⟨⟨add_nonneg hs.1 ha, by linarith [hs.2]⟩, rfl⟩
      · intro ht
        exact ⟨add_pos_of_pos_of_nonneg ht.1 ha, by linarith [ht.2]⟩)
  exact ⟨Q, congrFun hQ⟩

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [CompactSpace N]

/-- Start a new solution strictly inside the old one. Their equality on the
overlap puts the seam in the smooth interior of the old window. -/
theorem HeatArc.extend (P : HeatArc g h f b) {a d : ℝ} (ha : a ∈ Ioo 0 b)
    (Q : HeatArc g h (P.u a) d) (hd : 0 < d) :
    ∃ R : HeatArc g h f (a + d), ∀ s ∈ Icc 0 (a + d), s ≤ a → R.u s = P.u s := by
  obtain ⟨S, hS⟩ := P.window (d := b - a) ha.1.le (by linarith)
  let u := fun s => if s ≤ a then P.u s else Q.u (s + -a)
  have h1 (s : ℝ) (hs : s ∈ Icc 0 (a + d)) (h : s < b) : u s = P.u s := by
    unfold u
    split
    · rfl
    next hn =>
      have hc := Q.unique S (P.interior_data a ha).1 hd (sub_pos.mpr ha.2) (s + -a)
        ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith⟩
      rw [hc, hS, neg_add_cancel_right]
  have hi : u 0 = f := by simp [u, ha.1.le, P.initial]
  have hw : ∀ t ∈ Icc 0 (a + d), ∃ (k c : ℝ) (v : C(M, N)) (Z : HeatArc g h v c),
      (∀ᶠ s in 𝓝[Icc 0 (a + d)] t, s + k ∈ Icc 0 c ∧ u s = Z.u (s + k)) ∧
      (t ∈ Ioo 0 (a + d) → t + k ∈ Ioo 0 c) := by
    intro t _
    rcases le_or_gt t a with ht | ht
    · have hb := ht.trans_lt ha.2
      refine ⟨0, b, f, P, ?_, fun h => by rw [add_zero]; exact ⟨h.1, hb⟩⟩
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds hb)] with s hs hsb
      rw [add_zero]
      exact ⟨⟨hs.1, le_of_lt hsb⟩, h1 s hs hsb⟩
    · refine ⟨-a, d, P.u a, Q, ?_, fun h => ⟨by linarith, by linarith [h.2]⟩⟩
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds ht)] with s hs hsa
      have h' : a < s := hsa
      exact ⟨⟨by linarith, by linarith [hs.2]⟩, by simp [u, not_le_of_gt h']⟩
  obtain ⟨R, hR⟩ := heat_windows hi hw
  exact ⟨R, fun s hs h => (congrFun hR s).trans (h1 s hs (h.trans_lt ha.2))⟩

end RicciFlow.HarmonicMaps

end

/-! # Reaching any prescribed finite time -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)}

/-- The initial density bound can depend on the smooth map. Given any
horizon, use one restart length up to that horizon and overshoot it. -/
theorem heat_past_horizon {K : ℝ} (hk : 0 ≤ K) (ctl : DensityControl g h K)
    (reg : ShortSmoothing g h) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (T : ℝ) (hT : 0 ≤ T) : ∃ b > T, Nonempty (HeatArc g h f b) := by
  obtain ⟨A, hA⟩ := (isCompact_range (smooth_density g h hf).continuous).bddAbove
  let D := max 0 A
  have hd : 0 ≤ D := le_max_left _ _
  have h0 (x : M) : mapDensity g h f x ≤ D :=
    (hA (mem_range_self x)).trans (le_max_right _ _)
  let C := Real.exp (2 * K * T) * D
  have he : D ≤ C := le_mul_of_one_le_left hd
    (Real.one_le_exp_iff.mpr (by positivity))
  obtain ⟨d, hp, launch⟩ := uniform_restart g h reg C (hd.trans he)
  have ini := launch f hf (fun x => (h0 x).trans he)
  have step (a : ℝ) (ha : 0 ≤ a) (hat : a ≤ T) {b : ℝ} (hb : a < b)
      (P : HeatArc g h f b) : Nonempty (HeatArc g h f (a + d)) := by
    rcases ha.eq_or_lt with hzero | hpos
    · rwa [← hzero, zero_add]
    have hbound (x : M) : mapDensity g h (P.u a) x ≤ C := by
      have hx := finite_time_bound g ha _ (ctl P hf a ⟨hpos, hb⟩ ha)
        (by simpa only [P.initial] using h0) x
      exact hx.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hat (by positivity))) hd)
    obtain ⟨Q⟩ := launch _ (P.interior_data _ ⟨hpos, hb⟩).1 hbound
    obtain ⟨R, _⟩ := P.extend ⟨hpos, hb⟩ Q hp
    exact ⟨R⟩
  have reach (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ n * (d / 2) →
      ∃ b > t, Nonempty (HeatArc g h f b) := by
    induction n with
    | zero =>
      intro t ht hle
      have hz : t ≤ 0 := by simpa using hle
      exact ⟨d, hz.trans_lt hp, ini⟩
    | succ n ih =>
      intro t ht hle
      by_cases hlt : t ≤ n * (d / 2)
      · exact ih t ht hlt
      push Not at hlt
      rw [Nat.cast_succ, add_mul, one_mul] at hle
      have hn : 0 ≤ (n : ℝ) * (d / 2) := by positivity
      have hu := hlt.le.trans ht.2
      obtain ⟨b, hb, ⟨P⟩⟩ := ih _ ⟨hn, hu⟩ le_rfl
      exact ⟨_, by linarith, step _ hn hu hb P⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (T / (d / 2))
  exact reach n T ⟨hT, le_rfl⟩ ((div_lt_iff₀ (half_pos hp)).mp hn).le

end RicciFlow.HarmonicMaps

end

/-! # One trajectory on all finite intervals -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}

/-- A single trajectory solving map heat on every finite time interval.
Filling negative time by the initial map makes uniqueness literal. -/
def GlobalHeat (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (f : C(M, N)) (u : ℝ → C(M, N)) : Prop :=
  (∀ t ≤ 0, u t = f) ∧ ∀ b > 0, ∃ P : HeatArc g h f b, P.u = u

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [CompactSpace N]

/-- Uniqueness makes all choices on finite horizons compatible. The restriction
to a fixed interval is identified with one solution defined beyond its end. -/
theorem global_of_horizons (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hh : ∀ T : ℝ, 0 ≤ T → ∃ b > T, Nonempty (HeatArc g h f b)) :
    ∃! u, GlobalHeat g h f u := by
  have hsel (t : ℝ) : ∃ c > max 0 t, ∃ _ : HeatArc g h f c, True := by
    obtain ⟨c, hc, ⟨P⟩⟩ := hh (max 0 t) (le_max_left _ _)
    exact ⟨c, hc, P, trivial⟩
  choose d hd P _ using hsel
  let u := fun t => (P t).u (max 0 t)
  have hi (t : ℝ) (ht : t ≤ 0) : u t = f := by
    rw [show u t = (P t).u (max 0 t) from rfl, max_eq_left ht, (P t).initial]
  have agree {c : ℝ} (Q : HeatArc g h f c) (s : ℝ) (hs : s ∈ Icc 0 c) (hc : 0 < c) :
      u s = Q.u s := by
    have h0 := (le_max_left 0 s).trans_lt (hd s)
    unfold u
    rw [max_eq_right hs.1]
    exact (P s).unique Q hf h0 hc s ⟨hs.1, (le_max_right _ _).trans (hd s).le⟩ hs
  refine ⟨u, ⟨hi, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨c, hc, ⟨Q⟩⟩ := hh b hb.le
    apply heat_windows (hi 0 le_rfl)
    intro t ht
    refine ⟨0, c, f, Q, ?_, ?_⟩
    · filter_upwards [eventually_mem_nhdsWithin] with s hs
      have hs' := Icc_subset_Icc_right hc.le hs
      rw [add_zero]
      exact ⟨hs', agree Q _ hs' (hb.trans hc)⟩
    · intro h
      rw [add_zero]
      exact ⟨h.1, h.2.trans hc⟩
  · intro v hv
    funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [hv.1 t ht, hi t ht]
    obtain ⟨Q, hQ⟩ := hv.2 t ht
    rw [← hQ]
    exact (agree Q t ⟨ht.le, le_rfl⟩ ht).symm

end RicciFlow.HarmonicMaps

end

/-! # Time translation and energy along the trajectory -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}

/-- Start at any nonnegative time. -/
theorem GlobalHeat.arc (P : GlobalHeat g h f u) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ Q : HeatArc g h (u a) d, ∀ s, Q.u s = u (s + a) := by
  obtain ⟨A, hA⟩ := P.2 (a + d) (add_pos_of_nonneg_of_pos ha hd)
  rw [← hA]
  exact A.window ha le_rfl

/-- A smooth space-time neighborhood of any positive time. -/
theorem GlobalHeat.smooth (P : GlobalHeat g h f u) (p : ℝ × M) (ht : 0 < p.1) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun q : ℝ × M => u q.1 q.2) p := by
  obtain ⟨A, hA⟩ := P.2 (p.1 + 1) (by linarith)
  rw [← hA]
  exact A.regular p ⟨ht, by linarith⟩

/-- The trace of the covariant acceleration is the time velocity. -/
theorem GlobalHeat.equation (P : GlobalHeat g h f u) (t : ℝ) (ht : 0 < t) (x : M) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => u s x) t (1 : ℝ) = mapTension g h (u t) x := by
  obtain ⟨A, hA⟩ := P.2 (t + 1) (by linarith)
  rw [← hA]
  exact A.equation t ⟨ht, by linarith⟩ x

/-- Every positive-time slice is smooth. -/
theorem GlobalHeat.slice (P : GlobalHeat g h f u) (t : ℝ) (ht : 0 < t) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u t) := by
  obtain ⟨A, hA⟩ := P.2 (t + 1) (by linarith)
  rw [← hA]
  exact (A.interior_data t ⟨ht, by linarith⟩).1

/-- Restriction to a compact time interval supplies the homotopy. -/
theorem GlobalHeat.homotopic (P : GlobalHeat g h f u) (t : ℝ) (ht : 0 ≤ t) :
    f.Homotopic (u t) := by
  obtain ⟨A, hA⟩ := P.2 (t + 1) (by linarith)
  rw [← hA]
  exact A.same_class t ⟨ht, by linarith⟩

variable [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace M]

/-- Energy is nonincreasing on the whole half-line. -/
theorem GlobalHeat.energy (P : GlobalHeat g h f u) {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) :
    mapEnergy g h (u t) ≤ mapEnergy g h (u a) := by
  obtain ⟨Q, hQ⟩ := P.arc ha (show 0 < t - a + 1 by linarith)
  have he := Q.energy_le (t - a) ⟨sub_nonneg.mpr ht, by linarith⟩
  rwa [hQ, sub_add_cancel] at he

end RicciFlow.HarmonicMaps

end

/-! # A bound after one unit and all later derivatives -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {u : ℝ → C(M, N)}

local instance trajectoryMeasurable : MeasurableSpace M := borel M
local instance trajectoryBorel : BorelSpace M := ⟨rfl⟩

/-- One unit of scalar heat turns the energy budget into a bound at every
point, uniformly over all sufficiently late times. -/
theorem GlobalHeat.density_bound (P : GlobalHeat g h f u) (hk : NonpositiveSectional h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 1, ∀ x, mapDensity g h (u t) x ≤ C := by
  obtain ⟨K, _, ctl⟩ := density_control g h hk
  obtain ⟨B, hB, hv⟩ := scalar_majorant g
  refine ⟨max 0 (Real.exp (2 * K) * (B * mapEnergy g h f)), le_max_left _ _, ?_⟩
  intro t ht x
  have ha := sub_pos.mpr ht
  have hs := P.slice _ ha
  obtain ⟨Q, hQ⟩ := P.arc ha.le (show (0 : ℝ) < 2 by norm_num)
  have hw := smooth_density g h hs
  obtain ⟨v, hv', hi, hend⟩ := hv ⟨_, hw.continuous⟩ hw (mapDensity_nonneg g h _)
  have hc := density_comparison g zero_le_one _ _
    (ctl Q hs 1 ⟨zero_lt_one, by norm_num⟩ zero_le_one) hv'
    (fun y => by rw [Q.initial, hi]; exact le_rfl) x
  rw [hQ, add_sub_cancel, mul_one] at hc
  have hE := P.energy (a := 0) le_rfl ha.le
  rw [P.1 0 le_rfl] at hE
  exact hc.trans (le_trans (mul_le_mul_of_nonneg_left
    ((hend x).trans (mul_le_mul_of_nonneg_left hE hB)) (Real.exp_pos _).le)
    (le_max_right _ _))

variable [CompactSpace N]

/-- A common restart duration turns a late gradient bound into all spatial
orders at the same late times, for any sequence in that time range. -/
theorem GlobalHeat.spatial_bounds (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    (reg : ShortSmoothing g h) :
    ∃ T > (1 : ℝ), ∀ s : ℕ → ℝ, (∀ j, T < s j) → SpatialBounds E F (u ∘ s) := by
  obtain ⟨C, hc, cap⟩ := P.density_bound hk
  obtain ⟨b, hb, solve⟩ := reg C hc
  refine ⟨1 + b / 2, lt_add_of_pos_right _ (half_pos hb), fun s hs => ?_⟩
  let a := fun j => s j - b / 2
  have ha (j) : 1 < a j := lt_sub_iff_add_lt.mpr (hs j)
  have hpos (j) := zero_lt_one.trans (ha j)
  have hs' (j) := P.slice _ (hpos j)
  obtain ⟨Q, hQ⟩ := solve (u ∘ a) hs' (fun j => cap _ (ha j))
  have he : (fun j => (Q j).u (b / 2)) = u ∘ s := by
    funext j
    obtain ⟨R, hR⟩ := P.arc (hpos j).le hb
    have hm : b / 2 ∈ Icc 0 b := ⟨(half_pos hb).le, (half_lt_self hb).le⟩
    rw [(Q j).unique R (hs' j) hb hb _ hm hm, hR]
    simp only [comp_apply, a, add_sub_cancel]
  rwa [he] at hQ

end RicciFlow.HarmonicMaps

end

/-! # A minimum at the initial time -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}

/-- A harmonic map gives a solution constant in time. -/
theorem stationary_arc (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (ht : ∀ x, mapTension g h f x = 0) (c : ℝ) :
    ∃ Q : HeatArc g h f c, ∀ t, Q.u t = f := by
  refine ⟨⟨fun _ => f, rfl, (f.continuous.comp continuous_snd).continuousOn, ?_,
    fun p _ => (hf.comp contMDiff_snd) p, ?_⟩, fun _ => rfl⟩
  · exact ((hf.continuous_tangentMap (by simp)).comp continuous_snd).continuousOn
  · intro t _ x
    rw [ht, mfderiv_const]
    rfl

variable [CompactSpace N] [CompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]

/-- The initial slice at a smooth minimum is harmonic too. Each interior
slice is stationary by dissipation and uniqueness, hence equals the right
endpoint. Pass back to zero using just continuity. -/
theorem HeatArc.minimum_initial (P : HeatArc g h f b) (hb : 0 < b)
    (hm : ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
      mapEnergy g h f ≤ mapEnergy g h w) :
    ∀ x, mapTension g h f x = 0 := by
  have H (t : ℝ) (ht : t ∈ Ioo 0 b) : P.u b = P.u t := by
    have hd := sub_pos.mpr ht.2
    have hs := (P.interior_data t ht).1
    obtain ⟨Q, hq⟩ := P.window (d := b - t) ht.1.le (by linarith)
    obtain ⟨S, hs'⟩ := stationary_arc hs (P.harmonic_inside t ht hm) (b - t)
    have he := Q.unique S hs hd hd _ (right_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le)
    rwa [hq, sub_add_cancel, hs'] at he
  have hi : f = P.u b := by
    have : (0 : ℝ) ∈ closure (Ioo 0 b) := by
      rw [closure_Ioo hb.ne]
      exact left_mem_Icc.mpr hb.le
    let := mem_closure_iff_nhdsWithin_neBot.mp this
    ext x
    have hc : ContinuousOn (fun t => P.u t x) (Icc 0 b) :=
      P.joint.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ h => ⟨h, mem_univ _⟩)
    have ht : Tendsto (fun t => P.u t x) (𝓝[Ioo 0 b] 0) (𝓝 (f x)) := by
      have hh : Tendsto (fun t => P.u t x) (𝓝[Ioo 0 b] 0) (𝓝 (P.u 0 x)) :=
        (hc _ (left_mem_Icc.mpr hb.le)).mono Ioo_subset_Icc_self
      rwa [P.initial] at hh
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact DFunLike.congr_fun (H t ht) x
  obtain ⟨t, ht⟩ := exists_between hb
  rw [hi, H t ht]
  exact P.harmonic_inside t ht hm

end RicciFlow.HarmonicMaps

end

/-! # Transporting a chosen logarithm along a family of paths -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]

omit [CompactSpace N] [NeZero (Module.finrank ℝ F)] in
/-- A family of paths with fixed starting feet lifts continuously from a
prescribed logarithm. The final logarithm does not change for a constant path. -/
theorem continue_log (hp : EndpointCover h) {X : Type*} [TopologicalSpace X]
    {y : X → N} (hy : Continuous y) {γ : unitInterval × X → N} (hc : Continuous γ)
    {w : X → F} (hw : Continuous (fun x => (⟨y x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)))
    (h0 : ∀ x, γ (0, x) = expMap h (y x) (w x)) :
    ∃ V : X → F, Continuous (fun x => (⟨y x, V x⟩ : TangentBundle 𝓘(ℝ, F) N)) ∧
      (∀ x, expMap h (y x) (V x) = γ (1, x)) ∧
      ∀ x, (∀ s, γ (s, x) = γ (0, x)) → V x = w x := by
  let c := fun x => (⟨fun t => γ (t, x),
    hc.comp (continuous_id.prodMk continuous_const)⟩ : C(unitInterval, N))
  let U := fun x => (hp.1 (y x)).liftPath (c x) (w x) (h0 x)
  let L := fun z : unitInterval × X =>
    (⟨y z.2, U z.2 z.1⟩ : TangentBundle 𝓘(ℝ, F) N)
  let A : C(unitInterval × X, N × N) :=
    ⟨fun z => (y z.2, γ z), (hy.comp continuous_snd).prodMk hc⟩
  have he (x) : expMap h (y x) ∘ (U x) = c x :=
    (hp.1 (y x)).liftPath_lifts (c x) (w x) (h0 x)
  have hl : endpointMap h ∘ L = A := funext fun z => Prod.ext rfl (congrFun (he z.2) z.1)
  have hi (x) : U x 0 = w x := (hp.1 (y x)).liftPath_zero (c x) (w x) (h0 x)
  have hinit : Continuous (fun x => L (0, x)) := hw.congr fun x =>
    congrArg (fun a => (⟨y x, a⟩ : TangentBundle 𝓘(ℝ, F) N)) (hi x).symm
  have hL : Continuous L := hp.2.isLocalHomeomorph.continuous_lift
    (T2Space.isSeparatedMap _) A hl hinit fun x =>
      (FiberBundle.continuous_totalSpaceMk F (TangentSpace 𝓘(ℝ, F)) (y x)).comp
        (U x).continuous
  refine ⟨fun x => U x 1, hL.comp (continuous_const.prodMk continuous_id),
    fun x => congrFun (he x) 1, ?_⟩
  intro x hconst
  have hu : (U x : unitInterval → TangentSpace 𝓘(ℝ, F) (y x)) = fun _ => w x :=
    (hp.1 (y x)).eq_of_comp_eq (U x).continuous continuous_const
      ((he x).trans (funext fun t => (hconst t).trans (h0 x))) 0 (hi x)
  exact congrFun hu 1

end RicciFlow.HarmonicMaps

end

/-! # Following a smooth family of endpoints -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Fix a comparison map v. For a smooth family of moving endpoints, lift
the whole family from the prescribed branch at time a. -/
theorem moving_log (hp : EndpointCover h) {v : M → N}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (uncurry U))
    (a : ℝ) (w : M → F)
    (hw : Continuous (fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)))
    (he : ∀ x, expMap h (v x) (w x) = U a x) :
    ∃ V : ℝ → M → F, V a = w ∧ (∀ t x, expMap h (v x) (V t x) = U t x) ∧
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F).tangent ∞
        (fun z : ℝ × M => (⟨v z.2, V z.1 z.2⟩ : TangentBundle 𝓘(ℝ, F) N)) := by
  let γ := fun z : unitInterval × (ℝ × M) => U (a + z.1.val * (z.2.1 - a)) z.2.2
  have hc : Continuous γ := hu.continuous.comp ((continuous_const.add
    ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_fst.comp continuous_snd).sub continuous_const))).prodMk
      (continuous_snd.comp continuous_snd))
  have h0 (p : ℝ × M) : γ (0, p) = expMap h (v p.2) (w p.2) := by simp [γ, he]
  obtain ⟨W, hW, h1, hconst⟩ := continue_log hp (hy := hv.continuous.comp continuous_snd)
    hc (w := w ∘ Prod.snd) (hw.comp continuous_snd) h0
  let L := fun z : ℝ × M => (⟨v z.2, W z⟩ : TangentBundle 𝓘(ℝ, F) N)
  have hend (p : ℝ × M) : expMap h (v p.2) (W p) = U p.1 p.2 := by
    simpa [γ] using h1 p
  refine ⟨curry W, funext fun x => hconst (a, x) (by intro t; simp [γ]),
    fun t x => hend (t, x), ?_⟩
  have hl : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
      (endpointMap h ∘ L) := by
    have eq : endpointMap h ∘ L = fun z => (v z.2, U z.1 z.2) :=
      funext fun z => Prod.ext rfl (hend z)
    rw [eq]
    exact (hv.comp contMDiff_snd).prodMk hu
  intro z
  have hi := hp.2 (L z)
  apply (hi.contMDiffAt_localInverse.comp z (hl z)).congr_of_eventuallyEq
  exact (hi.localInverse_eventuallyEq_left.comp_tendsto (hW.tendsto z)).symm

end RicciFlow.HarmonicMaps

end

/-! # Turning around a lifted geodesic -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Reverse the lifted geodesic so that the supporting line starts at
the moving map. The parameter on each geodesic is affine. -/
theorem reverse_log (hp : EndpointCover h) (v : M → N) (w : M → F)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F).tangent ∞
      (fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N))) :
    let U := fun (s : ℝ) x => expMap h (v x) ((1 - s) • w x)
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (uncurry U) ∧
      (∀ x, IsGeodesic h (fun s => U s x)) ∧ U 1 = v := by
  intro U
  refine ⟨?_, ?_, ?_⟩
  · have ha : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s : ℝ => 1 - s) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.sub contDiff_id)
    let L := fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)
    have hs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F).tangent ∞
        (fun z : ℝ × M => TotalSpace.mk' F (L z.2).1 ((1 - z.1) • (L z.2).2)) := by
      exact ContMDiff.smul_bundle (s := fun z : ℝ × M => (L z.2).2)
        (ha.comp contMDiff_fst) (hw.comp contMDiff_snd)
    exact contMDiff_snd.comp (hp.2.contMDiff.comp hs)
  · intro x
    let c := maximalGeodesic h (v x) (w x)
    have he : (fun s => U s x) = (fun s : ℝ => c (-1 * s + 1)) := by
      funext s
      rw [show -1 * s + 1 = 1 - s by ring]
      exact expMap_smul h _ _ _
    rw [he]
    have hc : IsGeodesic h c := (launch_data h _ _).2.1
    exact fun t => hasGeodesicEquationAt_comp_affine (c := -1) (d := 1) (hc _)
  · funext x
    simp only [U, sub_self, zero_smul]
    exact expMap_zero h _

end RicciFlow.HarmonicMaps

end

/-! # The derivative of half the squared lifted length -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The derivative of half the lifted squared length pairs the velocity of
the moving endpoint with the outward radial velocity. This works past a cut point
since a lift, rather than a minimizing branch of the logarithm, has been fixed. -/
theorem log_rate (hk : NonpositiveSectional h) (y : N) {γ : ℝ → N}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ γ)
    {k : ℝ → F} {r : ℝ} (hc : ContinuousAt k r)
    (he : (fun s => expMap h y (k s)) =ᶠ[𝓝 r] γ) :
    let c := fun s : ℝ => expMap h y ((1 - s) • k r)
    let v := (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) c 0 (1 : ℝ) : F)
    let w := mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ r (1 : ℝ)
    HasDerivAt (fun s => h.inner y (k s) (k s) / 2) (-(h.inner (γ r) v w)) r := by
  intro c v w
  let p := fun u : F => expMap h y u
  have hi := exp_local h hk y (k r)
  have hpk : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F) ∞ (p ∘ k) r := (hγ r).congr_of_eventuallyEq he
  have hs : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, F) ∞ k r :=
    (hi.contMDiffAt_localInverse.comp r hpk).congr_of_eventuallyEq
      (hi.localInverse_eventuallyEq_left.comp_tendsto hc).symm
  have hd := (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt
  let B : F →L[ℝ] F →L[ℝ] ℝ := h.inner y
  have hd' : HasDerivAt (fun s => B (k s) (k s)) _ r :=
    (B.hasFDerivAt.comp_hasDerivAt r hd).clm_apply hd
  let A : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) p (k r)
  have hm := ((exp_data h).2.2 y).mdifferentiable (by simp)
  have hw : A (deriv k r) = (w : F) := by
    have hchain := mfderiv_comp r (g := p) (f := k) (hm _) (hs.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hchain
    have he' : p ∘ k =ᶠ[𝓝 r] γ := he
    exact DFunLike.congr_fun (hchain.symm.trans (he'.mfderiv_eq
      (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, F)))) (1 : ℝ)
  have hv : v = -(A (k r)) := by
    let a := fun s : ℝ => (1 - s) • k r
    have ha : HasDerivAt a (-(k r)) 0 := by
      simpa only [neg_smul, one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).const_sub 1).smul_const (k r))
    have hd₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, F) a 0 :=
      mdifferentiableAt_iff_differentiableAt.mpr ha.differentiableAt
    have heq := mfderiv_comp 0 (g := p) (f := a) (hm _) hd₁
    have he₁ := DFunLike.congr_fun heq (1 : ℝ)
    rw [mfderiv_eq_fderiv, show a 0 = k r by simp [a]] at he₁
    refine he₁.trans ?_
    change A (deriv a 0) = _
    rw [ha.deriv, map_neg]
  have hg : h.inner (p (k r)) (A (k r)) (A (deriv k r)) = B (k r) (deriv k r) :=
    gauss_lemma h y (v := k r) (w := deriv k r) (by rw [(exp_data h).1]; trivial)
  let G := fun (z : N) (a b : F) => h.inner z a b
  have heq : h.inner (γ r) v w = -B (k r) (deriv k r) := by
    let C : F →L[ℝ] F →L[ℝ] ℝ := h.inner (γ r)
    change C v w = _
    rw [hv, map_neg, ← hg]
    change -(C (A (k r)) w) = _
    exact congrArg Neg.neg (congrArg₂ (fun z b => G z (A (k r)) b) he.eq_of_nhds hw).symm
  rw [heq, neg_neg]
  have hh := hd'.div_const 2
  convert hh using 1
  have hsym : B (deriv k r) (k r) = B (k r) (deriv k r) :=
    h.symm y (deriv k r) (k r)
  dsimp only [comp_apply]
  rw [hsym]
  ring

end RicciFlow.HarmonicMaps

end

/-! # A supporting line with a moving initial endpoint -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

local instance supportPairMeasurable : MeasurableSpace M := borel M
local instance supportPairBorel : BorelSpace M := ⟨rfl⟩

/-- A variation starting at the moving map and ending at the competitor.
The linear term becomes a pairing after integration. The constant factor
allows a change of time in the heat equation. -/
theorem integrated_support (hk : NonpositiveSectional h) {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (uncurry U))
    (hg : ∀ x, IsGeodesic h (fun t => U t x)) {c : ℝ} (hc : 0 ≤ c)
    (d : C(M, ℝ)) (hd : ∀ x, d x = -c * h.inner (U 0 x)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ)) (mapTension g h (U 0) x)) :
    (∫ x, d x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤
      c * (mapEnergy g h (U 1) - mapEnergy g h (U 0)) := by
  obtain ⟨Z, hz⟩ := first_variation g h hu
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hi (t : ℝ) : Integrable (mapDensity g h (U t)) μ :=
    (density_continuous g h ((variation_slice hu t).of_le (by simp)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (divergenceG g Z) μ :=
    (divergence_g_contMDiff g Z).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd' : Integrable d μ :=
    d.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H (x : M) : d x ≤
      c * ((mapDensity g h (U 1) x - mapDensity g h (U 0) x) - divergenceG g Z x) := by
    rw [hd, neg_mul, ← mul_neg, ← hz]
    exact mul_le_mul_of_nonneg_left (by linarith only [density_support g h hk hu hg x]) hc
  have ha := (hi 1).sub (hi 0)
  have hb := integral_mono hd' ((ha.sub hj).const_mul c) H
  rw [integral_const_mul] at hb
  have eq := integral_sub ha hj
  simp only [Pi.sub_apply] at eq hb
  rw [eq, integral_sub (hi 1) (hi 0),
    show (∫ x, divergenceG g Z x ∂μ) = 0 from integral_divergence_eq_zero_of_compact g Z,
    sub_zero] at hb
  exact hb

end RicciFlow.HarmonicMaps

end

/-! # Velocity on the open half-line -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}

/-- Logarithmic time covers the open half-line and avoids any extension
argument at time zero. -/
theorem GlobalHeat.exp_path (P : GlobalHeat g h f u) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞
      (fun z : ℝ × M => u (Real.exp z.1) z.2) := by
  have he : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ Real.exp :=
    contMDiff_iff_contDiff.mpr Real.contDiff_exp
  intro p
  exact (P.smooth (Real.exp p.1, p.2) (Real.exp_pos _)).comp p
    (((he.comp contMDiff_fst).prodMk contMDiff_snd) p)

/-- Velocity in logarithmic time. -/
theorem GlobalHeat.exp_velocity (P : GlobalHeat g h f u) (t : ℝ) (x : M) :
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => u (Real.exp s) x) t (1 : ℝ) : F) =
      Real.exp t • (mapTension g h (u (Real.exp t)) x : F) := by
  let γ : ℝ → N := fun r => u r x
  have hd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, F) γ (Real.exp t) :=
    ((P.smooth (Real.exp t, x) (Real.exp_pos t)).comp (Real.exp t)
      ((contMDiff_id.prodMk contMDiff_const) _)).mdifferentiableAt (by simp)
  have he := mfderiv_comp t (g := γ) (f := Real.exp) hd
    (mdifferentiableAt_iff_differentiableAt.mpr Real.differentiableAt_exp)
  have h1 := DFunLike.congr_fun he (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h1
  refine h1.trans ?_
  let A : ℝ →L[ℝ] F := mfderiv 𝓘(ℝ) 𝓘(ℝ, F) γ (Real.exp t)
  have hv : A 1 = (mapTension g h (u (Real.exp t)) x : F) :=
    P.equation _ (Real.exp_pos t) x
  change A (deriv Real.exp t) = _
  rw [(Real.hasDerivAt_exp t).deriv, ← hv]
  have hm := map_smul A (Real.exp t) (1 : ℝ)
  rw [smul_eq_mul, mul_one] at hm
  exact hm

end RicciFlow.HarmonicMaps

end

/-! # Pairing the lifted displacement with the heat velocity -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}
variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]

/-- At a fixed spatial point, read the time derivative using the reverse
geodesic. The factor exp t comes from the change of time. -/
theorem GlobalHeat.pair_rate (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    (t : ℝ) (v : M → N) (V : ℝ → M → F)
    (he : ∀ s x, expMap h (v x) (V s x) = u (Real.exp s) x)
    (hc : Continuous (fun z : ℝ × M =>
      (⟨v z.2, V z.1 z.2⟩ : TangentBundle 𝓘(ℝ, F) N))) (x : M) :
    let U := fun (s : ℝ) y => expMap h (v y) ((1 - s) • V t y)
    HasDerivAt (fun s => h.inner (v x) (V s x) (V s x) / 2)
      (-Real.exp t * h.inner (U 0 x) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ))
        (mapTension g h (U 0) x)) t := by
  intro U
  have hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ (fun r => u (Real.exp r) x) :=
    P.exp_path.comp (contMDiff_id.prodMk contMDiff_const)
  have hc' : Continuous (fun s => V s x) :=
    ((FiberBundle.totalSpaceMk_isEmbedding F (TangentSpace 𝓘(ℝ, F)) (v x)).continuous_iff
      (f := fun s => V s x)).mpr
      (hc.comp (continuous_id.prodMk continuous_const))
  have h1 := log_rate hk (v x) hγ (hc'.continuousAt (x := t))
    (Eventually.of_forall fun s => he s x)
  refine h1.congr_deriv ?_
  have h0 : U 0 = ⇑(u (Real.exp t)) := by
    funext y
    simp only [U, sub_zero, one_smul, he]
  let a : F := mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ)
  let B : F →L[ℝ] ℝ := h.inner (u (Real.exp t) x) a
  let G := fun (w : M → N) => h.inner (w x) a (mapTension g h w x)
  change -(B _) = -Real.exp t * G (U 0)
  rw [h0, P.exp_velocity, neg_mul]
  let b : F := mapTension g h (u (Real.exp t)) x
  exact congrArg Neg.neg (map_smul B (Real.exp t) b)

end RicciFlow.HarmonicMaps

end

/-! # Differentiate the integrated half square -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

local instance liftCostMeasurable : MeasurableSpace M := borel M
local instance liftCostBorel : BorelSpace M := ⟨rfl⟩

/-- The integrated half square of a specified lift. The definition needs no
distance on the universal cover. We apply it to continuous sections. -/
def liftCost (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (v : M → N) (w : M → F) : ℝ :=
  ∫ x, h.inner (v x) (w x) (w x) / 2 ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g

omit [FiniteDimensional ℝ F] in
/-- Norm squares vary smoothly even when the base map is nonconstant. -/
theorem cost_derivative {v : M → N} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v)
    (V : ℝ → M → F) (hV : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F).tangent ∞
      (fun z : ℝ × M => (⟨v z.2, V z.1 z.2⟩ : TangentBundle 𝓘(ℝ, F) N))) (t : ℝ) :
    ∃ d : C(M, ℝ), HasDerivAt (fun s => liftCost g h v (V s))
      (∫ x, d x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) t ∧
      ∀ x, HasDerivAt (fun s => h.inner (v x) (V s x) (V s x) / 2) (d x) t := by
  let Y : (p : ℝ × M) → TangentSpace 𝓘(ℝ, F) (v p.2) := fun p => V p.1 p.2
  have hu := contMDiffOn_univ.mp (smooth_pair h (V := Y) (W := Y)
    (hv.comp contMDiff_snd) hV.contMDiffOn hV.contMDiffOn)
  have H : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M => h.inner (v p.2) (Y p) (Y p) / 2) := by
    simp only [div_eq_mul_inv]
    exact hu.mul (contMDiff_const (c := (2 : ℝ)⁻¹))
  let e : ℝ → C(M, ℝ) := fun s =>
    ⟨fun x => h.inner (v x) (V s x) (V s x) / 2,
      H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨d, hd, he⟩ := smooth_uniform_derivative (e := e) H t
  refine ⟨d, ?_, he⟩
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact (integrateDensity μ).hasFDerivAt.comp_hasDerivAt t hd

end RicciFlow.HarmonicMaps

end

/-! # Differential inequality for lifted distance -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}
variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]
variable [CompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]

/-- Differential form of the comparison. A single smooth lift is used
throughout. The endpoint need not lie off the cut locus. -/
theorem GlobalHeat.lift_variation (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {v : M → N} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (V : ℝ → M → F)
    (hV : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F).tangent ∞
      (fun z : ℝ × M => (⟨v z.2, V z.1 z.2⟩ : TangentBundle 𝓘(ℝ, F) N)))
    (he : ∀ s x, expMap h (v x) (V s x) = u (Real.exp s) x) (t : ℝ) :
    ∃ d, HasDerivAt (fun s => liftCost g h v (V s)) d t ∧
      d ≤ Real.exp t * (mapEnergy g h v - mapEnergy g h (u (Real.exp t))) := by
  obtain ⟨d, hd, hx⟩ := cost_derivative (g := g) (h := h) hv V hV t
  let U := fun (s : ℝ) (y : M) => expMap h (v y) ((1 - s) • V t y)
  have h0 : U 0 = ⇑(u (Real.exp t)) := by
    funext x
    simp only [U, sub_zero, one_smul, he]
  obtain ⟨hs, hg, h1⟩ := reverse_log (endpoint_cover h hk) v (V t)
    (hV.comp (contMDiff_const.prodMk contMDiff_id))
  refine ⟨_, hd, ?_⟩
  have hi := integrated_support (g := g) (U := U) hk hs hg (Real.exp_pos t).le d
    (fun x => (hx x).unique (P.pair_rate hk t v V he hV.continuous x))
  change U 1 = v at h1
  rwa [h0, h1] at hi

end RicciFlow.HarmonicMaps

end

/-! # Comparison in logarithmic time -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

/-- Use the final energy as a constant lower bound before integrating in
logarithmic time. No derivative of the energy is needed here. -/
theorem cost_clock (A : ℝ → ℝ) (c a b : ℝ) (ha : 0 < a) (hb : a ≤ b)
    (hd : ∀ s, Real.exp s ≤ b → ∃ d, HasDerivAt A d s ∧ d ≤ -Real.exp s * c) :
    A (Real.log b) + (b - a) * c ≤ A (Real.log a) := by
  have hb' := ha.trans_le hb
  have hab := Real.log_le_log ha hb
  let G := fun r => A r + Real.exp r * c
  have hD (r : ℝ) (hr : r ∈ Icc (Real.log a) (Real.log b)) :
      DifferentiableAt ℝ G r ∧ deriv G r ≤ 0 := by
    have hle := Real.exp_le_exp.mpr hr.2
    rw [Real.exp_log hb'] at hle
    obtain ⟨d, h, h'⟩ := hd r hle
    have hg : HasDerivAt G (d + Real.exp r * c) r :=
      h.add ((Real.hasDerivAt_exp r).mul_const c)
    refine ⟨hg.differentiableAt, ?_⟩
    rw [hg.deriv]
    linarith
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc (Real.log a) (Real.log b))
    (fun s hs => (hD s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hD s (interior_subset hs)).1.differentiableWithinAt)
    (fun s hs => (hD s (interior_subset hs)).2)
  have h := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [G, Real.exp_log ha, Real.exp_log hb'] at h
  linarith

end RicciFlow.HarmonicMaps

end

/-! # The comparison between two positive times -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}
variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]
variable [CompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]

/-- Compare a positive-time solution with a fixed competitor. Propagate a
specified initial lift, with no assumption that it minimizes the length. -/
theorem GlobalHeat.lift_estimate (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {v : M → N} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) {a : ℝ} (ha : 0 < a)
    (w : M → F) (hw : Continuous (fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)))
    (he : ∀ x, expMap h (v x) (w x) = u a x) (hb : a ≤ b) :
    ∃ z : M → F, Continuous (fun x => (⟨v x, z x⟩ : TangentBundle 𝓘(ℝ, F) N)) ∧
      (∀ x, expMap h (v x) (z x) = u b x) ∧
      liftCost g h v z + (b - a) * (mapEnergy g h (u b) - mapEnergy g h v) ≤
        liftCost g h v w := by
  obtain ⟨V, h0, hend, hV⟩ := moving_log (U := fun s => u (Real.exp s))
    (endpoint_cover h hk) hv P.exp_path (Real.log a) w hw
    (by rw [Real.exp_log ha]; exact he)
  refine ⟨V (Real.log b), hV.continuous.comp (continuous_const.prodMk continuous_id),
    fun x => by simpa only [Real.exp_log (ha.trans_le hb)] using hend (Real.log b) x, ?_⟩
  rw [← h0]
  refine cost_clock (fun s => liftCost g h v (V s)) _ a b ha hb ?_
  intro s hs
  obtain ⟨d, hd, hle⟩ := P.lift_variation hk hv V hV hend s
  refine ⟨d, hd, hle.trans ?_⟩
  rw [neg_mul, ← mul_neg, neg_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (P.energy (Real.exp_pos s).le hs) _)
    (Real.exp_pos s).le

end RicciFlow.HarmonicMaps

end

/-! # Energy of the full trajectory -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}
variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]
variable [CompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]

/-- The constant comes from one lift at time one. A comparison with this
fixed competitor is valid at every later time. -/
theorem GlobalHeat.energy_tail (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {v : C(M, N)} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (hfv : f.Homotopic v) :
    ∃ C : ℝ, ∀ t ≥ 1, (t - 1) * (mapEnergy g h (u t) - mapEnergy g h v) ≤ C := by
  obtain ⟨H⟩ := hfv.symm.trans (P.homotopic 1 zero_le_one)
  have hz : Continuous (fun x => (⟨v x, 0⟩ : TangentBundle 𝓘(ℝ, F) N)) :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, F) : N → Type _) (n := ∞)
      (IB := 𝓘(ℝ, F))).continuous.comp v.continuous
  obtain ⟨w, hw, he, _⟩ := continue_log (endpoint_cover h hk) v.continuous
    (γ := H) H.continuous (w := fun _ => 0) hz (fun x => by rw [H.apply_zero]; exact
      (expMap_zero h _).symm)
  refine ⟨liftCost g h v w, fun t ht => ?_⟩
  obtain ⟨z, _, _, hle⟩ := P.lift_estimate hk hv zero_lt_one w hw
    (fun x => (he x).trans (H.apply_one x)) ht
  have hn : 0 ≤ liftCost g h v z :=
    integral_nonneg fun x => div_nonneg (metric_inner_self_nonneg h _ _) (by norm_num)
  exact (le_add_of_nonneg_left hn).trans hle

/-- The energy tends to the minimum along the whole trajectory. -/
theorem GlobalHeat.energy_limit (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {v : C(M, N)} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (hfv : f.Homotopic v)
    (hm : ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
      mapEnergy g h v ≤ mapEnergy g h w) :
    Tendsto (fun t => mapEnergy g h (u t)) atTop (𝓝 (mapEnergy g h v)) := by
  obtain ⟨C, hC⟩ := P.energy_tail hk hv hfv
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact ha.trans_le (hm _ ((P.slice t ht).of_le (by simp)) (P.homotopic t ht.le))
  · let δ := b - mapEnergy g h v
    have hd : 0 < δ := sub_pos.mpr hb
    filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (C / δ + 1)] with t ht ht'
    have hlt := (div_lt_iff₀ hd).mp (show C / δ < t - 1 by linarith)
    have h := lt_of_le_of_lt (hC t ht.le) hlt
    exact (sub_lt_sub_iff_right _).mp (lt_of_mul_lt_mul_left h (by linarith))

end RicciFlow.HarmonicMaps

end

/-! # The chord observed along a geodesic -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- A fixed smooth observation of the target turns every lifted geodesic
length into an upper bound on a Euclidean chord. -/
theorem chord_bound [NeZero (Module.finrank ℝ F)] (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)
    {e : N → B} (he : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (y : N) (w : F),
      ‖e (expMap h y w) - e y‖ ^ 2 ≤ D * h.inner y w w := by
  obtain ⟨D, hD, hv⟩ := embedding_bound h he
  refine ⟨D, hD, fun y w => ?_⟩
  let c := maximalGeodesic h y w
  let f := e ∘ c
  let Q := D * h.inner y w w
  have hq : 0 ≤ Q := mul_nonneg hD (metric_inner_self_nonneg h _ _)
  obtain ⟨hc, hg, hi⟩ := launch_data h y w
  have hf : Differentiable ℝ f :=
    (contMDiff_iff_contDiff.mp (he.comp hc)).differentiable (by simp)
  have hd (s : ℝ) : ‖deriv f s‖ ≤ Real.sqrt Q := by
    let a : F := mfderiv 𝓘(ℝ) 𝓘(ℝ, F) c s (1 : ℝ)
    have hv' : deriv f s = pushVector e (c s) a :=
      (model_speed f s).symm.trans (image_velocity he hc s)
    have hs : h.inner (c s) a a = h.inner y w w := by
      refine (HopfRinow.geodesic_speed_constant h hg (hc.of_le (by simp)) s 0).trans ?_
      exact congrArg₂ (fun (z : N) (b : F) => h.inner z b b) (maximalGeodesic_zero h y w) hi
    rw [hv']
    exact Real.le_sqrt_of_sq_le ((hv _ _).trans (le_of_eq (congrArg (D * ·) hs)))
  have hh := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => hf s) (fun s _ => hd s) (mem_univ (0 : ℝ)) (mem_univ 1)
  have h0 : c 0 = y := maximalGeodesic_zero h y w
  have h1 : c 1 = expMap h y w := rfl
  simp only [f, comp_apply, h0, h1, sub_zero, norm_one, mul_one] at hh
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hq)

end RicciFlow.HarmonicMaps

end

/-! # A continuous test that distinguishes maps -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

local instance chordMeasurable : MeasurableSpace M := borel M
local instance chordBorel : BorelSpace M := ⟨rfl⟩

variable [CompactSpace N] [NeZero (Module.finrank ℝ F)] [Nonempty N]

/-- A continuous scalar function of the map that vanishes only at v.
The estimate holds for every continuous lift from v to the argument,
with a constant independent of that lift. -/
theorem separating_cost (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (v : C(M, N)) :
    ∃ (q : C(M, N) → ℝ) (C : ℝ), Continuous q ∧ 0 < C ∧
      (∀ u, 0 ≤ q u) ∧ (∀ u, q u = 0 → u = v) ∧
      ∀ (u : C(M, N)) (w : M → F),
        Continuous (fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)) →
        (∀ x, expMap h (v x) (w x) = u x) → q u ≤ C * liftCost g h v w := by
  obtain ⟨n, e, r, _, he, _, _, _, _, _, hre⟩ :=
    exists_compact_embedding_and_retraction (E := F) (M := N)
  obtain ⟨D, hD, hh⟩ := chord_bound h he
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let H : C(C(M, N) × M, ℝ) := ⟨fun p => ‖e (p.1 p.2) - e (v p.2)‖ ^ 2,
    ((he.continuous.comp continuous_eval).sub
      (he.continuous.comp (v.continuous.comp continuous_snd))).norm.pow 2⟩
  let q := integrateDensity μ ∘ H.curry
  have hn (u : C(M, N)) (x : M) : 0 ≤ H.curry u x := sq_nonneg _
  refine ⟨q, 2 * (D + 1), (integrateDensity μ).continuous.comp H.curry.continuous,
    by positivity, fun u => integral_nonneg (hn u), ?_, ?_⟩
  · intro u hu
    ext x
    have hz : ‖e (u x) - e (v x)‖ ^ 2 = 0 := vanishing_density μ (hn u) hu x
    have h1 := congrArg r (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz)))
    rwa [hre, hre] at h1
  · intro u w hw he'
    let k := fun x => h.inner (v x) (w x) (w x) / 2
    have hc : Continuous k := ((square_continuous h).comp hw).div_const _
    have hi : Integrable k μ :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (H.curry u) μ :=
      (H.curry u).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ x, H.curry u x ∂μ) ≤ _ * ∫ x, k x ∂μ
    rw [← integral_const_mul]
    apply integral_mono hj (hi.const_mul _)
    intro x
    change ‖e (u x) - e (v x)‖ ^ 2 ≤ 2 * (D + 1) * (h.inner (v x) (w x) (w x) / 2)
    rw [← he']
    linarith only [hh (v x) (w x), metric_inner_self_nonneg h (v x) (w x)]

end RicciFlow.HarmonicMaps

end

/-! # Lifts for a neighborhood in the space of maps -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable [Nonempty N]

/-- An entire neighborhood of a given map has continuously chosen lifts
starting at that map. The constant path at the center lifts to zero. -/
theorem local_lifts (hp : EndpointCover h) (v : C(M, N)) :
    ∃ (U : Set C(M, N)) (_ : IsOpen U) (hv : v ∈ U) (W : U → M → F),
      Continuous (fun p : U × M => (⟨v p.2, W p.1 p.2⟩ : TangentBundle 𝓘(ℝ, F) N)) ∧
      (∀ u x, expMap h (v x) (W u x) = u.val x) ∧ (∀ x, W ⟨v, hv⟩ x = 0) := by
  obtain ⟨n, e, r, V, he, _, _, ho, hV, hr, hre⟩ :=
    exists_compact_embedding_and_retraction (E := F) (M := N)
  let A := fun p : C(M, N) × unitInterval × M =>
    e (v p.2.2) + (p.2.1 : ℝ) • (e (p.1 p.2.2) - e (v p.2.2))
  have hc : Continuous A := by
    have he' := he.continuous
    unfold A
    fun_prop
  have hk : {v} ×ˢ (univ : Set (unitInterval × M)) ⊆ A ⁻¹' V := by
    rintro ⟨u, s, x⟩ ⟨(rfl : u = v), _⟩
    simp only [mem_preimage, A, sub_self, smul_zero, add_zero]
    exact hV (mem_range_self _)
  obtain ⟨U, B, hU, _, hv, hB, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (ho.preimage hc) hk
  have hv' := hv (mem_singleton v)
  let i := fun p : unitInterval × U × M => (p.2.1.val, p.1, p.2.2)
  let γ := r ∘ A ∘ i
  have hγ : Continuous γ := hr.continuousOn.comp_continuous
    (hc.comp (show Continuous i by unfold i; fun_prop))
    (fun p => hsub (show i p ∈ U ×ˢ B from ⟨p.2.1.property, hB (mem_univ _)⟩))
  have hz : Continuous (fun x : U × M => (⟨v x.2, 0⟩ : TangentBundle 𝓘(ℝ, F) N)) :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, F) : N → Type _) (n := ∞)
      (IB := 𝓘(ℝ, F))).continuous.comp (v.continuous.comp continuous_snd)
  obtain ⟨L, hL, hend, hconst⟩ := continue_log hp (v.continuous.comp continuous_snd)
    hγ (w := fun _ => 0) hz (by
      intro x
      simp only [γ, i, A, comp_apply,
        show ((0 : unitInterval) : ℝ) = 0 by rfl, zero_smul, add_zero, hre]
      exact (expMap_zero h _).symm)
  refine ⟨U, hU, hv', curry L, hL, fun u x => ?_, fun x => ?_⟩
  · simpa [γ, i, A, hre] using hend (u, x)
  · apply hconst (⟨v, hv'⟩, x)
    intro s
    simp [γ, i, A]

end RicciFlow.HarmonicMaps

end

/-! # Nearby maps have lifts of small integrated cost -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

local instance smallLiftMeasurable : MeasurableSpace M := borel M
local instance smallLiftBorel : BorelSpace M := ⟨rfl⟩

variable [CompactSpace N] [Nonempty N]

/-- A uniformly nearby map admits a lift of arbitrarily small integrated
cost. Use continuity in the map space before integrating. -/
theorem small_lift (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hp : EndpointCover h) (v : C(M, N)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝 v, ∃ w : M → F,
      Continuous (fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)) ∧
      (∀ x, expMap h (v x) (w x) = u x) ∧ liftCost g h v w < δ := by
  obtain ⟨U, hU, hv, W, hW, he, hz⟩ := local_lifts hp v
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let A : C(U × M, ℝ) := ⟨fun p => h.inner (v p.2) (W p.1 p.2) (W p.1 p.2) / 2,
    ((square_continuous h).comp hW).div_const _⟩
  let B := fun u => liftCost g h v (W u)
  have hc : Continuous B := (integrateDensity μ).continuous.comp A.curry.continuous
  have h0 : B ⟨v, hv⟩ = 0 := by
    have hz' (x : M) :
        h.inner (v x) (W ⟨v, hv⟩ x) (W ⟨v, hv⟩ x) / 2 = 0 := by
      let b : F →L[ℝ] F →L[ℝ] ℝ := h.inner (v x)
      change b _ _ / 2 = _
      rw [hz, map_zero]
      exact zero_div _
    simp only [B, liftCost, hz', integral_zero]
  have H : ∀ᶠ u in 𝓝 (⟨v, hv⟩ : U), B u < δ :=
    (hc.tendsto _).eventually (gt_mem_nhds (h0.trans_lt hδ))
  have hi : Filter.map (Subtype.val : U → C(M, N)) (𝓝 ⟨v, hv⟩) = 𝓝 v :=
    hU.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨v, hv⟩ : U)
  rw [← hi]
  exact Filter.eventually_map.mpr (H.mono fun u hu =>
    ⟨W u, hW.comp (continuous_const.prodMk continuous_id), he u, hu⟩)

end RicciFlow.HarmonicMaps

end

/-! # Uniform convergence and energy on a common subsequence -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

open DifferentialGeometry.CheegerGromovCompactness

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable [Nonempty N]

/-- Keep the uniform convergence, as well as convergence of the energies,
in the compactness argument. Both conclusions use the same subsequence. -/
theorem uniform_slices [Nonempty M] (f₀ : C(M, N)) (u : ℕ → C(M, N))
    (hs : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (u j)) (hh : ∀ j, f₀.Homotopic (u j))
    {C : ℝ} (hb : ∀ j x, mapDensity g h (u j) x ≤ C) (hj : SpatialBounds E F u) :
    ∃ (σ : ℕ → ℕ) (v : C(M, N)), StrictMono σ ∧ f₀.Homotopic v ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧
      Tendsto (u ∘ σ) atTop (𝓝 v) ∧
      Tendsto (fun j => mapEnergy g h (u (σ j))) atTop (𝓝 (mapEnergy g h v)) := by
  obtain ⟨m, a, b, U, ha, _, _, ho, hu, hbs, hba⟩ :=
    exists_compact_embedding_and_retraction (E := E) (M := M)
  obtain ⟨n, e, r, V, he, _, _, hv, hV, hr, hre⟩ :=
    exists_compact_embedding_and_retraction (E := F) (M := N)
  let G := fun j => e ∘ u j ∘ b
  have hg (j : ℕ) : ContDiffOn ℝ ∞ (G j) U :=
    contMDiffOn_iff_contDiffOn.mp ((he.comp (hs j)).comp_contMDiffOn hbs)
  obtain ⟨σ, L, hσ, hL, hc⟩ := exists_cInf_subseq_on ho G hg (hj m n U ho b e hbs he)
  have ht := tendstoUniformlyOn_of_cPConvergence
    (hc (range a) (isCompact_range ha.continuous) hu 0)
  have hi (j : ℕ) (x : M) : G j (a x) = e (u j x) := by simp only [G, Function.comp_apply, hba]
  have hK := isCompact_range he.continuous
  have hm (x : M) : L (a x) ∈ V := by
    apply hV
    apply hK.isClosed.mem_of_tendsto (ht.tendsto_at (mem_range_self x))
    exact Eventually.of_forall fun j => ⟨u (σ j) x, (hi _ _).symm⟩
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (L ∘ a) :=
    fun x => ((contMDiffOn_iff_contDiffOn.mpr hL).contMDiffAt
      (ho.mem_nhds (hu (mem_range_self x)))).comp x (ha x)
  have hs' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (r ∘ L ∘ a) :=
    fun x => (hr.contMDiffAt (hv.mem_nhds (hm x))).comp x (hw x)
  let v : C(M, N) := ⟨r ∘ L ∘ a, hs'.continuous⟩
  refine ⟨σ, v, hσ, ?_, hs', ?_, energy_limit g h (fun j => hs (σ j)) (fun j => hb (σ j)) ?_⟩
  · obtain ⟨δ, hd, hsub⟩ := hK.exists_thickening_subset_open hv hV
    obtain ⟨j, hnear⟩ := (Metric.tendstoUniformlyOn_iff.mp ht δ hd).exists
    apply (hh (σ j)).trans
    apply homotopic_of_tube he.continuous hr.continuousOn hre hd hsub _ v (L ∘ a)
      hw.continuous (fun _ => rfl)
    intro x
    rw [← hi]
    exact hnear _ (mem_range_self x)
  · apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have him (x : M) : L (a x) ∈ range e :=
      hK.isClosed.mem_of_tendsto (ht.tendsto_at (mem_range_self x))
        (Eventually.of_forall fun j => ⟨u (σ j) x, (hi _ _).symm⟩)
    have hr' := hK.uniformContinuousOn_of_continuous (hr.continuousOn.mono hV)
    obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp hr' ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht δ hd] with j hj
    intro x
    have hn := hj (a x) (mem_range_self x)
    rw [hi] at hn
    have hy := hδ _ (him x) _ (mem_range_self _) hn
    rw [hre] at hy
    exact hy
  · intro p
    have hz := retract_tangent_limit ho hv ha hu hr (fun j => hg (σ j)) hL hc
      (fun j x => by rw [hi]; exact hV (mem_range_self _)) hm p
    have eq (j : ℕ) : r ∘ G (σ j) ∘ a = (u (σ j) : M → N) := by
      funext x
      simp only [Function.comp_apply, hi, hre]
    simp_rw [eq] at hz
    exact hz

end RicciFlow.HarmonicMaps

end

/-! # Precompactness at late times -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}
variable [CompactSpace N]
variable [CompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]

variable [Nonempty M] [Nonempty N]

/-- From any sequence of sufficiently late times one can extract a single
subsequence on which the maps and their energies converge. -/
theorem GlobalHeat.clusters (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    (reg : ShortSmoothing g h) :
    ∃ T > (1 : ℝ), ∀ s : ℕ → ℝ, (∀ j, T < s j) →
      ∃ (σ : ℕ → ℕ) (v : C(M, N)), StrictMono σ ∧ f.Homotopic v ∧
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧ Tendsto (u ∘ s ∘ σ) atTop (𝓝 v) ∧
        Tendsto (fun j => mapEnergy g h (u (s (σ j)))) atTop (𝓝 (mapEnergy g h v)) := by
  obtain ⟨C, _, hC⟩ := P.density_bound hk
  obtain ⟨T, hT, hS⟩ := P.spatial_bounds hk reg
  refine ⟨T, hT, fun s hs => ?_⟩
  have hp (j : ℕ) := zero_lt_one.trans (hT.trans (hs j))
  exact uniform_slices (g := g) (h := h) f (u ∘ s) (fun j => P.slice _ (hp j))
    (fun j => P.homotopic _ (hp j).le) (fun j => hC _ (hT.trans (hs j))) (hS s hs)

end RicciFlow.HarmonicMaps

end

/-! # From a return to all later times -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}
variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]
variable [CompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]

/-- Having returned arbitrarily close to a minimum, the flow eventually
stays small in every nonnegative test controlled by lifted cost. -/
theorem GlobalHeat.trap [Nonempty N] (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {v : C(M, N)} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v)
    (hm : ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
      mapEnergy g h v ≤ mapEnergy g h w)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hu : Tendsto (u ∘ s) atTop (𝓝 v))
    (q : C(M, N) → ℝ) (hn : ∀ y, 0 ≤ q y) {C : ℝ} (hC : 0 < C)
    (hq : ∀ (y : C(M, N)) (z : M → F),
      Continuous (fun x => (⟨v x, z x⟩ : TangentBundle 𝓘(ℝ, F) N)) →
      (∀ x, expMap h (v x) (z x) = y x) → q y ≤ C * liftCost g h v z) :
    Tendsto (q ∘ u) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le (hn _),
    fun ε hε => ?_⟩
  have hi := hu.eventually (small_lift g (endpoint_cover h hk) v (div_pos hε hC))
  obtain ⟨j, hj, w, hw, he, hs'⟩ := ((hs.eventually (eventually_gt_atTop 0)).and hi).exists
  filter_upwards [eventually_ge_atTop (s j)] with t ht
  obtain ⟨z, hz, h1, h⟩ := P.lift_estimate hk hv hj w hw he ht
  have hp := hj.trans_le ht
  have hmin := hm _ ((P.slice t hp).of_le (by simp)) (P.homotopic t hp.le)
  have hc := (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hmin))).trans h
  exact (hq _ z hz h1).trans_lt ((lt_div_iff₀' hC).mp (hc.trans_lt hs'))

end RicciFlow.HarmonicMaps

end

/-! # One continuous test for convergence -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

/-- To prove convergence, it suffices to test one continuous nonnegative
quantity with a unique zero if the late trajectory is relatively compact. -/
theorem convergence_by_test {X : Type*} [MetricSpace X] {u : ℝ → X} {v : X} {T : ℝ}
    (hs : ∀ s : ℕ → ℝ, (∀ j, T < s j) →
      ∃ (σ : ℕ → ℕ) (y : X), StrictMono σ ∧ Tendsto (u ∘ s ∘ σ) atTop (𝓝 y))
    {q : X → ℝ} (hc : Continuous q) (hz : ∀ y, q y = 0 → y = v)
    (hq : Tendsto (q ∘ u) atTop (𝓝 0)) : Tendsto u atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose s ht hbad using fun j : ℕ => hn (max (T + 1) j)
  have hT (j : ℕ) := (lt_add_one T).trans_le ((le_max_left _ _).trans (ht j))
  have hl : Tendsto s atTop atTop := tendsto_atTop_mono
    (fun j => (le_max_right _ _).trans (ht j)) tendsto_natCast_atTop_atTop
  obtain ⟨σ, y, hσ, hy⟩ := hs s hT
  have he := hz y (tendsto_nhds_unique ((hc.tendsto y).comp hy)
    (hq.comp (hl.comp hσ.tendsto_atTop)))
  rw [he] at hy
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hy ε hε).exists
  exact (hbad (σ j)).not_gt hj

end RicciFlow.HarmonicMaps

end

/-! # Uniform convergence to a harmonic minimum -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}
variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]
variable [CompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]

variable [Nonempty M] [Nonempty N]

/-- Start with any minimum to identify the limiting energy. Compactness
selects a possibly different minimum, to which the entire trajectory converges. -/
theorem GlobalHeat.uniform_limit (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    (reg : ShortSmoothing g h) {z : C(M, N)}
    (hz : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ z) (hfz : f.Homotopic z)
    (hm : ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
      mapEnergy g h z ≤ mapEnergy g h w) :
    ∃ v : C(M, N), f.Homotopic v ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧
      Tendsto u atTop (𝓝 v) ∧ Tendsto (fun t => mapEnergy g h (u t)) atTop
        (𝓝 (mapEnergy g h v)) ∧ (∀ x, mapTension g h v x = 0) ∧
      ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
        mapEnergy g h v ≤ mapEnergy g h w := by
  obtain ⟨T, _, hc⟩ := P.clusters hk reg
  let a := fun j : ℕ => (j : ℝ) + (T + 1)
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨σ, v, hσ, hfv, hv, hu, hE⟩ := hc a (fun j => by
    have hj : 0 ≤ (j : ℝ) := by positivity
    unfold a
    linarith)
  have hs := ha.comp hσ.tendsto_atTop
  have he := P.energy_limit hk hz hfz hm
  have heq : mapEnergy g h v = mapEnergy g h z :=
    tendsto_nhds_unique hE (he.comp hs)
  have hv' : ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
      mapEnergy g h v ≤ mapEnergy g h w := by rw [heq]; exact hm
  refine ⟨v, hfv, hv, ?_, by rwa [heq], ?_, hv'⟩
  · obtain ⟨q, C, hq, hC, hn, hz', hctl⟩ := separating_cost g h v
    refine convergence_by_test (T := T) ?_ hq hz' (P.trap hk hv hv' hs hu q hn hC hctl)
    intro s ht
    obtain ⟨ψ, y, hψ, _, _, hy, _⟩ := hc s ht
    exact ⟨ψ, y, hψ, hy⟩
  · obtain ⟨K, hK, hctl⟩ := density_control g h hk
    obtain ⟨b, hb, ⟨Q⟩⟩ := heat_past_horizon hK hctl reg hv 0 le_rfl
    exact Q.minimum_initial hb (fun w hw hw' => hv' w hw (hfv.trans hw'))

end RicciFlow.HarmonicMaps

end

/-! # Smooth convergence in every fixed parametrization -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

variable {f : C(M, N)} {b : ℝ}
variable {u : ℝ → C(M, N)}

open DifferentialGeometry.CheegerGromovCompactness

/-- Smooth convergence in every fixed spatial parametrization after any
smooth Euclidean observation of the target. All derivatives are spatial. -/
def SmoothLimit (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E M] [ChartedSpace F N]
    (u : ℝ → C(M, N)) (v : C(M, N)) : Prop :=
  ∀ (m n : ℕ) (U : Set (EuclideanSpace ℝ (Fin m))) (_ : IsOpen U)
    (b : EuclideanSpace ℝ (Fin m) → M) (e : N → EuclideanSpace ℝ (Fin n)),
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞ b U →
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e →
    ∀ (r : ℕ) (K : Set (EuclideanSpace ℝ (Fin m))), IsCompact K → K ⊆ U →
      TendstoUniformlyOn (fun t => iteratedFDeriv ℝ r (e ∘ u t ∘ b))
        (iteratedFDeriv ℝ r (e ∘ v ∘ b)) atTop K

variable [CompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)] [CompactSpace N]

/-- Every subsequential smooth limit agrees with the known uniform limit.
This gives convergence of derivatives on any chosen compact test set. -/
theorem GlobalHeat.smooth_limit (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    (reg : ShortSmoothing g h) {v : C(M, N)} (hu : Tendsto u atTop (𝓝 v)) :
    SmoothLimit E F u v := by
  obtain ⟨T, hT, hS⟩ := P.spatial_bounds hk reg
  intro m n U ho a e ha he r K hK hsub
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose s ht hbad using fun j : ℕ => hn (max (T + 1) j)
  have ht' (j : ℕ) := (lt_add_one T).trans_le ((le_max_left _ _).trans (ht j))
  have hl : Tendsto s atTop atTop := tendsto_atTop_mono
    (fun j => (le_max_right _ _).trans (ht j)) tendsto_natCast_atTop_atTop
  let G := fun j => e ∘ u (s j) ∘ a
  have hg (j : ℕ) : ContDiffOn ℝ ∞ (G j) U := contMDiffOn_iff_contDiffOn.mp
    ((he.comp (P.slice _ (zero_lt_one.trans (hT.trans (ht' j))))).comp_contMDiffOn ha)
  obtain ⟨σ, L, hσ, hL, hc⟩ :=
    exists_cInf_subseq_on ho G hg (hS s ht' m n U ho a e ha he)
  have heq (x) (hx : x ∈ U) : L x = (e ∘ v ∘ a) x := by
    have hi := (continuous_eval_const (a x)).tendsto v
    exact tendsto_nhds_unique (tendsto_of_cInf hc hx)
      ((he.continuous.tendsto _).comp (hi.comp (hu.comp (hl.comp hσ.tendsto_atTop))))
  have H := hc.tendstoUniformlyOn_iteratedFDeriv ho hK hsub (fun j => hg (σ j)) hL r
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.mp H ε hε).exists
  obtain ⟨x, hx, hx'⟩ := hbad (σ j)
  have he' : L =ᶠ[𝓝 x] e ∘ v ∘ a := (ho.eventually_mem (hsub hx)).mono heq
  have hp := hj x hx
  rw [(he'.iteratedFDeriv ℝ r).eq_of_nhds] at hp
  exact hx'.not_gt hp

end RicciFlow.HarmonicMaps

end

/-! # Smooth convergence of the heat flow -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

/-- Map heat flow from smooth data on closed positive-dimensional manifolds.
There is one global trajectory. Its entire positive tail converges smoothly
to a harmonic map of least energy in the initial free homotopy class. -/
theorem hartman_convergence [NeZero (Module.finrank ℝ F)] [Nonempty M]
    (f : C(M, N)) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hk : NonpositiveSectional h) :
    ∃ u : ℝ → C(M, N), GlobalHeat g h f u ∧
      (∀ w, GlobalHeat g h f w → w = u) ∧
      ∃ v : C(M, N), f.Homotopic v ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧
        Tendsto u atTop (𝓝 v) ∧ SmoothLimit E F u v ∧
        Tendsto (fun t => mapEnergy g h (u t)) atTop (𝓝 (mapEnergy g h v)) ∧
        (∀ x, mapTension g h v x = 0) ∧
        ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
          mapEnergy g h v ≤ mapEnergy g h w := by
  have : Nonempty N := Nonempty.map f (inferInstance : Nonempty M)
  have gain := smooth_scalar_gain g
  have reg := short_smoothing_of_euclidean g h (euclidean_smoothing_of_interior g
    (interior_smoothing_of_snapshot g (snapshot_of_smooth_gain g gain)))
  obtain ⟨K, hK, hctl⟩ := density_control g h hk
  obtain ⟨u, P, huniq⟩ := global_of_horizons hf (heat_past_horizon hK hctl reg hf)
  obtain ⟨z, hfz, hz, _, hm⟩ := eells_sampson g h f hk
  obtain ⟨v, hfv, hv, hu, he, ht, hmin⟩ := P.uniform_limit hk reg hz hfz hm
  exact ⟨u, P, huniq, v, hfv, hv, hu, P.smooth_limit hk reg hu, he, ht, hmin⟩

end RicciFlow.HarmonicMaps

end

/-! # Energy slopes and the integral of the gap

Along one trajectory, compare at the two ends of a moving family of geodesics.
A quotient with an offset gives the supporting slope at the starting time.
Moving that time up to a fixed terminal time gives the other slope.
A separate comparison with a minimizer bounds the integral of the gap.
The primitive of the gap has a finite limit. Its last half gives the two
little-o estimates without taking a second time derivative of the map.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.HarmonicMaps

/-- Divide the cost by a slightly enlarged elapsed time. The offset avoids
division by zero, and can be sent to zero after comparing at the two ends. -/
theorem cost_secant (G A : ℝ → ℝ) {a b D : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hz : A a = 0) (hd : ∀ t > 0, ∃ d, HasDerivAt A d t ∧ d ≤ G t)
    (hs : ∀ t > 0, ∀ q > (0 : ℝ), G t ≤ A t / q + q * D / 2) :
    G b ≤ (b - a) * D := by
  have limit (ε : ℝ) (he : 0 < ε) : G b ≤ (b - a + ε / 2) * D := by
    let L := fun t : ℝ => t - a + ε
    let F := fun t : ℝ => A t / L t - t * (D / 2)
    have hL (t) (ht : a ≤ t) : 0 < L t := add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht) he
    have der (t) (ht : t ∈ Icc a b) : DifferentiableAt ℝ F t ∧ deriv F t ≤ 0 := by
      have hp := ha.trans_le ht.1
      have hq := hL t ht.1
      obtain ⟨d, h, h'⟩ := hd t hp
      have hl : HasDerivAt L 1 t :=
        ((hasDerivAt_id' t).sub_const a).add_const ε
      have H : HasDerivAt F _ t :=
        (h.div hl hq.ne').sub ((hasDerivAt_id' t).mul_const (D / 2))
      refine ⟨H.differentiableAt, ?_⟩
      rw [H.deriv, sub_nonpos, div_le_iff₀ (sq_pos_of_pos hq)]
      have hc := mul_le_mul_of_nonneg_right (h'.trans (hs t hp (L t) hq)) hq.le
      rw [add_mul, div_mul_cancel₀ _ hq.ne'] at hc
      linarith only [hc]
    have anti := antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht => (der t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht => (der t (interior_subset ht)).2)
    have h := anti (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
    have he' := hs b (ha.trans_le hb) (L b) (hL b hb)
    simp only [F, hz, zero_div] at h
    unfold L at he' h
    linarith
  have hlim : Tendsto (fun ε : ℝ => (b - a + ε / 2) * D) (𝓝[>] 0)
      (𝓝 ((b - a + 0 / 2) * D)) :=
    (((continuous_const.add (continuous_id.div_const 2)).mul continuous_const).continuousWithinAt)
  simpa using ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono limit)

/-- To read the speed at the right end, hold that end fixed and slide the
left end up to it. The forward tangent inequality makes the slopes increase. -/
theorem terminal_secant (E D : ℝ → ℝ) (hd : ∀ t > 0, HasDerivAt E (-D t) t)
    (hs : ∀ s > 0, ∀ t ≥ s, E s - E t ≤ (t - s) * D s)
    {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    (b - a) * D b ≤ E a - E b := by
  let Q := fun t => (E t - E b) / (t - b)
  have der (t) (ht : t ∈ Ioo 0 b) : DifferentiableAt ℝ Q t ∧ 0 ≤ deriv Q t := by
    have hp := sub_ne_zero.mpr ht.2.ne
    have H : HasDerivAt Q _ t :=
      ((hd t ht.1).sub_const (E b)).div ((hasDerivAt_id' t).sub_const b) hp
    refine ⟨H.differentiableAt, ?_⟩
    rw [H.deriv]
    exact div_nonneg (by linarith only [hs t ht.1 b ht.2.le]) (sq_nonneg _)
  have m := monotoneOn_of_deriv_nonneg (convex_Ioo (0 : ℝ) b)
    (fun t ht => (der t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (der t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (der t (interior_subset ht)).2)
  have lim : Tendsto Q (𝓝[<] b) (𝓝 (-D b)) := by
    simpa only [slope_fun_def_field, Q] using
      (hd b (ha.trans hb)).tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  have h : Q a ≤ -D b := by
    apply ge_of_tendsto lim
    filter_upwards [Ioo_mem_nhdsLT hb] with t ht
    exact m ⟨ha, hb⟩ ⟨ha.trans ht.1, ht.2⟩ ht.1.le
  exact by linarith only [(div_le_iff_of_neg (sub_neg.mpr hb)).mp h]

/-- A smooth comparison cost bounds the integral of the energy excess, even
when the differential comparison is known only at strictly positive times. -/
theorem primitive_bound (G A : ℝ → ℝ) (hc : ContinuousOn G (Ici 0))
    (hp : ∀ t > 0, 0 ≤ A t)
    (hd : ∀ t > 0, ∃ d, HasDerivAt A d t ∧ d ≤ -G t) {b : ℝ} (hb : 1 ≤ b) :
    (∫ t in (0 : ℝ)..b, G t) ≤ A 1 + ∫ t in (0 : ℝ)..1, G t := by
  let F := fun s => A s + ∫ t in (0 : ℝ)..s, G t
  have H (s : ℝ) (hs : s ∈ Icc 1 b) : DifferentiableAt ℝ F s ∧ deriv F s ≤ 0 := by
    have ht := zero_lt_one.trans_le hs.1
    obtain ⟨d, h, h'⟩ := hd s ht
    have hi : IntervalIntegrable G volume 0 s := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.le]
      exact hc.mono Icc_subset_Ici_self
    have hm := hc.mono (Ioi_subset_Ici_self (a := 0))
    have hI := intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hm s ht)
      (hc.continuousAt (Ici_mem_nhds ht))
    have hg : HasDerivAt F _ s := h.add hI
    exact ⟨hg.differentiableAt, by rw [hg.deriv]; linarith⟩
  have m := antitoneOn_of_deriv_nonpos (convex_Icc (1 : ℝ) b)
    (fun t ht => (H t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (H t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (H t (interior_subset ht)).2)
  have h := m (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  exact (le_add_of_nonneg_left (hp b (zero_lt_one.trans_le hb))).trans h

/-- A nonnegative continuous integrand with bounded partial integrals has
a convergent improper integral. Only the tail of the bound is needed. -/
theorem finite_primitive (G : ℝ → ℝ) (hc : ContinuousOn G (Ici 0))
    (hp : ∀ t ≥ 0, 0 ≤ G t) {C : ℝ}
    (hb : ∀ b ≥ (1 : ℝ), (∫ t in (0 : ℝ)..b, G t) ≤ C) :
    ∃ L, Tendsto (fun b => ∫ t in (0 : ℝ)..b, G t) atTop (𝓝 L) := by
  let F := fun b => ∫ t in (0 : ℝ)..max 1 b, G t
  have h : Monotone F := by
    intro a b hab
    have hp' : (0 : ℝ) ≤ max 1 a := zero_le_one.trans (le_max_left _ _)
    have h1 := max_le_max (le_refl (1 : ℝ)) hab
    have hI {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
        IntervalIntegrable G volume s t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht]
      exact hc.mono fun _ hx => hs.trans hx.1
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hI le_rfl hp') (hI hp' h1)
    exact (le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg h1 (fun x hx => hp x (hp'.trans hx.1)))).trans he.le
  have hd : BddAbove (range F) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact hb _ (le_max_left 1 b)
  refine ⟨_, (tendsto_atTop_ciSup h hd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb'
  simp only [F, max_eq_right hb']

/-- Read decay of a decreasing integrand from its integral over the last
half of a growing interval. -/
theorem gap_little (G : ℝ → ℝ) (hc : ContinuousOn G (Ici 0))
    (hp : ∀ t ≥ 0, 0 ≤ G t) (hm : AntitoneOn G (Ici 0)) {L : ℝ}
    (hl : Tendsto (fun b => ∫ t in (0 : ℝ)..b, G t) atTop (𝓝 L)) :
    Tendsto (fun t => t * G t) atTop (𝓝 0) := by
  have h := hl.sub (hl.comp (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num)))
  rw [sub_self] at h
  have h' := h.const_mul 2
  rw [mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg ht (hp t ht)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have ha : 0 ≤ t / 2 := div_nonneg ht (by norm_num)
  have hb := half_le_self ht
  have hI {a b : ℝ} (hs : 0 ≤ a) (he : a ≤ b) :
      IntervalIntegrable G volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he]
    exact hc.mono fun _ hx => hs.trans hx.1
  have hi := intervalIntegral.integral_add_adjacent_intervals (hI le_rfl ha) (hI ha hb)
  have hk := intervalIntegral.integral_mono_on hb
    (intervalIntegrable_const (c := G t)) (hI ha hb)
    (fun x hx => hm (ha.trans hx.1) ht hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hk
  change t * G t ≤ 2 * ((∫ x in (0 : ℝ)..t, G x) - ∫ x in (0 : ℝ)..t / 2, G x)
  linarith only [hk, hi]

/-- Convexity and the gap estimate give decay of the integral of squared speed. -/
theorem speed_little (E D : ℝ → ℝ) (hd : ∀ t > 0, HasDerivAt E (-D t) t)
    (hs : ∀ s > 0, ∀ t ≥ s, E s - E t ≤ (t - s) * D s)
    (hn : ∀ t > 0, 0 ≤ D t) {m : ℝ} (hm : ∀ t > 0, m ≤ E t)
    (hl : Tendsto (fun t => t * (E t - m)) atTop (𝓝 0)) :
    Tendsto (fun t => t ^ 2 * D t) atTop (𝓝 0) := by
  have hf := (hl.comp
    (tendsto_id.atTop_div_const (show (0 : ℝ) < 2 by norm_num))).const_mul 4
  rw [mul_zero] at hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (sq_nonneg _) (hn t ht)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have he := terminal_secant E D hd hs (half_pos ht) (half_lt_self ht)
  have h := mul_le_mul_of_nonneg_left (he.trans (sub_le_sub_left (hm t ht) _)) ht.le
  change t ^ 2 * D t ≤ 4 * (t / 2 * (E (t / 2) - m))
  linarith only [h]

end RicciFlow.HarmonicMaps
end

/-! # From energy comparison to the two slopes and to late-time decay -/

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

local instance actionMeasurable : MeasurableSpace M := borel M
local instance actionBorel : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ F] in
/-- Young's inequality in a single target fiber, with an adjustable time. -/
theorem cost_pair (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (y : N)
    (v w : TangentSpace 𝓘(ℝ, F) y) {q : ℝ} (hq : 0 < q) :
    h.inner y v w ≤ (h.inner y v v / 2) / q + (q / 2) * h.inner y w w := by
  have hp := metric_inner_self_nonneg h y (v - q • w)
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul] at hp
  rw [h.symm y w v] at hp
  rw [← sub_le_iff_le_add, le_div_iff₀ hq]
  linarith only [hp]

/-- The integral of squared tension, equal along heat to the rate of energy loss. -/
def mapDissipation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) (u : M → N) : ℝ :=
  ∫ x, tensionSquared g h u x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g

variable {f : C(M, N)} {u : ℝ → C(M, N)}

/-- Energy is continuous on the full closed half-line. -/
theorem GlobalHeat.energy_continuous (P : GlobalHeat g h f u) :
    ContinuousOn (fun t => mapEnergy g h (u t)) (Ici (0 : ℝ)) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  obtain ⟨A, hA⟩ := P.2 (t + 1) (by linarith)
  rw [← hA]
  have hl : t < t + 1 := by linarith
  apply (A.energy_cont t ⟨ht, hl.le⟩).mono_of_mem_nhdsWithin
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds hl)

/-- Read the energy derivative and continuity of squared tension on any
positive slice from one arc lasting strictly past it. -/
theorem GlobalHeat.loss_rate (P : GlobalHeat g h f u) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t => mapEnergy g h (u t)) (-mapDissipation g h (u a)) a ∧
    Continuous (tensionSquared g h (u a)) := by
  obtain ⟨A, hA⟩ := P.2 (a + 1) (by linarith)
  have h : a ∈ Ioo (0 : ℝ) (a + 1) := ⟨ha, by linarith⟩
  rw [← hA]
  exact ⟨A.energy_rate a h, (A.interior_data a h).2.2⟩

variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]

omit [CompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A prescribed smooth logarithm gives the forward variation with exactly
that initial velocity. In particular this keeps track of the chosen lift. -/
theorem forward_log (hp : EndpointCover h) (v : M → N) (w : M → F)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F).tangent ∞
      (fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N))) :
    let U := fun (s : ℝ) x => expMap h (v x) (s • w x)
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (uncurry U) ∧
      (∀ x, IsGeodesic h (fun s => U s x)) ∧ U 0 = v ∧
      ∀ x, (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ) : F) = w x := by
  intro U
  have he (x : M) : (fun t => U t x) = maximalGeodesic h (v x) (w x) :=
    funext fun t => expMap_smul h _ _ t
  refine ⟨?_, ?_, ?_, ?_⟩
  · let L := fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)
    have hs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F).tangent ∞
        (fun z : ℝ × M => TotalSpace.mk' F (L z.2).1 (z.1 • (L z.2).2)) := by
      exact ContMDiff.smul_bundle (s := fun z : ℝ × M => (L z.2).2)
        contMDiff_fst (hw.comp contMDiff_snd)
    exact contMDiff_snd.comp (hp.2.contMDiff.comp hs)
  · intro x
    rw [he]
    exact (launch_data h _ _).2.1
  · funext x
    simp only [U, zero_smul]
    exact expMap_zero h _
  · intro x
    rw [he]
    exact (launch_data h _ _).2.2

/-- Convex support at the fixed end of the geodesics, followed by Young's
inequality with an arbitrary positive time parameter. -/
theorem drop_along_log (hk : NonpositiveSectional h) {v u : M → N}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (ht : Continuous (tensionSquared g h v))
    (w : M → F) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F).tangent ∞
      (fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)))
    (he : ∀ x, expMap h (v x) (w x) = u x) {q : ℝ} (hq : 0 < q) :
    mapEnergy g h v - mapEnergy g h u ≤
      liftCost g h v w / q + q * mapDissipation g h v / 2 := by
  let U := fun (s : ℝ) x => expMap h (v x) (s • w x)
  obtain ⟨hu, hg, h0, hs⟩ := forward_log (endpoint_cover h hk) v w hw
  have h1 : U 1 = u := by funext x; simp only [U, one_smul, he]
  obtain ⟨Z, hz⟩ := first_variation g h (U := U) hu
  let A := fun x => h.inner (v x) (w x) (w x) / 2
  have hc : Continuous A := by
    have H := contMDiffOn_univ.mp (smooth_pair h
      (V := fun x => w x) (W := fun x => w x) hv hw.contMDiffOn hw.contMDiffOn)
    exact H.continuous.div_const _
  have hy (x) : mapDensity g h (U 0) x + divergenceG g Z x ≤
      mapDensity g h (U 1) x + (A x / q + (q / 2) * tensionSquared g h v x) := by
    have H := hz x
    change slopeTrace g h U x + h.inner (U 0 x)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ) : F)
      (mapTension g h (U 0) x) = _ at H
    have W (x) : (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ) : F) = w x := hs x
    have e0 : U 0 = v := h0
    rw [W, e0] at H
    have hy' := cost_pair h (v x) (w x) (mapTension g h v x) hq
    have H' := density_support g h hk (U := U) hu hg x
    rw [e0] at H' ⊢
    unfold A tensionSquared
    linarith only [hy', H, H']
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hi (t : ℝ) : Integrable (mapDensity g h (U t)) μ :=
    (density_continuous g h ((variation_slice hu t).of_le (by simp)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (divergenceG g Z) μ :=
    (divergence_g_contMDiff g Z).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ha : Integrable A μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (tensionSquared g h v) μ :=
    ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk' := (ha.div_const q).add (hb.const_mul (q / 2))
  have hle := integral_mono ((hi 0).add hj) ((hi 1).add hk') hy
  have eq := integral_add (hi 1) hk'
  simp only [Pi.add_apply] at eq hle
  rw [integral_add (hi 0) hj, eq,
    integral_add (ha.div_const q) (hb.const_mul (q / 2)), integral_div, integral_const_mul,
    show (∫ x, divergenceG g Z x ∂μ) = 0 from integral_divergence_eq_zero_of_compact g Z,
    add_zero, show U 0 = v from h0, h1] at hle
  change mapEnergy g h v ≤ mapEnergy g h u +
    (liftCost g h v w / q + q / 2 * mapDissipation g h v) at hle
  linarith

/-- The comparison in physical time with one smooth choice of lifted geodesics
at all positive times. At time a the lift is the one prescribed. -/
theorem GlobalHeat.cost_curve (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {v : M → N} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) {a : ℝ} (ha : 0 < a)
    (w : M → F) (hw : Continuous (fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)))
    (he : ∀ x, expMap h (v x) (w x) = u a x) :
    ∃ V : ℝ → M → F, V a = w ∧ ∀ t > 0,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F).tangent ∞
        (fun x => (⟨v x, V t x⟩ : TangentBundle 𝓘(ℝ, F) N)) ∧
      (∀ x, expMap h (v x) (V t x) = u t x) ∧
      ∃ d, HasDerivAt (fun s => liftCost g h v (V s)) d t ∧
        d ≤ mapEnergy g h v - mapEnergy g h (u t) := by
  obtain ⟨W, h0, hend, hW⟩ :=
    moving_log (U := fun s => u (Real.exp s)) (endpoint_cover h hk) hv P.exp_path
      (Real.log a) w hw
      (by rw [Real.exp_log ha]; exact he)
  refine ⟨fun s => W (Real.log s), h0, ?_⟩
  intro t ht
  refine ⟨hW.comp (contMDiff_const.prodMk contMDiff_id), ?_, ?_⟩
  · simpa only [Real.exp_log ht] using hend (Real.log t)
  obtain ⟨d, hd, hu⟩ := P.lift_variation hk hv W hW hend (Real.log t)
  refine ⟨_, hd.comp t (Real.hasDerivAt_log ht.ne'), ?_⟩
  rw [Real.exp_log ht, mul_comm t] at hu
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ ht).mpr hu

/-- The rate of loss at the start of a positive time interval bounds its
average from above. No derivative of tension occurs in this proof. -/
theorem GlobalHeat.initial_loss (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    mapEnergy g h (u a) - mapEnergy g h (u b) ≤ (b - a) * mapDissipation g h (u a) := by
  have hs := P.slice a ha
  have hz : Continuous (fun x => (⟨u a x, 0⟩ : TangentBundle 𝓘(ℝ, F) N)) :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, F) : N → Type _) (n := ∞)
      (IB := 𝓘(ℝ, F))).continuous.comp (u a).continuous
  obtain ⟨V, hV, hc⟩ := P.cost_curve hk hs ha (fun _ => 0) hz
    (fun x => expMap_zero h (u a x))
  apply cost_secant (fun t => mapEnergy g h (u a) - mapEnergy g h (u t))
    (fun t => liftCost g h (u a) (V t)) ha hb
  · have Hz (x : M) : h.inner (u a x) (0 : F) (0 : F) = 0 :=
      map_zero (h.inner (u a x) (0 : F))
    simp only [hV, liftCost, Hz, zero_div, integral_zero]
  · exact fun t ht => (hc t ht).2.2
  · intro t ht q hq
    exact drop_along_log hk hs (P.loss_rate ha).2 (V t) (hc t ht).1 (hc t ht).2.1 hq

/-- The integral of squared speed is nonincreasing on the positive half-line. -/
theorem GlobalHeat.loss_decreases (P : GlobalHeat g h f u) (hk : NonpositiveSectional h) :
    AntitoneOn (fun t => mapDissipation g h (u t)) (Ioi (0 : ℝ)) := by
  intro a ha b _ hab
  rcases hab.eq_or_lt with rfl | ht
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  have h := terminal_secant (fun t => mapEnergy g h (u t)) (fun t => mapDissipation g h (u t))
    (fun _ he => (P.loss_rate he).1) (fun _ he _ hb => P.initial_loss hk he hb) ha ht
  exact h.trans (P.initial_loss hk ha ht.le)

/-- Compare with an arbitrary smooth minimizer. This conclusion concerns
the full improper integral, expressed as a limit of real integrals. -/
theorem GlobalHeat.finite_gap (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {v : C(M, N)} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (hf : f.Homotopic v)
    (hm : ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
      mapEnergy g h v ≤ mapEnergy g h w) :
    (∃ L, Tendsto (fun b => ∫ t in (0 : ℝ)..b, mapEnergy g h (u t) - mapEnergy g h v)
      atTop (𝓝 L)) ∧
    Tendsto (fun t => t * (mapEnergy g h (u t) - mapEnergy g h v)) atTop (𝓝 0) := by
  obtain ⟨H⟩ := hf.symm.trans (P.homotopic 1 zero_le_one)
  have hz : Continuous (fun x => (⟨v x, 0⟩ : TangentBundle 𝓘(ℝ, F) N)) :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, F) : N → Type _) (n := ∞)
      (IB := 𝓘(ℝ, F))).continuous.comp v.continuous
  obtain ⟨w, hw, he, _⟩ := continue_log (endpoint_cover h hk) v.continuous
    (γ := H) H.continuous (w := fun _ => 0) hz (fun x => by rw [H.apply_zero]; exact
      (expMap_zero h _).symm)
  obtain ⟨V, _, hV⟩ := P.cost_curve hk hv zero_lt_one w hw
    (fun x => (he x).trans (H.apply_one x))
  let A := fun t => liftCost g h v (V t)
  let G := fun t => mapEnergy g h (u t) - mapEnergy g h v
  have hc : ContinuousOn G (Ici (0 : ℝ)) := P.energy_continuous.sub continuousOn_const
  have hA (t) (_ : 0 < t) : 0 ≤ A t :=
    integral_nonneg fun x => div_nonneg (metric_inner_self_nonneg h _ _) (by norm_num)
  have hD (t) (ht : 0 < t) : ∃ d, HasDerivAt A d t ∧ d ≤ -G t := by
    simpa only [G, neg_sub] using (hV t ht).2.2
  have hu : AntitoneOn G (Ici (0 : ℝ)) := fun _ ha _ _ hab =>
    sub_le_sub (P.energy ha hab) le_rfl
  have hn (t) (ht : 0 ≤ t) : 0 ≤ G t :=
    (sub_nonneg.mpr
      (hm _ ((P.slice _ (add_pos_of_nonneg_of_pos ht zero_lt_one)).of_le (by simp))
        (P.homotopic _ (by linarith)))).trans
          (hu ht (by change 0 ≤ t + 1; linarith) (by linarith))
  obtain ⟨L, hl⟩ := finite_primitive G hc hn (fun _ hb => primitive_bound G A hc hA hD hb)
  exact ⟨⟨L, hl⟩, gap_little G hc hn hu hl⟩

/-- The integrated squared speed is little-o of inverse time squared.
The same reference minimizer gives the integrable gap. -/
theorem GlobalHeat.late_loss (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {v : C(M, N)} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (hf : f.Homotopic v)
    (hm : ∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
      mapEnergy g h v ≤ mapEnergy g h w) :
    Tendsto (fun t => t ^ 2 * mapDissipation g h (u t)) atTop (𝓝 0) := by
  refine speed_little (fun t => mapEnergy g h (u t))
    (fun t => mapDissipation g h (u t)) (fun _ ht => (P.loss_rate ht).1)
    (fun _ ha _ hb => P.initial_loss hk ha hb) ?_ ?_ (P.finite_gap hk hv hf hm).2
  · exact fun t _ => integral_nonneg (tensionSquared_nonneg g h (u t))
  · exact fun t ht => hm _ ((P.slice t ht).of_le (by simp)) (P.homotopic t ht.le)

/-- All time estimates on one trajectory. Here the comparison map is
produced by the existence theorem. No decay rate for the maps is assumed. -/
theorem GlobalHeat.energy_asymptotics (P : GlobalHeat g h f u) (hk : NonpositiveSectional h) :
    AntitoneOn (fun t => mapDissipation g h (u t)) (Ioi (0 : ℝ)) ∧
    Tendsto (fun t => t ^ 2 * mapDissipation g h (u t)) atTop (𝓝 0) ∧
    ∃ v : C(M, N), f.Homotopic v ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v ∧
      (∀ x, mapTension g h v x = 0) ∧
      (∀ w : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 w → f.Homotopic w →
        mapEnergy g h v ≤ mapEnergy g h w) ∧
      (∃ L, Tendsto (fun b => ∫ t in (0 : ℝ)..b, mapEnergy g h (u t) - mapEnergy g h v)
        atTop (𝓝 L)) ∧
      Tendsto (fun t => t * (mapEnergy g h (u t) - mapEnergy g h v)) atTop (𝓝 0) := by
  obtain ⟨v, hf, hv, ht, hm⟩ := eells_sampson g h f hk
  exact ⟨P.loss_decreases hk, P.late_loss hk hv hf hm, v, hf, hv, ht, hm,
    P.finite_gap hk hv hf hm⟩

end RicciFlow.HarmonicMaps

end

/-! # Relative dissipation and an exponential lower bound for energy

The Jacobi inequality gives a supporting slope even after division by a positive
affine function. Select its endpoint values using the square root of the energy
with an offset. Compare the two ends in a clock whose derivative is twice this
square root. This gives the relative loss without differentiating tension.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.HarmonicMaps

/-- Divide a function by a positive affine function along the interval.
The square-completion inequality makes the quotient convex. -/
theorem perspective_support (E D R : ℝ → ℝ) (he : ∀ t, HasDerivAt E (D t) t)
    (hd : ∀ t, HasDerivAt D (R t) t)
    (hs : ∀ t k : ℝ, 2 * k * D t ≤ R t + 2 * k ^ 2 * E t)
    {q : ℝ} (hq : 0 < q) :
    (2 - q) * E 0 + D 0 ≤ E 1 / q := by
  let c := q - 1
  let L := fun t : ℝ => 1 + c * t
  let G := fun t => (D t * L t - E t * c) / (L t * L t)
  have pos (t) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < L t := by
    unfold L c
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, mul_zero, add_zero]
      exact one_pos
    · linarith only [ht.2, mul_pos hq h]
  have hl (t) : HasDerivAt L c t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul c).const_add 1)
  have hG (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      DifferentiableAt ℝ G t ∧ 0 ≤ deriv G t := by
    have hp := pos t ht
    have hx : HasDerivAt G _ t :=
      ((((hd t).mul (hl t)).sub ((he t).mul_const c))).div ((hl t).mul (hl t))
        (mul_pos hp hp).ne'
    refine ⟨hx.differentiableAt, ?_⟩
    rw [hx.deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    simp only [Pi.sub_apply, Pi.mul_apply]
    have h := hs t (c / L t)
    field_simp at h
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  have hF (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => E s / L s) (G t) t := by
    simpa only [G, sq, Pi.div_def] using (he t).div (hl t) (pos t ht).ne'
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hG t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hG t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hG t (interior_subset ht)).2)
  obtain ⟨s, hs', h⟩ := exists_hasDerivAt_eq_slope (fun t => E t / L t) G zero_lt_one
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => hF t (Ioo_subset_Icc_self ht))
  have hh := hm (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hs') hs'.1.le
  have l₁ : L 1 = q := by simp [L, c]
  rw [h, l₁] at hh
  simp only [G, L, c, mul_zero, add_zero, mul_one, sub_zero, div_one] at hh
  linarith

end RicciFlow.HarmonicMaps

end

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

/-- Apply square completion to the Jacobi field in one domain direction. -/
theorem weighted_geodesic_support (hk : NonpositiveSectional h) {f : ℝ → ℝ → N}
    (hf : IsSmoothVariation (I := 𝓘(ℝ, F)) f)
    (hg : ∀ a, IsGeodesic h (f a)) {q : ℝ} (hq : 0 < q) :
    (2 - q) * rayEnergy h f 0 + raySlope h f 0 ≤ rayEnergy h f 1 / q := by
  let J := varFst (I := 𝓘(ℝ, F)) f 0
  let V := covDerivAlong h (f 0) J
  let R := riemannOp (LeviCivita h)
  let T := curveVelocity (I := 𝓘(ℝ, F)) (f 0)
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (8 : ℕ) (f 0) :=
    (hf : ContMDiff _ _ _ _).comp (contMDiff_const.prodMk contMDiff_id)
  have hj := isJacobiAlong_varFst_of_isGeodesic h f hf hg
  have hd (t : ℝ) : HasDerivAt (raySlope h f)
      (h.inner (f 0 t) (V t) (V t) - h.inner (f 0 t) (J t) (R (f 0 t) (J t) (T t) (T t))) t := by
    have H := inner_covDeriv_hasDerivAt_along (by norm_num : (1 : ℕ∞ω) ≤ (8 : ℕ))
      h (f 0) J J t hc.contMDiffAt (variationField_covDeriv_chartRep_differentiableAt h f hf t)
      (variationField_chartRep_differentiableAt f hf t)
    rw [jacobi_d2_eq h (f 0) J (hj t), h.symm _ _ (J t), map_neg, add_comm,
      ← sub_eq_add_neg] at H
    exact H
  refine perspective_support _ _ _ (ray_derivative h hf) hd ?_ hq
  intro t k
  have hp := metric_inner_self_nonneg h (f 0 t) (V t - k • J t)
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul] at hp
  rw [h.symm _ (J t) (V t)] at hp
  have hc := curvature_pair_nonpos h hk (f 0 t) (J t) (T t)
  change 2 * k * h.inner (f 0 t) (V t) (J t) ≤ _ + 2 * k ^ 2 *
    (h.inner (f 0 t) (J t) (J t) / 2)
  dsimp only [R]
  linarith only [hp, hc]

end RicciFlow.HarmonicMaps

end

noncomputable section

open Set Filter Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.HarmonicMaps

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (h : SmoothRiemannianMetric 𝓘(ℝ, F) N)

open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Analysis.Elliptic

variable [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- Sum the weighted bounds in an orthonormal frame. -/
theorem weighted_density_support [T2Space N] (hk : NonpositiveSectional h)
    {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (Function.uncurry U))
    (hg : ∀ x, IsGeodesic h (fun t => U t x)) (x : M) {q : ℝ} (hq : 0 < q) :
    (2 - q) * mapDensity g h (U 0) x + slopeTrace g h U x ≤
      mapDensity g h (U 1) x / q := by
  rw [congrFun (density_as_sum g h hu x) 0, congrFun (density_as_sum g h hu x) 1,
    slopeTrace, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    weighted_geodesic_support h hk
      (variation_curve hu (launch_data g x (smoothOrthoFrame g x i x)).1) (fun _ => hg _) hq

end RicciFlow.HarmonicMaps

end

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

local instance scaledPairMeasurable : MeasurableSpace M := borel M
local instance scaledPairBorel : BorelSpace M := ⟨rfl⟩

/-- Integrate the weighted support at the moving end. The divergence still integrates
to zero. The weight need not equal the factor coming from the change of clock. -/
theorem scaled_support (hk : NonpositiveSectional h) {r : ℝ} (hr : 0 < r) {U : ℝ → M → N}
    (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (uncurry U))
    (hg : ∀ x, IsGeodesic h (fun t => U t x)) {c : ℝ} (hc : 0 ≤ c)
    (d : C(M, ℝ)) (hd : ∀ x, d x = -c * h.inner (U 0 x)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ)) (mapTension g h (U 0) x)) :
    (∫ x, d x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤
      c * (mapEnergy g h (U 1) / r - (2 - r) * mapEnergy g h (U 0)) := by
  obtain ⟨Z, hz⟩ := first_variation g h hu
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hi (t : ℝ) : Integrable (mapDensity g h (U t)) μ :=
    (density_continuous g h ((variation_slice hu t).of_le (by simp)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (divergenceG g Z) μ :=
    (divergence_g_contMDiff g Z).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd' : Integrable d μ :=
    d.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have H (x : M) : d x ≤
      c * (mapDensity g h (U 1) x / r - (2 - r) * mapDensity g h (U 0) x -
        divergenceG g Z x) := by
    rw [hd, neg_mul, ← mul_neg, ← hz]
    exact mul_le_mul_of_nonneg_left (by
      linarith only [weighted_density_support g h hk hu hg x hr]) hc
  have ha := ((hi 1).div_const r).sub ((hi 0).const_mul (2 - r))
  have hb := integral_mono hd' ((ha.sub hj).const_mul c) H
  rw [integral_const_mul] at hb
  have eq := integral_sub ha hj
  simp only [Pi.sub_apply] at eq hb
  rw [eq, integral_sub ((hi 1).div_const r) ((hi 0).const_mul (2 - r)), integral_div,
    integral_const_mul,
    show (∫ x, divergenceG g Z x ∂μ) = 0 from integral_divergence_eq_zero_of_compact g Z,
    sub_zero] at hb
  exact hb

variable {f : C(M, N)} {u : ℝ → C(M, N)}
variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]

/-- Convex support with a free scale at the fixed end. -/
theorem scaled_drop (hk : NonpositiveSectional h) {r : ℝ} (hr : 0 < r) {v u : M → N}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (ht : Continuous (tensionSquared g h v))
    (w : M → F) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F).tangent ∞
      (fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)))
    (he : ∀ x, expMap h (v x) (w x) = u x) {q : ℝ} (hq : 0 < q) :
    (2 - r) * mapEnergy g h v - mapEnergy g h u / r ≤
      liftCost g h v w / q + q * mapDissipation g h v / 2 := by
  let U := fun (s : ℝ) x => expMap h (v x) (s • w x)
  obtain ⟨hu, hg, h0, hs⟩ := forward_log (endpoint_cover h hk) v w hw
  have h1 : U 1 = u := by funext x; simp only [U, one_smul, he]
  obtain ⟨Z, hz⟩ := first_variation g h (U := U) hu
  let A := fun x => h.inner (v x) (w x) (w x) / 2
  have hc : Continuous A := by
    have H := contMDiffOn_univ.mp (smooth_pair h
      (V := fun x => w x) (W := fun x => w x) hv hw.contMDiffOn hw.contMDiffOn)
    exact H.continuous.div_const _
  have hy (x) : (2 - r) * mapDensity g h (U 0) x + divergenceG g Z x ≤
      mapDensity g h (U 1) x / r + (A x / q + (q / 2) * tensionSquared g h v x) := by
    have H := hz x
    change slopeTrace g h U x + h.inner (U 0 x)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ) : F)
      (mapTension g h (U 0) x) = _ at H
    have W (x) : (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => U s x) 0 (1 : ℝ) : F) = w x := hs x
    have e0 : U 0 = v := h0
    rw [W, e0] at H
    have hy' := cost_pair h (v x) (w x) (mapTension g h v x) hq
    have H' := weighted_density_support g h hk (U := U) hu hg x hr
    rw [e0] at H' ⊢
    unfold A tensionSquared
    linarith only [hy', H, H']
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hi (t : ℝ) : Integrable (mapDensity g h (U t)) μ :=
    (density_continuous g h ((variation_slice hu t).of_le (by simp)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (divergenceG g Z) μ :=
    (divergence_g_contMDiff g Z).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ha : Integrable A μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (tensionSquared g h v) μ :=
    ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk' := (ha.div_const q).add (hb.const_mul (q / 2))
  have hle := integral_mono (((hi 0).const_mul (2 - r)).add hj) (((hi 1).div_const r).add hk') hy
  have eq := integral_add ((hi 1).div_const r) hk'
  simp only [Pi.add_apply] at eq hle
  rw [integral_add ((hi 0).const_mul (2 - r)) hj, eq, integral_const_mul,
    integral_div, integral_add (ha.div_const q) (hb.const_mul (q / 2)), integral_div,
    integral_const_mul,
    show (∫ x, divergenceG g Z x ∂μ) = 0 from integral_divergence_eq_zero_of_compact g Z,
    add_zero, show U 0 = v from h0, h1] at hle
  change (2 - r) * mapEnergy g h v ≤ mapEnergy g h u / r +
    (liftCost g h v w / q + q / 2 * mapDissipation g h v) at hle
  linarith

/-- Differential form of the comparison. A single smooth lift is used
throughout. The endpoint need not lie off the cut locus. -/
theorem GlobalHeat.weighted_variation (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {v : M → N} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) (V : ℝ → M → F)
    (hV : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F).tangent ∞
      (fun z : ℝ × M => (⟨v z.2, V z.1 z.2⟩ : TangentBundle 𝓘(ℝ, F) N)))
    (he : ∀ s x, expMap h (v x) (V s x) = u (Real.exp s) x) (t : ℝ) :
    ∃ d, HasDerivAt (fun s => liftCost g h v (V s)) d t ∧
      ∀ r > (0 : ℝ), d ≤
        Real.exp t * (mapEnergy g h v / r - (2 - r) * mapEnergy g h (u (Real.exp t))) := by
  obtain ⟨d, hd, hx⟩ := cost_derivative (g := g) (h := h) hv V hV t
  let U := fun (s : ℝ) (y : M) => expMap h (v y) ((1 - s) • V t y)
  have h0 : U 0 = ⇑(u (Real.exp t)) := by
    funext x
    simp only [U, sub_zero, one_smul, he]
  obtain ⟨hs, hg, h1⟩ := reverse_log (endpoint_cover h hk) v (V t)
    (hV.comp (contMDiff_const.prodMk contMDiff_id))
  refine ⟨_, hd, ?_⟩
  intro r hr
  have hi := scaled_support (g := g) (U := U) hk hr hs hg (Real.exp_pos t).le d
    (fun x => (hx x).unique (P.pair_rate hk t v V he hV.continuous x))
  change U 1 = v at h1
  rwa [h0, h1] at hi

/-- The comparison in physical time with one smooth choice of lifted geodesics
at all positive times. At time a the lift is the one prescribed. -/
theorem GlobalHeat.weighted_cost (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {v : M → N} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ v) {a : ℝ} (ha : 0 < a)
    (w : M → F) (hw : Continuous (fun x => (⟨v x, w x⟩ : TangentBundle 𝓘(ℝ, F) N)))
    (he : ∀ x, expMap h (v x) (w x) = u a x) :
    ∃ V : ℝ → M → F, V a = w ∧ ∀ t > 0,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F).tangent ∞
        (fun x => (⟨v x, V t x⟩ : TangentBundle 𝓘(ℝ, F) N)) ∧
      (∀ x, expMap h (v x) (V t x) = u t x) ∧
      ∃ d, HasDerivAt (fun s => liftCost g h v (V s)) d t ∧
        ∀ r > (0 : ℝ), d ≤ mapEnergy g h v / r - (2 - r) * mapEnergy g h (u t) := by
  obtain ⟨W, h0, hend, hW⟩ :=
    moving_log (U := fun s => u (Real.exp s)) (endpoint_cover h hk) hv P.exp_path
      (Real.log a) w hw
      (by rw [Real.exp_log ha]; exact he)
  refine ⟨fun s => W (Real.log s), h0, ?_⟩
  intro t ht
  refine ⟨hW.comp (contMDiff_const.prodMk contMDiff_id), ?_, ?_⟩
  · simpa only [Real.exp_log ht] using hend (Real.log t)
  obtain ⟨d, hd, hu⟩ := P.weighted_variation hk hv W hW hend (Real.log t)
  refine ⟨_, hd.comp t (Real.hasDerivAt_log ht.ne'), ?_⟩
  intro r hr
  specialize hu r hr
  rw [Real.exp_log ht, mul_comm t] at hu
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ ht).mpr hu

end RicciFlow.HarmonicMaps

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.HarmonicMaps

/-- Divide the cost by a slightly enlarged clock increment. The offset avoids
division by zero, and can be sent to zero after comparing at the two ends. -/
theorem weighted_secant (G A J K : ℝ → ℝ)
    (hJ : ∀ t > 0, HasDerivAt J (K t) t) (hK : ∀ t > 0, 0 < K t)
    {a b D : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hz : A a = 0) (hd : ∀ t > 0, ∃ d, HasDerivAt A d t ∧ d ≤ K t * G t)
    (hs : ∀ t > 0, ∀ q > (0 : ℝ), G t ≤ A t / q + q * D / 2) :
    G b ≤ (J b - J a) * D := by
  have limit (ε : ℝ) (he : 0 < ε) : G b ≤ (J b - J a + ε / 2) * D := by
    let L := fun t : ℝ => J t - J a + ε
    let F := fun t : ℝ => A t / L t - J t * (D / 2)
    have hm : MonotoneOn J (Ioi (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      · exact fun t ht => (hJ t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hJ t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hJ t (interior_subset ht)).deriv]
        exact (hK t (interior_subset ht)).le
    have hL (t) (ht : a ≤ t) : 0 < L t :=
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hm ha (ha.trans_le ht) ht)) he
    have der (t) (ht : t ∈ Icc a b) : DifferentiableAt ℝ F t ∧ deriv F t ≤ 0 := by
      have hp := ha.trans_le ht.1
      have hq := hL t ht.1
      obtain ⟨d, h, h'⟩ := hd t hp
      have hl : HasDerivAt L (K t) t :=
        ((hJ t hp).sub_const (J a)).add_const ε
      have H : HasDerivAt F _ t :=
        (h.div hl hq.ne').sub ((hJ t hp).mul_const (D / 2))
      refine ⟨H.differentiableAt, ?_⟩
      rw [H.deriv, sub_nonpos, div_le_iff₀ (sq_pos_of_pos hq)]
      have k := mul_le_mul_of_nonneg_left (hs t hp (L t) hq) (hK t hp).le
      have hc := mul_le_mul_of_nonneg_right (h'.trans k) hq.le
      rw [mul_assoc, add_mul, div_mul_cancel₀ _ hq.ne'] at hc
      linarith only [hc]
    have anti := antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht => (der t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht => (der t (interior_subset ht)).2)
    have h := anti (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
    have he' := hs b (ha.trans_le hb) (L b) (hL b hb)
    simp only [F, hz, zero_div] at h
    unfold L at he' h
    linarith
  have hlim : Tendsto (fun ε : ℝ => (J b - J a + ε / 2) * D) (𝓝[>] 0)
      (𝓝 ((J b - J a + 0 / 2) * D)) :=
    (((continuous_const.add (continuous_id.div_const 2)).mul continuous_const).continuousWithinAt)
  simpa using ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono limit)

/-- If every forward interval lies above its initial tangent in an increasing clock,
the instantaneous rate of decrease in that clock cannot increase. Compare the
tilted function with its maximum on the interval. -/
theorem clock_loss (L J K R : ℝ → ℝ) (hp : ∀ t > 0, 0 < K t)
    (hj : ∀ t > 0, HasDerivAt J (K t) t)
    (hl : ∀ t > 0, HasDerivAt L (-(K t * R t)) t)
    (hs : ∀ t > 0, ∀ s ≥ t, L t - L s ≤ (J s - J t) * R t) :
    AntitoneOn R (Ioi 0) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with e | ab
  · exact le_of_eq (congrArg R e.symm)
  by_contra! hn
  let F := fun s => L s + J s * R a
  have hd (t) (ht : 0 < t) : HasDerivAt F (K t * (R a - R t)) t := by
    convert (hl t ht).add ((hj t ht).mul_const (R a)) using 1
    ring
  have hc : ContinuousOn F (Icc a b) :=
    fun t ht => (hd t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hcm, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab.le) hc
  have hneg : K b * (R a - R b) < 0 := mul_neg_of_pos_of_neg (hp b hb) (sub_neg.mpr hn)
  have lim := (hd b hb).tendsto_slope.mono_left (nhdsLT_le_nhdsNE b)
  have hi : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo a b := Ioo_mem_nhdsLT ab
  obtain ⟨s, hsb, hsl⟩ := (hi.and (lim.eventually (gt_mem_nhds hneg))).exists
  rw [slope_fun_def_field] at hsl
  have hlt : F b < F s := by
    have h := (div_lt_iff_of_neg (sub_neg.mpr hsb.2)).mp hsl
    linarith only [h]
  have hbc : F b < F c := hlt.trans_le (hm (Ioo_subset_Icc_self hsb))
  have hac : F a < F c := lt_of_le_of_lt (by
    dsimp only [F]
    linarith only [hs a ha b ab.le]) hbc
  have hac' : a < c := hcm.1.lt_of_ne (ne_of_apply_ne F hac.ne)
  have hcb : c < b := hcm.2.lt_of_ne (ne_of_apply_ne F hbc.ne.symm)
  have hc' : IsLocalMax F c := hm.isLocalMax (Icc_mem_nhds hac' hcb)
  have hc0 := lt_of_lt_of_le ha hcm.1
  have hzero := (hd c hc0).deriv.symm.trans hc'.deriv_eq_zero
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (hp c hc0).ne')
  dsimp only [F] at hbc
  rw [hr] at hbc
  linarith only [hs c hc0 b hcb.le, hbc]

end RicciFlow.HarmonicMaps

end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RicciFlow.HarmonicMaps

/-- The affine weight can be selected after adding a constant to the energy.
The discarded term is a nonnegative multiple of a square. -/
theorem choose_weight {x y e f δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : 0 ≤ δ)
    (he : x ^ 2 = e + δ) (hf : y ^ 2 = f + δ) :
    2 * x * (x - y) ≤ (2 - y / x) * e - f / (y / x) := by
  rw [show e = x ^ 2 - δ by linarith, show f = y ^ 2 - δ by linarith]
  field_simp
  linarith only [mul_nonneg hδ (sq_nonneg (x - y))]

/-- A bound on cost and speed for one scale gives the bound in the new clock. -/
theorem divide_cost {x y A D : ℝ} (hx : 0 < x)
    (hs : ∀ q > (0 : ℝ), 2 * x * (x - y) ≤ A / q + q * D / 2)
    {p : ℝ} (hp : 0 < p) :
    x - y ≤ A / p + p * (D / (4 * x ^ 2)) / 2 := by
  have h := hs (p / (2 * x)) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * x by positivity)
  refine h.trans_eq ?_
  field_simp
  ring

/-- With square root energy as height, run the clock at twice that height.
The comparison at both ends gives monotonicity of relative energy loss. -/
theorem relative_loss (E D : ℝ → ℝ) (he : ∀ t, 0 ≤ E t)
    (hc : ContinuousOn E (Ici 0)) (hd : ∀ t > 0, HasDerivAt E (-D t) t)
    (hs : ∀ a > 0, ∃ A : ℝ → ℝ, A a = 0 ∧ ∀ t > 0,
      (∃ d, HasDerivAt A d t ∧ ∀ r > (0 : ℝ), d ≤ E a / r - (2 - r) * E t) ∧
      ∀ r > (0 : ℝ), ∀ q > (0 : ℝ), (2 - r) * E a - E t / r ≤ A t / q + q * D a / 2)
    {δ : ℝ} (hδ : 0 < δ) :
    AntitoneOn (fun t => D t / (E t + δ)) (Ioi 0) := by
  let L := fun t => Real.sqrt (E t + δ)
  let K := fun t => 2 * L t
  let J := fun t => ∫ s in (0 : ℝ)..t, K s
  let R := fun t => D t / (4 * L t ^ 2)
  have hp (t) : 0 < L t := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (he t) hδ)
  have heq (t) : L t ^ 2 = E t + δ :=
    Real.sq_sqrt (add_nonneg (he t) hδ.le)
  have hk (t) (_ : 0 < t) : 0 < K t := mul_pos zero_lt_two (hp t)
  have hm : ContinuousOn K (Ici 0) :=
    continuousOn_const.mul (hc.add continuousOn_const).sqrt
  have hj (t) (ht : 0 < t) : HasDerivAt J (K t) t := by
    have hi : IntervalIntegrable K volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.le]
      exact hm.mono Icc_subset_Ici_self
    exact intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
        (hm.mono (Ioi_subset_Ici_self (a := 0))) t ht)
      (hm.continuousAt (Ici_mem_nhds ht))
  have hl (t) (ht : 0 < t) : HasDerivAt L (-(K t * R t)) t := by
    have h := ((hd t ht).add_const δ).sqrt (add_pos_of_nonneg_of_pos (he t) hδ).ne'
    have hl' : -(K t * R t) = -D t / (2 * L t) := by
      have hx := hp t
      dsimp only [K, R]
      field_simp
      ring
    rw [hl']
    exact h
  have hr : AntitoneOn R (Ioi 0) := by
    apply clock_loss L J K R hk hj hl
    intro a ha b hb
    obtain ⟨A, hz, H⟩ := hs a ha
    apply weighted_secant (fun t => L a - L t) A J K hj hk ha hb hz
    · intro t ht
      obtain ⟨d, h, hh⟩ := (H t ht).1
      refine ⟨d, h, ?_⟩
      have h1 := hh (L a / L t) (div_pos (hp a) (hp t))
      have h2 := choose_weight (hp t) (hp a) hδ.le (heq t) (heq a)
      dsimp only [K]
      linarith only [h1, h2]
    · intro t ht q hq
      apply divide_cost (hp a) _ hq
      intro r hr
      exact (choose_weight (hp a) (hp t) hδ.le (heq a) (heq t)).trans
        ((H t ht).2 _ (div_pos (hp t) (hp a)) r hr)
  intro a ha b hb hab
  have h := hr ha hb hab
  dsimp only [R] at h
  rw [heq, heq] at h
  change D b / (E b + δ) ≤ D a / (E a + δ)
  have ha' := add_pos_of_nonneg_of_pos (he a) hδ
  have hb' := add_pos_of_nonneg_of_pos (he b) hδ
  field_simp at h ⊢
  linarith only [h]

end RicciFlow.HarmonicMaps

end

noncomputable section

open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace RicciFlow.HarmonicMaps

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MetricSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]
  {h : SmoothRiemannianMetric 𝓘(ℝ, F) N}

local instance logLossMeasurable : MeasurableSpace M := borel M
local instance logLossBorel : BorelSpace M := ⟨rfl⟩

variable {f : C(M, N)} {u : ℝ → C(M, N)}
variable [CompactSpace N] [NeZero (Module.finrank ℝ F)]

/-- Along the heat flow the relative dissipation is nonincreasing,
even with a positive offset added to the energy. -/
theorem GlobalHeat.loss_relative (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {δ : ℝ} (hδ : 0 < δ) :
    AntitoneOn (fun t => mapDissipation g h (u t) / (mapEnergy g h (u t) + δ)) (Ioi 0) := by
  apply relative_loss (fun t => mapEnergy g h (u t)) (fun t => mapDissipation g h (u t))
    (fun t => integral_nonneg (mapDensity_nonneg g h _)) P.energy_continuous
    (fun t ht => (P.loss_rate ht).1) _ hδ
  intro a ha
  have hs := P.slice a ha
  have hz : Continuous (fun x => (⟨u a x, 0⟩ : TangentBundle 𝓘(ℝ, F) N)) :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, F) : N → Type _) (n := ∞)
      (IB := 𝓘(ℝ, F))).continuous.comp (u a).continuous
  obtain ⟨V, hV, hc⟩ := P.weighted_cost hk hs ha (fun _ => 0) hz
    (fun x => expMap_zero h (u a x))
  refine ⟨fun t => liftCost g h (u a) (V t), ?_, ?_⟩
  · have Hz (x : M) : h.inner (u a x) (0 : F) (0 : F) = 0 :=
      map_zero (h.inner (u a x) (0 : F))
    simp only [hV, liftCost, Hz, zero_div, integral_zero]
  intro t ht
  refine ⟨(hc t ht).2.2, ?_⟩
  intro r hr q hq
  exact scaled_drop hk hr hs (P.loss_rate ha).2 (V t) (hc t ht).1 (hc t ht).2.1 hq

/-- The cross product form of logarithmic convexity needs no positivity assumption. -/
theorem GlobalHeat.energy_cross (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    mapDissipation g h (u b) * mapEnergy g h (u a) ≤
      mapDissipation g h (u a) * mapEnergy g h (u b) := by
  let E₀ := fun t => mapEnergy g h (u t)
  let D := fun t => mapDissipation g h (u t)
  have he (t) : 0 ≤ E₀ t := integral_nonneg (mapDensity_nonneg g h _)
  have hm (δ : ℝ) (hδ : 0 < δ) :
      D b * (E₀ a + δ) ≤ D a * (E₀ b + δ) :=
    (div_le_div_iff₀ (add_pos_of_nonneg_of_pos (he b) hδ)
      (add_pos_of_nonneg_of_pos (he a) hδ)).mp
        (P.loss_relative hk hδ ha (ha.trans_le hab) hab)
  have lim (t s : ℝ) :
      Tendsto (fun δ : ℝ => D t * (E₀ s + δ)) (𝓝[>] 0) (𝓝 (D t * (E₀ s + 0))) :=
    (continuous_const.mul (continuous_const.add continuous_id)).continuousWithinAt
  simpa only [add_zero] using
    le_of_tendsto_of_tendsto (lim b a) (lim a b) (eventually_mem_nhdsWithin.mono hm)

/-- Positive energy at a positive time gives an explicit exponential lower bound
at every later time. In particular it cannot reach zero in finite time. -/
theorem GlobalHeat.energy_lower (P : GlobalHeat g h f u) (hk : NonpositiveSectional h)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (he : 0 < mapEnergy g h (u a)) :
    mapEnergy g h (u a) *
      Real.exp (-(b - a) * (mapDissipation g h (u a) / mapEnergy g h (u a))) ≤
        mapEnergy g h (u b) := by
  let E₀ := fun t => mapEnergy g h (u t)
  let D := fun t => mapDissipation g h (u t)
  let c := D a / E₀ a
  let F₀ := fun t => E₀ t * Real.exp ((t - a) * c)
  have hx (t) (ht : t ∈ Ici a) : DifferentiableAt ℝ F₀ t ∧ 0 ≤ deriv F₀ t := by
    have hE : HasDerivAt E₀ (-D t) t := (P.loss_rate (ha.trans_le ht)).1
    have hd : HasDerivAt F₀ _ t :=
      hE.mul ((((hasDerivAt_id' t).sub_const a).mul_const c).exp)
    have hc : D t ≤ c * E₀ t := by
      rw [show c = D a / E₀ a from rfl, div_mul_eq_mul_div, le_div_iff₀ he]
      exact P.energy_cross hk ha ht
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    linarith only [mul_le_mul_of_nonneg_right hc (Real.exp_pos ((t - a) * c)).le]
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun t ht => (hx t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hx t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hx t (interior_subset ht)).2)
  have h := hm self_mem_Ici hab hab
  simp only [F₀, sub_self, zero_mul, Real.exp_zero, mul_one] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h

end RicciFlow.HarmonicMaps

end

/-! # Types and axiom dependencies -/

#check @RicciFlow.HarmonicMaps.homotopic_of_tube
#print axioms RicciFlow.HarmonicMaps.homotopic_of_tube
#check @RicciFlow.HarmonicMaps.eventually_homotopic
#print axioms RicciFlow.HarmonicMaps.eventually_homotopic
#check @RicciFlow.HarmonicMaps.exists_smooth_representative
#print axioms RicciFlow.HarmonicMaps.exists_smooth_representative
#check @RicciFlow.HarmonicMaps.energy_loss
#print axioms RicciFlow.HarmonicMaps.energy_loss
#check @RicciFlow.HarmonicMaps.energy_antitone
#print axioms RicciFlow.HarmonicMaps.energy_antitone
#check @RicciFlow.HarmonicMaps.almost_stationary_times
#print axioms RicciFlow.HarmonicMaps.almost_stationary_times
#check @RicciFlow.HarmonicMaps.integrateDensity
#print axioms RicciFlow.HarmonicMaps.integrateDensity
#check @RicciFlow.HarmonicMaps.energy_derivative
#print axioms RicciFlow.HarmonicMaps.energy_derivative
#check @RicciFlow.HarmonicMaps.vanishing_density
#print axioms RicciFlow.HarmonicMaps.vanishing_density
#check @RicciFlow.HarmonicMaps.imageAcceleration
#print axioms RicciFlow.HarmonicMaps.imageAcceleration
#check @RicciFlow.HarmonicMaps.mapTension
#print axioms RicciFlow.HarmonicMaps.mapTension
#check @RicciFlow.HarmonicMaps.mapDensity
#print axioms RicciFlow.HarmonicMaps.mapDensity
#check @RicciFlow.HarmonicMaps.tensionSquared
#print axioms RicciFlow.HarmonicMaps.tensionSquared
#check @RicciFlow.HarmonicMaps.mapDensity_nonneg
#print axioms RicciFlow.HarmonicMaps.mapDensity_nonneg
#check @RicciFlow.HarmonicMaps.tensionSquared_nonneg
#print axioms RicciFlow.HarmonicMaps.tensionSquared_nonneg
#check @RicciFlow.HarmonicMaps.mapEnergy
#print axioms RicciFlow.HarmonicMaps.mapEnergy
#check @RicciFlow.HarmonicMaps.derivative_from_divergence
#print axioms RicciFlow.HarmonicMaps.derivative_from_divergence
#check @RicciFlow.HarmonicMaps.tension_zero_of_integral
#print axioms RicciFlow.HarmonicMaps.tension_zero_of_integral
#check @RicciFlow.HarmonicMaps.constant_harmonic
#print axioms RicciFlow.HarmonicMaps.constant_harmonic
#check @RicciFlow.HarmonicMaps.null_class_minimizer
#print axioms RicciFlow.HarmonicMaps.null_class_minimizer
#check @RicciFlow.HarmonicMaps.bochner_inequality
#print axioms RicciFlow.HarmonicMaps.bochner_inequality
#check @RicciFlow.HarmonicMaps.density_comparison
#print axioms RicciFlow.HarmonicMaps.density_comparison
#check @RicciFlow.HarmonicMaps.finite_time_bound
#print axioms RicciFlow.HarmonicMaps.finite_time_bound
#check @RicciFlow.HarmonicMaps.no_finite_last_time
#print axioms RicciFlow.HarmonicMaps.no_finite_last_time
#check @RicciFlow.HarmonicMaps.HeatWindow
#print axioms RicciFlow.HarmonicMaps.HeatWindow
#check @RicciFlow.HarmonicMaps.one_unit_bound
#print axioms RicciFlow.HarmonicMaps.one_unit_bound
#check @RicciFlow.HarmonicMaps.TraceData
#print axioms RicciFlow.HarmonicMaps.TraceData
#check @RicciFlow.HarmonicMaps.BochnerWindow
#print axioms RicciFlow.HarmonicMaps.BochnerWindow
#check @RicciFlow.HarmonicMaps.density_subsolution
#print axioms RicciFlow.HarmonicMaps.density_subsolution
#check @RicciFlow.HarmonicMaps.Lifetime
#print axioms RicciFlow.HarmonicMaps.Lifetime
#check @RicciFlow.HarmonicMaps.Lifetime.reaches
#print axioms RicciFlow.HarmonicMaps.Lifetime.reaches
#check @RicciFlow.HarmonicMaps.scalar_windows
#print axioms RicciFlow.HarmonicMaps.scalar_windows
#check @RicciFlow.HarmonicMaps.jacobi_slope
#print axioms RicciFlow.HarmonicMaps.jacobi_slope
#check @RicciFlow.HarmonicMaps.jacobi_support
#print axioms RicciFlow.HarmonicMaps.jacobi_support
#check @RicciFlow.HarmonicMaps.JacobiData
#print axioms RicciFlow.HarmonicMaps.JacobiData
#check @RicciFlow.HarmonicMaps.JacobiData.support
#print axioms RicciFlow.HarmonicMaps.JacobiData.support
#check @RicciFlow.HarmonicMaps.radial_expansion
#print axioms RicciFlow.HarmonicMaps.radial_expansion
#check @RicciFlow.HarmonicMaps.energy_comparison
#print axioms RicciFlow.HarmonicMaps.energy_comparison
#check @RicciFlow.HarmonicMaps.HasJacobiComparison
#print axioms RicciFlow.HarmonicMaps.HasJacobiComparison
#check @RicciFlow.HarmonicMaps.minimum_of_comparisons
#print axioms RicciFlow.HarmonicMaps.minimum_of_comparisons
#check @RicciFlow.HarmonicMaps.FlowData
#print axioms RicciFlow.HarmonicMaps.FlowData
#check @RicciFlow.HarmonicMaps.FlowData.RegularAfterWait
#print axioms RicciFlow.HarmonicMaps.FlowData.RegularAfterWait
#check @RicciFlow.HarmonicMaps.FlowData.total
#print axioms RicciFlow.HarmonicMaps.FlowData.total
#check @RicciFlow.HarmonicMaps.FlowData.dissipation
#print axioms RicciFlow.HarmonicMaps.FlowData.dissipation
#check @RicciFlow.HarmonicMaps.FlowData.total_derivative
#print axioms RicciFlow.HarmonicMaps.FlowData.total_derivative
#check @RicciFlow.HarmonicMaps.FlowData.total_continuous
#print axioms RicciFlow.HarmonicMaps.FlowData.total_continuous
#check @RicciFlow.HarmonicMaps.FlowData.density_nonneg
#print axioms RicciFlow.HarmonicMaps.FlowData.density_nonneg
#check @RicciFlow.HarmonicMaps.FlowData.square_nonneg
#print axioms RicciFlow.HarmonicMaps.FlowData.square_nonneg
#check @RicciFlow.HarmonicMaps.FlowData.dissipation_nonneg
#print axioms RicciFlow.HarmonicMaps.FlowData.dissipation_nonneg
#check @RicciFlow.HarmonicMaps.FlowData.eventual_bound
#print axioms RicciFlow.HarmonicMaps.FlowData.eventual_bound
#check @RicciFlow.HarmonicMaps.FlowData.total_eq_energy
#print axioms RicciFlow.HarmonicMaps.FlowData.total_eq_energy
#check @RicciFlow.HarmonicMaps.FlowData.smooth_slice_le
#print axioms RicciFlow.HarmonicMaps.FlowData.smooth_slice_le
#check @RicciFlow.HarmonicMaps.FlowData.slice_homotopic
#print axioms RicciFlow.HarmonicMaps.FlowData.slice_homotopic
#check @RicciFlow.HarmonicMaps.FlowData.harmonic_subsequence
#print axioms RicciFlow.HarmonicMaps.FlowData.harmonic_subsequence
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_flow_and_comparison
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_flow_and_comparison
#check @RicciFlow.HarmonicMaps.NonpositiveSectional
#print axioms RicciFlow.HarmonicMaps.NonpositiveSectional
#check @RicciFlow.HarmonicMaps.curvature_pair_nonpos
#print axioms RicciFlow.HarmonicMaps.curvature_pair_nonpos
#check @RicciFlow.HarmonicMaps.rayEnergy
#print axioms RicciFlow.HarmonicMaps.rayEnergy
#check @RicciFlow.HarmonicMaps.raySlope
#print axioms RicciFlow.HarmonicMaps.raySlope
#check @RicciFlow.HarmonicMaps.ray_derivative
#print axioms RicciFlow.HarmonicMaps.ray_derivative
#check @RicciFlow.HarmonicMaps.geodesic_slope_mono
#print axioms RicciFlow.HarmonicMaps.geodesic_slope_mono
#check @RicciFlow.HarmonicMaps.geodesic_support
#print axioms RicciFlow.HarmonicMaps.geodesic_support
#check @RicciFlow.HarmonicMaps.launch_data
#print axioms RicciFlow.HarmonicMaps.launch_data
#check @RicciFlow.HarmonicMaps.smooth_pair
#print axioms RicciFlow.HarmonicMaps.smooth_pair
#check @RicciFlow.HarmonicMaps.velocity_smooth
#print axioms RicciFlow.HarmonicMaps.velocity_smooth
#check @RicciFlow.HarmonicMaps.smooth_flux
#print axioms RicciFlow.HarmonicMaps.smooth_flux
#check @RicciFlow.HarmonicMaps.density_frame
#print axioms RicciFlow.HarmonicMaps.density_frame
#check @RicciFlow.HarmonicMaps.density_continuous
#print axioms RicciFlow.HarmonicMaps.density_continuous
#check @RicciFlow.HarmonicMaps.variation_slice
#print axioms RicciFlow.HarmonicMaps.variation_slice
#check @RicciFlow.HarmonicMaps.variation_curve
#print axioms RicciFlow.HarmonicMaps.variation_curve
#check @RicciFlow.HarmonicMaps.target_derivative
#print axioms RicciFlow.HarmonicMaps.target_derivative
#check @RicciFlow.HarmonicMaps.source_derivative
#print axioms RicciFlow.HarmonicMaps.source_derivative
#check @RicciFlow.HarmonicMaps.image_velocity
#print axioms RicciFlow.HarmonicMaps.image_velocity
#check @RicciFlow.HarmonicMaps.directional_variation
#print axioms RicciFlow.HarmonicMaps.directional_variation
#check @RicciFlow.HarmonicMaps.directional_energy
#print axioms RicciFlow.HarmonicMaps.directional_energy
#check @RicciFlow.HarmonicMaps.acceleration_pair
#print axioms RicciFlow.HarmonicMaps.acceleration_pair
#check @RicciFlow.HarmonicMaps.acceleration_quadratic
#print axioms RicciFlow.HarmonicMaps.acceleration_quadratic
#check @RicciFlow.HarmonicMaps.tension_frame
#print axioms RicciFlow.HarmonicMaps.tension_frame
#check @RicciFlow.HarmonicMaps.slopeTrace
#print axioms RicciFlow.HarmonicMaps.slopeTrace
#check @RicciFlow.HarmonicMaps.density_as_sum
#print axioms RicciFlow.HarmonicMaps.density_as_sum
#check @RicciFlow.HarmonicMaps.density_derivative
#print axioms RicciFlow.HarmonicMaps.density_derivative
#check @RicciFlow.HarmonicMaps.first_variation
#print axioms RicciFlow.HarmonicMaps.first_variation
#check @RicciFlow.HarmonicMaps.density_support
#print axioms RicciFlow.HarmonicMaps.density_support
#check @RicciFlow.HarmonicMaps.uniform_derivative
#print axioms RicciFlow.HarmonicMaps.uniform_derivative
#check @RicciFlow.HarmonicMaps.joint_density
#print axioms RicciFlow.HarmonicMaps.joint_density
#check @RicciFlow.HarmonicMaps.smooth_uniform_derivative
#print axioms RicciFlow.HarmonicMaps.smooth_uniform_derivative
#check @RicciFlow.HarmonicMaps.endpointMap
#print axioms RicciFlow.HarmonicMaps.endpointMap
#check @RicciFlow.HarmonicMaps.EndpointCover
#print axioms RicciFlow.HarmonicMaps.EndpointCover
#check @RicciFlow.HarmonicMaps.lifted_logarithm
#print axioms RicciFlow.HarmonicMaps.lifted_logarithm
#check @RicciFlow.HarmonicMaps.geodesic_homotopy
#print axioms RicciFlow.HarmonicMaps.geodesic_homotopy
#check @RicciFlow.HarmonicMaps.geodesic_minimum
#print axioms RicciFlow.HarmonicMaps.geodesic_minimum
#check @RicciFlow.HarmonicMaps.harmonic_minimum
#print axioms RicciFlow.HarmonicMaps.harmonic_minimum
#check @RicciFlow.HarmonicMaps.velocity_shift
#print axioms RicciFlow.HarmonicMaps.velocity_shift
#check @RicciFlow.HarmonicMaps.HeatPath
#print axioms RicciFlow.HarmonicMaps.HeatPath
#check @RicciFlow.HarmonicMaps.HeatPath.recenter
#print axioms RicciFlow.HarmonicMaps.HeatPath.recenter
#check @RicciFlow.HarmonicMaps.HeatPath.slice_data
#print axioms RicciFlow.HarmonicMaps.HeatPath.slice_data
#check @RicciFlow.HarmonicMaps.HeatPath.local_variation
#print axioms RicciFlow.HarmonicMaps.HeatPath.local_variation
#check @RicciFlow.HarmonicMaps.HeatPath.toFlow
#print axioms RicciFlow.HarmonicMaps.HeatPath.toFlow
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_heat_and_cover
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_heat_and_cover
#check @RicciFlow.HarmonicMaps.exp_data
#print axioms RicciFlow.HarmonicMaps.exp_data
#check @RicciFlow.HarmonicMaps.exp_bijective
#print axioms RicciFlow.HarmonicMaps.exp_bijective
#check @RicciFlow.HarmonicMaps.invertible_of_onto
#print axioms RicciFlow.HarmonicMaps.invertible_of_onto
#check @RicciFlow.HarmonicMaps.exp_local
#print axioms RicciFlow.HarmonicMaps.exp_local
#check @RicciFlow.HarmonicMaps.endpoint_local
#print axioms RicciFlow.HarmonicMaps.endpoint_local
#check @RicciFlow.HarmonicMaps.LiftsTo
#print axioms RicciFlow.HarmonicMaps.LiftsTo
#check @RicciFlow.HarmonicMaps.extend_lift
#print axioms RicciFlow.HarmonicMaps.extend_lift
#check @RicciFlow.HarmonicMaps.lift_of_compact
#print axioms RicciFlow.HarmonicMaps.lift_of_compact
#check @RicciFlow.HarmonicMaps.lift_family
#print axioms RicciFlow.HarmonicMaps.lift_family
#check @RicciFlow.HarmonicMaps.sheets_of_lifts
#print axioms RicciFlow.HarmonicMaps.sheets_of_lifts
#check @RicciFlow.HarmonicMaps.escape_bound
#print axioms RicciFlow.HarmonicMaps.escape_bound
#check @RicciFlow.HarmonicMaps.speed_bound
#print axioms RicciFlow.HarmonicMaps.speed_bound
#check @RicciFlow.HarmonicMaps.radial_pair_bound
#print axioms RicciFlow.HarmonicMaps.radial_pair_bound
#check @RicciFlow.HarmonicMaps.radius_derivative
#print axioms RicciFlow.HarmonicMaps.radius_derivative
#check @RicciFlow.HarmonicMaps.exp_lifts
#print axioms RicciFlow.HarmonicMaps.exp_lifts
#check @RicciFlow.HarmonicMaps.exp_covering
#print axioms RicciFlow.HarmonicMaps.exp_covering
#check @RicciFlow.HarmonicMaps.endpoint_cover
#print axioms RicciFlow.HarmonicMaps.endpoint_cover
#check @RicciFlow.HarmonicMaps.smooth_minimum
#print axioms RicciFlow.HarmonicMaps.smooth_minimum
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_heat
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_heat
#check @RicciFlow.HarmonicMaps.tangent_limit
#print axioms RicciFlow.HarmonicMaps.tangent_limit
#check @RicciFlow.HarmonicMaps.tangent_continuous_on
#print axioms RicciFlow.HarmonicMaps.tangent_continuous_on
#check @RicciFlow.HarmonicMaps.square_continuous
#print axioms RicciFlow.HarmonicMaps.square_continuous
#check @RicciFlow.HarmonicMaps.retract_tangent_limit
#print axioms RicciFlow.HarmonicMaps.retract_tangent_limit
#check @RicciFlow.HarmonicMaps.density_limit
#print axioms RicciFlow.HarmonicMaps.density_limit
#check @RicciFlow.HarmonicMaps.energy_limit
#print axioms RicciFlow.HarmonicMaps.energy_limit
#check @RicciFlow.HarmonicMaps.SpatialBounds
#print axioms RicciFlow.HarmonicMaps.SpatialBounds
#check @RicciFlow.HarmonicMaps.compact_slices
#print axioms RicciFlow.HarmonicMaps.compact_slices
#check @RicciFlow.HarmonicMaps.family_bound
#print axioms RicciFlow.HarmonicMaps.family_bound
#check @RicciFlow.HarmonicMaps.SpatialSmoothing
#print axioms RicciFlow.HarmonicMaps.SpatialSmoothing
#check @RicciFlow.HarmonicMaps.attain_energy
#print axioms RicciFlow.HarmonicMaps.attain_energy
#check @RicciFlow.HarmonicMaps.harmonic_slice
#print axioms RicciFlow.HarmonicMaps.harmonic_slice
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_spatial_bounds
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_spatial_bounds
#check @RicciFlow.HarmonicMaps.HeatArc
#print axioms RicciFlow.HarmonicMaps.HeatArc
#check @RicciFlow.HarmonicMaps.HeatArc.density_cont
#print axioms RicciFlow.HarmonicMaps.HeatArc.density_cont
#check @RicciFlow.HarmonicMaps.HeatArc.energy_cont
#print axioms RicciFlow.HarmonicMaps.HeatArc.energy_cont
#check @RicciFlow.HarmonicMaps.HeatArc.same_class
#print axioms RicciFlow.HarmonicMaps.HeatArc.same_class
#check @RicciFlow.HarmonicMaps.HeatArc.around
#print axioms RicciFlow.HarmonicMaps.HeatArc.around
#check @RicciFlow.HarmonicMaps.HeatArc.interior_data
#print axioms RicciFlow.HarmonicMaps.HeatArc.interior_data
#check @RicciFlow.HarmonicMaps.HeatArc.energy_rate
#print axioms RicciFlow.HarmonicMaps.HeatArc.energy_rate
#check @RicciFlow.HarmonicMaps.HeatArc.energy_le
#print axioms RicciFlow.HarmonicMaps.HeatArc.energy_le
#check @RicciFlow.HarmonicMaps.HeatArc.harmonic_inside
#print axioms RicciFlow.HarmonicMaps.HeatArc.harmonic_inside
#check @RicciFlow.HarmonicMaps.mixedAcceleration
#print axioms RicciFlow.HarmonicMaps.mixedAcceleration
#check @RicciFlow.HarmonicMaps.adjointVector
#print axioms RicciFlow.HarmonicMaps.adjointVector
#check @RicciFlow.HarmonicMaps.adjoint_trace
#print axioms RicciFlow.HarmonicMaps.adjoint_trace
#check @RicciFlow.HarmonicMaps.SpatialBochner
#print axioms RicciFlow.HarmonicMaps.SpatialBochner
#check @RicciFlow.HarmonicMaps.spatial_estimate
#print axioms RicciFlow.HarmonicMaps.spatial_estimate
#check @RicciFlow.HarmonicMaps.smooth_density
#print axioms RicciFlow.HarmonicMaps.smooth_density
#check @RicciFlow.HarmonicMaps.HeatArc.flux_rate
#print axioms RicciFlow.HarmonicMaps.HeatArc.flux_rate
#check @RicciFlow.HarmonicMaps.HeatArc.density_regular
#print axioms RicciFlow.HarmonicMaps.HeatArc.density_regular
#check @RicciFlow.HarmonicMaps.DensityControl
#print axioms RicciFlow.HarmonicMaps.DensityControl
#check @RicciFlow.HarmonicMaps.control_from_spatial
#print axioms RicciFlow.HarmonicMaps.control_from_spatial
#check @RicciFlow.HarmonicMaps.shifted_heat
#print axioms RicciFlow.HarmonicMaps.shifted_heat
#check @RicciFlow.HarmonicMaps.barrier_bound
#print axioms RicciFlow.HarmonicMaps.barrier_bound
#check @RicciFlow.HarmonicMaps.scalar_majorant
#print axioms RicciFlow.HarmonicMaps.scalar_majorant
#check @RicciFlow.HarmonicMaps.ShortSmoothing
#print axioms RicciFlow.HarmonicMaps.ShortSmoothing
#check @RicciFlow.HarmonicMaps.uniform_restart
#print axioms RicciFlow.HarmonicMaps.uniform_restart
#check @RicciFlow.HarmonicMaps.restart_comparison
#print axioms RicciFlow.HarmonicMaps.restart_comparison
#check @RicciFlow.HarmonicMaps.FirstArc
#print axioms RicciFlow.HarmonicMaps.FirstArc
#check @RicciFlow.HarmonicMaps.bounded_representatives
#print axioms RicciFlow.HarmonicMaps.bounded_representatives
#check @RicciFlow.HarmonicMaps.attain_locally
#print axioms RicciFlow.HarmonicMaps.attain_locally
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_local_heat
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_local_heat
#check @RicciFlow.HarmonicMaps.surface_velocity_smooth
#print axioms RicciFlow.HarmonicMaps.surface_velocity_smooth
#check @RicciFlow.HarmonicMaps.surface_transverse_smooth
#print axioms RicciFlow.HarmonicMaps.surface_transverse_smooth
#check @RicciFlow.HarmonicMaps.pair_rate
#print axioms RicciFlow.HarmonicMaps.pair_rate
#check @RicciFlow.HarmonicMaps.surfaceFlux
#print axioms RicciFlow.HarmonicMaps.surfaceFlux
#check @RicciFlow.HarmonicMaps.surface_second
#print axioms RicciFlow.HarmonicMaps.surface_second
#check @RicciFlow.HarmonicMaps.frame_along
#print axioms RicciFlow.HarmonicMaps.frame_along
#check @RicciFlow.HarmonicMaps.launch_surface
#print axioms RicciFlow.HarmonicMaps.launch_surface
#check @RicciFlow.HarmonicMaps.laplacian_rays
#print axioms RicciFlow.HarmonicMaps.laplacian_rays
#check @RicciFlow.HarmonicMaps.adjoint_pair
#print axioms RicciFlow.HarmonicMaps.adjoint_pair
#check @RicciFlow.HarmonicMaps.source_trace
#print axioms RicciFlow.HarmonicMaps.source_trace
#check @RicciFlow.HarmonicMaps.second_at_double_zero
#print axioms RicciFlow.HarmonicMaps.second_at_double_zero
#check @RicciFlow.HarmonicMaps.second_trace
#print axioms RicciFlow.HarmonicMaps.second_trace
#check @RicciFlow.HarmonicMaps.jacobi_coordinate
#print axioms RicciFlow.HarmonicMaps.jacobi_coordinate
#check @RicciFlow.HarmonicMaps.stretchPair
#print axioms RicciFlow.HarmonicMaps.stretchPair
#check @RicciFlow.HarmonicMaps.smooth_stretch
#print axioms RicciFlow.HarmonicMaps.smooth_stretch
#check @RicciFlow.HarmonicMaps.resolve_stretch
#print axioms RicciFlow.HarmonicMaps.resolve_stretch
#check @RicciFlow.HarmonicMaps.stretch_difference
#print axioms RicciFlow.HarmonicMaps.stretch_difference
#check @RicciFlow.HarmonicMaps.jacobi_correction
#print axioms RicciFlow.HarmonicMaps.jacobi_correction
#check @RicciFlow.HarmonicMaps.transverse_pair
#print axioms RicciFlow.HarmonicMaps.transverse_pair
#check @RicciFlow.HarmonicMaps.mixed_at_origin
#print axioms RicciFlow.HarmonicMaps.mixed_at_origin
#check @RicciFlow.HarmonicMaps.axis_velocity
#print axioms RicciFlow.HarmonicMaps.axis_velocity
#check @RicciFlow.HarmonicMaps.axis_acceleration
#print axioms RicciFlow.HarmonicMaps.axis_acceleration
#check @RicciFlow.HarmonicMaps.crossing_rate
#print axioms RicciFlow.HarmonicMaps.crossing_rate
#check @RicciFlow.HarmonicMaps.corrected_ray
#print axioms RicciFlow.HarmonicMaps.corrected_ray
#check @RicciFlow.HarmonicMaps.launch_parallel
#print axioms RicciFlow.HarmonicMaps.launch_parallel
#check @RicciFlow.HarmonicMaps.launch_flux
#print axioms RicciFlow.HarmonicMaps.launch_flux
#check @RicciFlow.HarmonicMaps.flux_trace
#print axioms RicciFlow.HarmonicMaps.flux_trace
#check @RicciFlow.HarmonicMaps.density_trace
#print axioms RicciFlow.HarmonicMaps.density_trace
#check @RicciFlow.HarmonicMaps.ray_frames
#print axioms RicciFlow.HarmonicMaps.ray_frames
#check @RicciFlow.HarmonicMaps.trace_balance
#print axioms RicciFlow.HarmonicMaps.trace_balance
#check @RicciFlow.HarmonicMaps.spatial_bochner
#print axioms RicciFlow.HarmonicMaps.spatial_bochner
#check @RicciFlow.HarmonicMaps.density_control
#print axioms RicciFlow.HarmonicMaps.density_control
#check @RicciFlow.HarmonicMaps.bounded_smooth
#print axioms RicciFlow.HarmonicMaps.bounded_smooth
#check @RicciFlow.HarmonicMaps.attain_smooth
#print axioms RicciFlow.HarmonicMaps.attain_smooth
#check @RicciFlow.HarmonicMaps.exists_smooth_minimizer
#print axioms RicciFlow.HarmonicMaps.exists_smooth_minimizer
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_short_heat
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_short_heat
#check @RicciFlow.HarmonicMaps.average_limit
#print axioms RicciFlow.HarmonicMaps.average_limit
#check @RicciFlow.HarmonicMaps.average_derivative
#print axioms RicciFlow.HarmonicMaps.average_derivative
#check @RicciFlow.HarmonicMaps.moving_average
#print axioms RicciFlow.HarmonicMaps.moving_average
#check @RicciFlow.HarmonicMaps.uniform_eventually
#print axioms RicciFlow.HarmonicMaps.uniform_eventually
#check @RicciFlow.HarmonicMaps.cutoff_extension
#print axioms RicciFlow.HarmonicMaps.cutoff_extension
#check @RicciFlow.HarmonicMaps.moving_tangent
#print axioms RicciFlow.HarmonicMaps.moving_tangent
#check @RicciFlow.HarmonicMaps.moving_retraction
#print axioms RicciFlow.HarmonicMaps.moving_retraction
#check @RicciFlow.HarmonicMaps.moving_density
#print axioms RicciFlow.HarmonicMaps.moving_density
#check @RicciFlow.HarmonicMaps.compact_uniform
#print axioms RicciFlow.HarmonicMaps.compact_uniform
#check @RicciFlow.HarmonicMaps.smooth_competitors
#print axioms RicciFlow.HarmonicMaps.smooth_competitors
#check @RicciFlow.HarmonicMaps.approximate_energy
#print axioms RicciFlow.HarmonicMaps.approximate_energy
#check @RicciFlow.HarmonicMaps.compare_of_smooth
#print axioms RicciFlow.HarmonicMaps.compare_of_smooth
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_smoothing
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_smoothing
#check @RicciFlow.HarmonicMaps.harmonic_minimum_c1
#print axioms RicciFlow.HarmonicMaps.harmonic_minimum_c1
#check @RicciFlow.HarmonicMaps.model_speed
#print axioms RicciFlow.HarmonicMaps.model_speed
#check @RicciFlow.HarmonicMaps.twice_curve
#print axioms RicciFlow.HarmonicMaps.twice_curve
#check @RicciFlow.HarmonicMaps.linear_acceleration
#print axioms RicciFlow.HarmonicMaps.linear_acceleration
#check @RicciFlow.HarmonicMaps.smooth_acceleration
#print axioms RicciFlow.HarmonicMaps.smooth_acceleration
#check @RicciFlow.HarmonicMaps.pushVector
#print axioms RicciFlow.HarmonicMaps.pushVector
#check @RicciFlow.HarmonicMaps.bending
#print axioms RicciFlow.HarmonicMaps.bending
#check @RicciFlow.HarmonicMaps.observed_acceleration
#print axioms RicciFlow.HarmonicMaps.observed_acceleration
#check @RicciFlow.HarmonicMaps.bending_test
#print axioms RicciFlow.HarmonicMaps.bending_test
#check @RicciFlow.HarmonicMaps.bending_scale
#print axioms RicciFlow.HarmonicMaps.bending_scale
#check @RicciFlow.HarmonicMaps.embedded_acceleration
#print axioms RicciFlow.HarmonicMaps.embedded_acceleration
#check @RicciFlow.HarmonicMaps.retract_lift
#print axioms RicciFlow.HarmonicMaps.retract_lift
#check @RicciFlow.HarmonicMaps.tubeForce
#print axioms RicciFlow.HarmonicMaps.tubeForce
#check @RicciFlow.HarmonicMaps.tube_force_smooth
#print axioms RicciFlow.HarmonicMaps.tube_force_smooth
#check @RicciFlow.HarmonicMaps.tube_force_scale
#print axioms RicciFlow.HarmonicMaps.tube_force_scale
#check @RicciFlow.HarmonicMaps.defectTerm
#print axioms RicciFlow.HarmonicMaps.defectTerm
#check @RicciFlow.HarmonicMaps.projection_smooth
#print axioms RicciFlow.HarmonicMaps.projection_smooth
#check @RicciFlow.HarmonicMaps.projection_speed
#print axioms RicciFlow.HarmonicMaps.projection_speed
#check @RicciFlow.HarmonicMaps.force_embedded
#print axioms RicciFlow.HarmonicMaps.force_embedded
#check @RicciFlow.HarmonicMaps.defect_embedded
#print axioms RicciFlow.HarmonicMaps.defect_embedded
#check @RicciFlow.HarmonicMaps.defect_projected
#print axioms RicciFlow.HarmonicMaps.defect_projected
#check @RicciFlow.HarmonicMaps.defect_control
#print axioms RicciFlow.HarmonicMaps.defect_control
#check @RicciFlow.HarmonicMaps.absorb_gradient
#print axioms RicciFlow.HarmonicMaps.absorb_gradient
#check @RicciFlow.HarmonicMaps.barrier
#print axioms RicciFlow.HarmonicMaps.barrier
#check @RicciFlow.HarmonicMaps.barrierRate
#print axioms RicciFlow.HarmonicMaps.barrierRate
#check @RicciFlow.HarmonicMaps.barrier_derivative
#print axioms RicciFlow.HarmonicMaps.barrier_derivative
#check @RicciFlow.HarmonicMaps.barrier_second
#print axioms RicciFlow.HarmonicMaps.barrier_second
#check @RicciFlow.HarmonicMaps.barrier_ray
#print axioms RicciFlow.HarmonicMaps.barrier_ray
#check @RicciFlow.HarmonicMaps.flatTrace
#print axioms RicciFlow.HarmonicMaps.flatTrace
#check @RicciFlow.HarmonicMaps.AmbientArc
#print axioms RicciFlow.HarmonicMaps.AmbientArc
#check @RicciFlow.HarmonicMaps.flat_trace_frame
#print axioms RicciFlow.HarmonicMaps.flat_trace_frame
#check @RicciFlow.HarmonicMaps.AmbientArc.trace_cont
#print axioms RicciFlow.HarmonicMaps.AmbientArc.trace_cont
#check @RicciFlow.HarmonicMaps.AmbientArc.pair_compact
#print axioms RicciFlow.HarmonicMaps.AmbientArc.pair_compact
#check @RicciFlow.HarmonicMaps.barrier_smooth
#print axioms RicciFlow.HarmonicMaps.barrier_smooth
#check @RicciFlow.HarmonicMaps.AmbientArc.barrier_inequality
#print axioms RicciFlow.HarmonicMaps.AmbientArc.barrier_inequality
#check @RicciFlow.HarmonicMaps.AmbientArc.fixed
#print axioms RicciFlow.HarmonicMaps.AmbientArc.fixed
#check @RicciFlow.HarmonicMaps.corrected_acceleration
#print axioms RicciFlow.HarmonicMaps.corrected_acceleration
#check @RicciFlow.HarmonicMaps.AmbientArc.intrinsic
#print axioms RicciFlow.HarmonicMaps.AmbientArc.intrinsic
#check @RicciFlow.HarmonicMaps.AmbientArc.readback
#print axioms RicciFlow.HarmonicMaps.AmbientArc.readback
#check @RicciFlow.HarmonicMaps.embedding_bound
#print axioms RicciFlow.HarmonicMaps.embedding_bound
#check @RicciFlow.HarmonicMaps.flat_trace_bound
#print axioms RicciFlow.HarmonicMaps.flat_trace_bound
#check @RicciFlow.HarmonicMaps.AmbientBounds
#print axioms RicciFlow.HarmonicMaps.AmbientBounds
#check @RicciFlow.HarmonicMaps.finite_envelope
#print axioms RicciFlow.HarmonicMaps.finite_envelope
#check @RicciFlow.HarmonicMaps.compose_bounds
#print axioms RicciFlow.HarmonicMaps.compose_bounds
#check @RicciFlow.HarmonicMaps.ambient_to_spatial
#print axioms RicciFlow.HarmonicMaps.ambient_to_spatial
#check @RicciFlow.HarmonicMaps.quadratic_cutoff
#print axioms RicciFlow.HarmonicMaps.quadratic_cutoff
#check @RicciFlow.HarmonicMaps.no_first_exit
#print axioms RicciFlow.HarmonicMaps.no_first_exit
#check @RicciFlow.HarmonicMaps.AmbientArc.restrict_force
#print axioms RicciFlow.HarmonicMaps.AmbientArc.restrict_force
#check @RicciFlow.HarmonicMaps.AmbientArc.remove_cutoff
#print axioms RicciFlow.HarmonicMaps.AmbientArc.remove_cutoff
#check @RicciFlow.HarmonicMaps.EuclideanSmoothing
#print axioms RicciFlow.HarmonicMaps.EuclideanSmoothing
#check @RicciFlow.HarmonicMaps.discrete_smoothing
#print axioms RicciFlow.HarmonicMaps.discrete_smoothing
#check @RicciFlow.HarmonicMaps.short_smoothing_of_euclidean
#print axioms RicciFlow.HarmonicMaps.short_smoothing_of_euclidean
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_euclidean
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_euclidean
#check @RicciFlow.HarmonicMaps.paired_harnack
#print axioms RicciFlow.HarmonicMaps.paired_harnack
#check @RicciFlow.HarmonicMaps.heat_constant
#print axioms RicciFlow.HarmonicMaps.heat_constant
#check @RicciFlow.HarmonicMaps.signed_gradient
#print axioms RicciFlow.HarmonicMaps.signed_gradient
#check @RicciFlow.HarmonicMaps.gradient_from_initial
#print axioms RicciFlow.HarmonicMaps.gradient_from_initial
#check @RicciFlow.HarmonicMaps.heatSlope
#print axioms RicciFlow.HarmonicMaps.heatSlope
#check @RicciFlow.HarmonicMaps.first_heat_gain
#print axioms RicciFlow.HarmonicMaps.first_heat_gain
#check @RicciFlow.HarmonicMaps.integrate_gain
#print axioms RicciFlow.HarmonicMaps.integrate_gain
#check @RicciFlow.HarmonicMaps.integrated_heat_gain
#print axioms RicciFlow.HarmonicMaps.integrated_heat_gain
#check @RicciFlow.HarmonicMaps.length_gap
#print axioms RicciFlow.HarmonicMaps.length_gap
#check @RicciFlow.HarmonicMaps.heat_slope_stability
#print axioms RicciFlow.HarmonicMaps.heat_slope_stability
#check @RicciFlow.HarmonicMaps.heat_slope_continuous
#print axioms RicciFlow.HarmonicMaps.heat_slope_continuous
#check @RicciFlow.HarmonicMaps.moving_heat_slope
#print axioms RicciFlow.HarmonicMaps.moving_heat_slope
#check @RicciFlow.HarmonicMaps.continuous_heat_gain
#print axioms RicciFlow.HarmonicMaps.continuous_heat_gain
#check @RicciFlow.HarmonicMaps.heatAverage
#print axioms RicciFlow.HarmonicMaps.heatAverage
#check @RicciFlow.HarmonicMaps.heat_average_bound
#print axioms RicciFlow.HarmonicMaps.heat_average_bound
#check @RicciFlow.HarmonicMaps.heat_average_sub
#print axioms RicciFlow.HarmonicMaps.heat_average_sub
#check @RicciFlow.HarmonicMaps.heat_average_slice
#print axioms RicciFlow.HarmonicMaps.heat_average_slice
#check @RicciFlow.HarmonicMaps.heat_average_smooth
#print axioms RicciFlow.HarmonicMaps.heat_average_smooth
#check @RicciFlow.HarmonicMaps.heat_average_gain
#print axioms RicciFlow.HarmonicMaps.heat_average_gain
#check @RicciFlow.HarmonicMaps.heat_average_differential
#print axioms RicciFlow.HarmonicMaps.heat_average_differential
#check @RicciFlow.HarmonicMaps.heat_average_continuous
#print axioms RicciFlow.HarmonicMaps.heat_average_continuous
#check @RicciFlow.HarmonicMaps.plot_speed_bound
#print axioms RicciFlow.HarmonicMaps.plot_speed_bound
#check @RicciFlow.HarmonicMaps.heat_plot_smooth
#print axioms RicciFlow.HarmonicMaps.heat_plot_smooth
#check @RicciFlow.HarmonicMaps.heat_plot_gain
#print axioms RicciFlow.HarmonicMaps.heat_plot_gain
#check @RicciFlow.HarmonicMaps.heat_plot_regular
#print axioms RicciFlow.HarmonicMaps.heat_plot_regular
#check @RicciFlow.HarmonicMaps.heat_plot_fixed
#print axioms RicciFlow.HarmonicMaps.heat_plot_fixed
#check @RicciFlow.HarmonicMaps.heat_plot_stability
#print axioms RicciFlow.HarmonicMaps.heat_plot_stability
#check @RicciFlow.HarmonicMaps.heat_plot_continuous
#print axioms RicciFlow.HarmonicMaps.heat_plot_continuous
#check @RicciFlow.HarmonicMaps.integral_sqrt_bound
#print axioms RicciFlow.HarmonicMaps.integral_sqrt_bound
#check @RicciFlow.HarmonicMaps.inv_sqrt_integrable
#print axioms RicciFlow.HarmonicMaps.inv_sqrt_integrable
#check @RicciFlow.HarmonicMaps.continuous_moving_integral
#print axioms RicciFlow.HarmonicMaps.continuous_moving_integral
#check @RicciFlow.HarmonicMaps.heatResponse
#print axioms RicciFlow.HarmonicMaps.heatResponse
#check @RicciFlow.HarmonicMaps.forcing_delay
#print axioms RicciFlow.HarmonicMaps.forcing_delay
#check @RicciFlow.HarmonicMaps.heat_response_integrable
#print axioms RicciFlow.HarmonicMaps.heat_response_integrable
#check @RicciFlow.HarmonicMaps.heat_response_bound
#print axioms RicciFlow.HarmonicMaps.heat_response_bound
#check @RicciFlow.HarmonicMaps.heat_response_continuous
#print axioms RicciFlow.HarmonicMaps.heat_response_continuous
#check @RicciFlow.HarmonicMaps.response_slope_continuous
#print axioms RicciFlow.HarmonicMaps.response_slope_continuous
#check @RicciFlow.HarmonicMaps.heat_response_hasFDerivAt
#print axioms RicciFlow.HarmonicMaps.heat_response_hasFDerivAt
#check @RicciFlow.HarmonicMaps.heat_response_gain
#print axioms RicciFlow.HarmonicMaps.heat_response_gain
#check @RicciFlow.HarmonicMaps.heat_response_joint
#print axioms RicciFlow.HarmonicMaps.heat_response_joint
#check @RicciFlow.HarmonicMaps.heat_response_c1
#print axioms RicciFlow.HarmonicMaps.heat_response_c1
#check @RicciFlow.HarmonicMaps.derivative_via_retraction
#print axioms RicciFlow.HarmonicMaps.derivative_via_retraction
#check @RicciFlow.HarmonicMaps.heat_response_intrinsic
#print axioms RicciFlow.HarmonicMaps.heat_response_intrinsic
#check @RicciFlow.HarmonicMaps.heat_response_unit
#print axioms RicciFlow.HarmonicMaps.heat_response_unit
#check @RicciFlow.HarmonicMaps.SpatialC1
#print axioms RicciFlow.HarmonicMaps.SpatialC1
#check @RicciFlow.HarmonicMaps.push_add
#print axioms RicciFlow.HarmonicMaps.push_add
#check @RicciFlow.HarmonicMaps.push_sub
#print axioms RicciFlow.HarmonicMaps.push_sub
#check @RicciFlow.HarmonicMaps.SpatialC1.add
#print axioms RicciFlow.HarmonicMaps.SpatialC1.add
#check @RicciFlow.HarmonicMaps.push_observe
#print axioms RicciFlow.HarmonicMaps.push_observe
#check @RicciFlow.HarmonicMaps.spatial_components
#print axioms RicciFlow.HarmonicMaps.spatial_components
#check @RicciFlow.HarmonicMaps.forceComponent
#print axioms RicciFlow.HarmonicMaps.forceComponent
#check @RicciFlow.HarmonicMaps.force_component_continuous
#print axioms RicciFlow.HarmonicMaps.force_component_continuous
#check @RicciFlow.HarmonicMaps.force_component_le
#print axioms RicciFlow.HarmonicMaps.force_component_le
#check @RicciFlow.HarmonicMaps.vectorResponse
#print axioms RicciFlow.HarmonicMaps.vectorResponse
#check @RicciFlow.HarmonicMaps.vector_response_c1
#print axioms RicciFlow.HarmonicMaps.vector_response_c1
#check @RicciFlow.HarmonicMaps.vector_response_zero
#print axioms RicciFlow.HarmonicMaps.vector_response_zero
#check @RicciFlow.HarmonicMaps.vector_response_sub
#print axioms RicciFlow.HarmonicMaps.vector_response_sub
#check @RicciFlow.HarmonicMaps.jetPair
#print axioms RicciFlow.HarmonicMaps.jetPair
#check @RicciFlow.HarmonicMaps.JetBound
#print axioms RicciFlow.HarmonicMaps.JetBound
#check @RicciFlow.HarmonicMaps.JetBound.mono
#print axioms RicciFlow.HarmonicMaps.JetBound.mono
#check @RicciFlow.HarmonicMaps.JetBound.restrict
#print axioms RicciFlow.HarmonicMaps.JetBound.restrict
#check @RicciFlow.HarmonicMaps.JetBound.add
#print axioms RicciFlow.HarmonicMaps.JetBound.add
#check @RicciFlow.HarmonicMaps.JetBound.difference
#print axioms RicciFlow.HarmonicMaps.JetBound.difference
#check @RicciFlow.HarmonicMaps.norm_components
#print axioms RicciFlow.HarmonicMaps.norm_components
#check @RicciFlow.HarmonicMaps.vector_response_gain
#print axioms RicciFlow.HarmonicMaps.vector_response_gain
#check @RicciFlow.HarmonicMaps.force_diagonal
#print axioms RicciFlow.HarmonicMaps.force_diagonal
#check @RicciFlow.HarmonicMaps.forceTrace
#print axioms RicciFlow.HarmonicMaps.forceTrace
#check @RicciFlow.HarmonicMaps.force_trace_frame
#print axioms RicciFlow.HarmonicMaps.force_trace_frame
#check @RicciFlow.HarmonicMaps.jet_pair_continuous
#print axioms RicciFlow.HarmonicMaps.jet_pair_continuous
#check @RicciFlow.HarmonicMaps.force_trace_continuous
#print axioms RicciFlow.HarmonicMaps.force_trace_continuous
#check @RicciFlow.HarmonicMaps.force_trace_bounds
#print axioms RicciFlow.HarmonicMaps.force_trace_bounds
#check @RicciFlow.HarmonicMaps.forcing_fixed_point
#print axioms RicciFlow.HarmonicMaps.forcing_fixed_point
#check @RicciFlow.HarmonicMaps.small_force_time
#print axioms RicciFlow.HarmonicMaps.small_force_time
#check @RicciFlow.HarmonicMaps.response_difference
#print axioms RicciFlow.HarmonicMaps.response_difference
#check @RicciFlow.HarmonicMaps.forceUpdate
#print axioms RicciFlow.HarmonicMaps.forceUpdate
#check @RicciFlow.HarmonicMaps.quadratic_integral_equation
#print axioms RicciFlow.HarmonicMaps.quadratic_integral_equation
#check @RicciFlow.HarmonicMaps.heat_gradient_time
#print axioms RicciFlow.HarmonicMaps.heat_gradient_time
#check @RicciFlow.HarmonicMaps.heat_gradient_subsolution
#print axioms RicciFlow.HarmonicMaps.heat_gradient_subsolution
#check @RicciFlow.HarmonicMaps.heat_gradient_propagation
#print axioms RicciFlow.HarmonicMaps.heat_gradient_propagation
#check @RicciFlow.HarmonicMaps.closed_slice_derivative
#print axioms RicciFlow.HarmonicMaps.closed_slice_derivative
#check @RicciFlow.HarmonicMaps.spatial_of_closed_slab
#print axioms RicciFlow.HarmonicMaps.spatial_of_closed_slab
#check @RicciFlow.HarmonicMaps.initialComponent
#print axioms RicciFlow.HarmonicMaps.initialComponent
#check @RicciFlow.HarmonicMaps.freeHeat
#print axioms RicciFlow.HarmonicMaps.freeHeat
#check @RicciFlow.HarmonicMaps.free_heat_zero
#print axioms RicciFlow.HarmonicMaps.free_heat_zero
#check @RicciFlow.HarmonicMaps.free_heat_kernel
#print axioms RicciFlow.HarmonicMaps.free_heat_kernel
#check @RicciFlow.HarmonicMaps.free_heat_c1
#print axioms RicciFlow.HarmonicMaps.free_heat_c1
#check @RicciFlow.HarmonicMaps.component_gradient_le
#print axioms RicciFlow.HarmonicMaps.component_gradient_le
#check @RicciFlow.HarmonicMaps.free_heat_value
#print axioms RicciFlow.HarmonicMaps.free_heat_value
#check @RicciFlow.HarmonicMaps.free_heat_direction
#print axioms RicciFlow.HarmonicMaps.free_heat_direction
#check @RicciFlow.HarmonicMaps.free_heat_bound
#print axioms RicciFlow.HarmonicMaps.free_heat_bound
#check @RicciFlow.HarmonicMaps.MildArc
#print axioms RicciFlow.HarmonicMaps.MildArc
#check @RicciFlow.HarmonicMaps.uniform_mild_existence
#print axioms RicciFlow.HarmonicMaps.uniform_mild_existence
#check @RicciFlow.HarmonicMaps.heat_average_add_time
#print axioms RicciFlow.HarmonicMaps.heat_average_add_time
#check @RicciFlow.HarmonicMaps.heatObservation
#print axioms RicciFlow.HarmonicMaps.heatObservation
#check @RicciFlow.HarmonicMaps.heatSlice
#print axioms RicciFlow.HarmonicMaps.heatSlice
#check @RicciFlow.HarmonicMaps.heat_slice_apply
#print axioms RicciFlow.HarmonicMaps.heat_slice_apply
#check @RicciFlow.HarmonicMaps.heated_forcing_integrable
#print axioms RicciFlow.HarmonicMaps.heated_forcing_integrable
#check @RicciFlow.HarmonicMaps.heat_response_as_integral
#print axioms RicciFlow.HarmonicMaps.heat_response_as_integral
#check @RicciFlow.HarmonicMaps.heat_restart
#print axioms RicciFlow.HarmonicMaps.heat_restart
#check @RicciFlow.HarmonicMaps.restart_derivative
#print axioms RicciFlow.HarmonicMaps.restart_derivative
#check @RicciFlow.HarmonicMaps.identify_forcing
#print axioms RicciFlow.HarmonicMaps.identify_forcing
#check @RicciFlow.HarmonicMaps.smooth_mild_equation
#print axioms RicciFlow.HarmonicMaps.smooth_mild_equation
#check @RicciFlow.HarmonicMaps.MildArc.SmoothInterior
#print axioms RicciFlow.HarmonicMaps.MildArc.SmoothInterior
#check @RicciFlow.HarmonicMaps.MildArc.smooth_slice
#print axioms RicciFlow.HarmonicMaps.MildArc.smooth_slice
#check @RicciFlow.HarmonicMaps.MildArc.coordinate_equation
#print axioms RicciFlow.HarmonicMaps.MildArc.coordinate_equation
#check @RicciFlow.HarmonicMaps.MildArc.classical
#print axioms RicciFlow.HarmonicMaps.MildArc.classical
#check @RicciFlow.HarmonicMaps.MildArc.toAmbient
#print axioms RicciFlow.HarmonicMaps.MildArc.toAmbient
#check @RicciFlow.HarmonicMaps.JetBound.direction
#print axioms RicciFlow.HarmonicMaps.JetBound.direction
#check @RicciFlow.HarmonicMaps.MildArc.plot_first
#print axioms RicciFlow.HarmonicMaps.MildArc.plot_first
#check @RicciFlow.HarmonicMaps.mild_low_orders
#print axioms RicciFlow.HarmonicMaps.mild_low_orders
#check @RicciFlow.HarmonicMaps.InteriorSmoothing
#print axioms RicciFlow.HarmonicMaps.InteriorSmoothing
#check @RicciFlow.HarmonicMaps.euclidean_smoothing_of_interior
#print axioms RicciFlow.HarmonicMaps.euclidean_smoothing_of_interior
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_interior
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_interior
#check @RicciFlow.HarmonicMaps.heat_slice_distance
#print axioms RicciFlow.HarmonicMaps.heat_slice_distance
#check @RicciFlow.HarmonicMaps.heat_slice_continuous
#print axioms RicciFlow.HarmonicMaps.heat_slice_continuous
#check @RicciFlow.HarmonicMaps.right_derivative_of_triangle
#print axioms RicciFlow.HarmonicMaps.right_derivative_of_triangle
#check @RicciFlow.HarmonicMaps.heat_frozen_derivative
#print axioms RicciFlow.HarmonicMaps.heat_frozen_derivative
#check @RicciFlow.HarmonicMaps.heat_triangle_continuous
#print axioms RicciFlow.HarmonicMaps.heat_triangle_continuous
#check @RicciFlow.HarmonicMaps.mild_right_derivative
#print axioms RicciFlow.HarmonicMaps.mild_right_derivative
#check @RicciFlow.HarmonicMaps.SpatialJet
#print axioms RicciFlow.HarmonicMaps.SpatialJet
#check @RicciFlow.HarmonicMaps.SpatialJet.field
#print axioms RicciFlow.HarmonicMaps.SpatialJet.field
#check @RicciFlow.HarmonicMaps.SpatialJet.trim
#print axioms RicciFlow.HarmonicMaps.SpatialJet.trim
#check @RicciFlow.HarmonicMaps.SpatialJet.congr
#print axioms RicciFlow.HarmonicMaps.SpatialJet.congr
#check @RicciFlow.HarmonicMaps.SpatialJet.plus
#print axioms RicciFlow.HarmonicMaps.SpatialJet.plus
#check @RicciFlow.HarmonicMaps.SpatialJet.linear
#print axioms RicciFlow.HarmonicMaps.SpatialJet.linear
#check @RicciFlow.HarmonicMaps.SpatialJet.pair
#print axioms RicciFlow.HarmonicMaps.SpatialJet.pair
#check @RicciFlow.HarmonicMaps.SpatialJet.observe
#print axioms RicciFlow.HarmonicMaps.SpatialJet.observe
#check @RicciFlow.HarmonicMaps.SpatialJet.pull
#print axioms RicciFlow.HarmonicMaps.SpatialJet.pull
#check @RicciFlow.HarmonicMaps.right_derivative_integral
#print axioms RicciFlow.HarmonicMaps.right_derivative_integral
#check @RicciFlow.HarmonicMaps.derivative_of_time_integral
#print axioms RicciFlow.HarmonicMaps.derivative_of_time_integral
#check @RicciFlow.HarmonicMaps.space_time_integral
#print axioms RicciFlow.HarmonicMaps.space_time_integral
#check @RicciFlow.HarmonicMaps.time_derivative_of_spatial
#print axioms RicciFlow.HarmonicMaps.time_derivative_of_spatial
#check @RicciFlow.HarmonicMaps.joint_step
#print axioms RicciFlow.HarmonicMaps.joint_step
#check @RicciFlow.HarmonicMaps.SpatialJet.lower
#print axioms RicciFlow.HarmonicMaps.SpatialJet.lower
#check @RicciFlow.HarmonicMaps.spatial_jet_upgrade
#print axioms RicciFlow.HarmonicMaps.spatial_jet_upgrade
#check @RicciFlow.HarmonicMaps.LocalSpatialBounds
#print axioms RicciFlow.HarmonicMaps.LocalSpatialBounds
#check @RicciFlow.HarmonicMaps.spatial_derivative_continuous
#print axioms RicciFlow.HarmonicMaps.spatial_derivative_continuous
#check @RicciFlow.HarmonicMaps.continuous_spatial_jets
#print axioms RicciFlow.HarmonicMaps.continuous_spatial_jets
#check @RicciFlow.HarmonicMaps.spatial_jet_local
#print axioms RicciFlow.HarmonicMaps.spatial_jet_local
#check @RicciFlow.HarmonicMaps.spatial_jet_sum
#print axioms RicciFlow.HarmonicMaps.spatial_jet_sum
#check @RicciFlow.HarmonicMaps.ray_jets
#print axioms RicciFlow.HarmonicMaps.ray_jets
#check @RicciFlow.HarmonicMaps.geodesic_plot
#print axioms RicciFlow.HarmonicMaps.geodesic_plot
#check @RicciFlow.HarmonicMaps.laplacian_frame_rays
#print axioms RicciFlow.HarmonicMaps.laplacian_frame_rays
#check @RicciFlow.HarmonicMaps.spatialRate
#print axioms RicciFlow.HarmonicMaps.spatialRate
#check @RicciFlow.HarmonicMaps.spatial_rate_observe
#print axioms RicciFlow.HarmonicMaps.spatial_rate_observe
#check @RicciFlow.HarmonicMaps.spatial_rate_frame
#print axioms RicciFlow.HarmonicMaps.spatial_rate_frame
#check @RicciFlow.HarmonicMaps.PlotJets
#print axioms RicciFlow.HarmonicMaps.PlotJets
#check @RicciFlow.HarmonicMaps.rate_summand_jets
#print axioms RicciFlow.HarmonicMaps.rate_summand_jets
#check @RicciFlow.HarmonicMaps.spatial_rate_jets
#print axioms RicciFlow.HarmonicMaps.spatial_rate_jets
#check @RicciFlow.HarmonicMaps.MildArc.forward
#print axioms RicciFlow.HarmonicMaps.MildArc.forward
#check @RicciFlow.HarmonicMaps.PlotJets.time_continuous
#print axioms RicciFlow.HarmonicMaps.PlotJets.time_continuous
#check @RicciFlow.HarmonicMaps.MildArc.time_derivative
#print axioms RicciFlow.HarmonicMaps.MildArc.time_derivative
#check @RicciFlow.HarmonicMaps.MildArc.all_jets
#print axioms RicciFlow.HarmonicMaps.MildArc.all_jets
#check @RicciFlow.HarmonicMaps.MildArc.smooth_of_jets
#print axioms RicciFlow.HarmonicMaps.MildArc.smooth_of_jets
#check @RicciFlow.HarmonicMaps.MildArc.smooth_of_spatial_bounds
#print axioms RicciFlow.HarmonicMaps.MildArc.smooth_of_spatial_bounds
#check @RicciFlow.HarmonicMaps.response_interval
#print axioms RicciFlow.HarmonicMaps.response_interval
#check @RicciFlow.HarmonicMaps.mild_shift
#print axioms RicciFlow.HarmonicMaps.mild_shift
#check @RicciFlow.HarmonicMaps.MildArc.startAt
#print axioms RicciFlow.HarmonicMaps.MildArc.startAt
#check @RicciFlow.HarmonicMaps.MildArc.window
#print axioms RicciFlow.HarmonicMaps.MildArc.window
#check @RicciFlow.HarmonicMaps.MildArc.window_bounds
#print axioms RicciFlow.HarmonicMaps.MildArc.window_bounds
#check @RicciFlow.HarmonicMaps.SnapshotSmoothing
#print axioms RicciFlow.HarmonicMaps.SnapshotSmoothing
#check @RicciFlow.HarmonicMaps.snapshot_family
#print axioms RicciFlow.HarmonicMaps.snapshot_family
#check @RicciFlow.HarmonicMaps.MildArc.smooth_at_every_time
#print axioms RicciFlow.HarmonicMaps.MildArc.smooth_at_every_time
#check @RicciFlow.HarmonicMaps.uniform_of_sequence
#print axioms RicciFlow.HarmonicMaps.uniform_of_sequence
#check @RicciFlow.HarmonicMaps.MildArc.local_of_snapshot
#print axioms RicciFlow.HarmonicMaps.MildArc.local_of_snapshot
#check @RicciFlow.HarmonicMaps.interior_smoothing_of_snapshot
#print axioms RicciFlow.HarmonicMaps.interior_smoothing_of_snapshot
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_snapshot
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_snapshot
#check @RicciFlow.HarmonicMaps.DrivenHeat
#print axioms RicciFlow.HarmonicMaps.DrivenHeat
#check @RicciFlow.HarmonicMaps.DrivenHeat.restart
#print axioms RicciFlow.HarmonicMaps.DrivenHeat.restart
#check @RicciFlow.HarmonicMaps.DrivenHeat.update
#print axioms RicciFlow.HarmonicMaps.DrivenHeat.update
#check @RicciFlow.HarmonicMaps.DrivenHeat.update_eq
#print axioms RicciFlow.HarmonicMaps.DrivenHeat.update_eq
#check @RicciFlow.HarmonicMaps.DrivenHeat.update_continuous
#print axioms RicciFlow.HarmonicMaps.DrivenHeat.update_continuous
#check @RicciFlow.HarmonicMaps.MildArc.redrive
#print axioms RicciFlow.HarmonicMaps.MildArc.redrive
#check @RicciFlow.HarmonicMaps.MildArc.redrive_sub
#print axioms RicciFlow.HarmonicMaps.MildArc.redrive_sub
#check @RicciFlow.HarmonicMaps.picard_step
#print axioms RicciFlow.HarmonicMaps.picard_step
#check @RicciFlow.HarmonicMaps.picard_paths
#print axioms RicciFlow.HarmonicMaps.picard_paths
#check @RicciFlow.HarmonicMaps.ScaledJets
#print axioms RicciFlow.HarmonicMaps.ScaledJets
#check @RicciFlow.HarmonicMaps.ScaledJets.enlarge
#print axioms RicciFlow.HarmonicMaps.ScaledJets.enlarge
#check @RicciFlow.HarmonicMaps.ScaledJets.rescale
#print axioms RicciFlow.HarmonicMaps.ScaledJets.rescale
#check @RicciFlow.HarmonicMaps.ScaledJets.unscale
#print axioms RicciFlow.HarmonicMaps.ScaledJets.unscale
#check @RicciFlow.HarmonicMaps.scaled_jets_compact
#print axioms RicciFlow.HarmonicMaps.scaled_jets_compact
#check @RicciFlow.HarmonicMaps.ScaledJets.compose
#print axioms RicciFlow.HarmonicMaps.ScaledJets.compose
#check @RicciFlow.HarmonicMaps.ScaledJets.zip
#print axioms RicciFlow.HarmonicMaps.ScaledJets.zip
#check @RicciFlow.HarmonicMaps.first_order_estimate
#print axioms RicciFlow.HarmonicMaps.first_order_estimate
#check @RicciFlow.HarmonicMaps.SourcePlot
#print axioms RicciFlow.HarmonicMaps.SourcePlot
#check @RicciFlow.HarmonicMaps.SourcePlot.controls
#print axioms RicciFlow.HarmonicMaps.SourcePlot.controls
#check @RicciFlow.HarmonicMaps.SourcePlot.controls_mono
#print axioms RicciFlow.HarmonicMaps.SourcePlot.controls_mono
#check @RicciFlow.HarmonicMaps.SourcePlot.transfer
#print axioms RicciFlow.HarmonicMaps.SourcePlot.transfer
#check @RicciFlow.HarmonicMaps.SourcePlot.traceSymbol
#print axioms RicciFlow.HarmonicMaps.SourcePlot.traceSymbol
#check @RicciFlow.HarmonicMaps.SourcePlot.symbol_frame
#print axioms RicciFlow.HarmonicMaps.SourcePlot.symbol_frame
#check @RicciFlow.HarmonicMaps.SourcePlot.symbol_smooth
#print axioms RicciFlow.HarmonicMaps.SourcePlot.symbol_smooth
#check @RicciFlow.HarmonicMaps.SourcePlot.symbol_eq
#print axioms RicciFlow.HarmonicMaps.SourcePlot.symbol_eq
#check @RicciFlow.HarmonicMaps.SourcePlot.force_estimate
#print axioms RicciFlow.HarmonicMaps.SourcePlot.force_estimate
#check @RicciFlow.HarmonicMaps.ScaledJets.differential
#print axioms RicciFlow.HarmonicMaps.ScaledJets.differential
#check @RicciFlow.HarmonicMaps.SpatialJet.time_slice
#print axioms RicciFlow.HarmonicMaps.SpatialJet.time_slice
#check @RicciFlow.HarmonicMaps.integral_jet_derivative
#print axioms RicciFlow.HarmonicMaps.integral_jet_derivative
#check @RicciFlow.HarmonicMaps.integral_scaled_jets
#print axioms RicciFlow.HarmonicMaps.integral_scaled_jets
#check @RicciFlow.HarmonicMaps.SourcePlot.HigherHeatGain
#print axioms RicciFlow.HarmonicMaps.SourcePlot.HigherHeatGain
#check @RicciFlow.HarmonicMaps.SourcePlot.lower_order
#print axioms RicciFlow.HarmonicMaps.SourcePlot.lower_order
#check @RicciFlow.HarmonicMaps.SourcePlot.value_norm
#print axioms RicciFlow.HarmonicMaps.SourcePlot.value_norm
#check @RicciFlow.HarmonicMaps.SourcePlot.heat_one
#print axioms RicciFlow.HarmonicMaps.SourcePlot.heat_one
#check @RicciFlow.HarmonicMaps.SourcePlot.heat_gain
#print axioms RicciFlow.HarmonicMaps.SourcePlot.heat_gain
#check @RicciFlow.HarmonicMaps.SourcePlot.heat_after
#print axioms RicciFlow.HarmonicMaps.SourcePlot.heat_after
#check @RicciFlow.HarmonicMaps.SourcePlot.heated_jets
#print axioms RicciFlow.HarmonicMaps.SourcePlot.heated_jets
#check @RicciFlow.HarmonicMaps.SourcePlot.response_gain
#print axioms RicciFlow.HarmonicMaps.SourcePlot.response_gain
#check @RicciFlow.HarmonicMaps.SourcePlot.sum_control
#print axioms RicciFlow.HarmonicMaps.SourcePlot.sum_control
#check @RicciFlow.HarmonicMaps.SourcePlot.component_control
#print axioms RicciFlow.HarmonicMaps.SourcePlot.component_control
#check @RicciFlow.HarmonicMaps.SourcePlot.vector_control
#print axioms RicciFlow.HarmonicMaps.SourcePlot.vector_control
#check @RicciFlow.HarmonicMaps.SourcePlot.driven_gain
#print axioms RicciFlow.HarmonicMaps.SourcePlot.driven_gain
#check @RicciFlow.HarmonicMaps.half_step_time
#print axioms RicciFlow.HarmonicMaps.half_step_time
#check @RicciFlow.HarmonicMaps.SourcePlot.driven_one
#print axioms RicciFlow.HarmonicMaps.SourcePlot.driven_one
#check @RicciFlow.HarmonicMaps.SourcePlot.picard_gain
#print axioms RicciFlow.HarmonicMaps.SourcePlot.picard_gain
#check @RicciFlow.HarmonicMaps.SourcePlot.picard_estimates
#print axioms RicciFlow.HarmonicMaps.SourcePlot.picard_estimates
#check @RicciFlow.HarmonicMaps.SourcePlot.smooth_limit
#print axioms RicciFlow.HarmonicMaps.SourcePlot.smooth_limit
#check @RicciFlow.HarmonicMaps.SourcePlot.strip_control
#print axioms RicciFlow.HarmonicMaps.SourcePlot.strip_control
#check @RicciFlow.HarmonicMaps.ScalarHeatGain
#print axioms RicciFlow.HarmonicMaps.ScalarHeatGain
#check @RicciFlow.HarmonicMaps.snapshot_of_scalar
#print axioms RicciFlow.HarmonicMaps.snapshot_of_scalar
#check @RicciFlow.HarmonicMaps.finite_order_extension
#print axioms RicciFlow.HarmonicMaps.finite_order_extension
#check @RicciFlow.HarmonicMaps.average_norm_limit
#print axioms RicciFlow.HarmonicMaps.average_norm_limit
#check @RicciFlow.HarmonicMaps.SourcePlot.approximate
#print axioms RicciFlow.HarmonicMaps.SourcePlot.approximate
#check @RicciFlow.HarmonicMaps.SourcePlot.SmoothHeatGain
#print axioms RicciFlow.HarmonicMaps.SourcePlot.SmoothHeatGain
#check @RicciFlow.HarmonicMaps.SourcePlot.smooth_after
#print axioms RicciFlow.HarmonicMaps.SourcePlot.smooth_after
#check @RicciFlow.HarmonicMaps.SourcePlot.higher_of_smooth
#print axioms RicciFlow.HarmonicMaps.SourcePlot.higher_of_smooth
#check @RicciFlow.HarmonicMaps.SmoothScalarGain
#print axioms RicciFlow.HarmonicMaps.SmoothScalarGain
#check @RicciFlow.HarmonicMaps.snapshot_of_smooth_gain
#print axioms RicciFlow.HarmonicMaps.snapshot_of_smooth_gain
#check @RicciFlow.HarmonicMaps.exists_minimizer_of_smooth_gain
#print axioms RicciFlow.HarmonicMaps.exists_minimizer_of_smooth_gain
#check @RicciFlow.HarmonicMaps.SourcePlot.direction
#print axioms RicciFlow.HarmonicMaps.SourcePlot.direction
#check @RicciFlow.HarmonicMaps.SourcePlot.read_smooth
#print axioms RicciFlow.HarmonicMaps.SourcePlot.read_smooth
#check @RicciFlow.HarmonicMaps.SourcePlot.direction_smooth
#print axioms RicciFlow.HarmonicMaps.SourcePlot.direction_smooth
#check @RicciFlow.HarmonicMaps.SourcePlot.direction_read
#print axioms RicciFlow.HarmonicMaps.SourcePlot.direction_read
#check @RicciFlow.HarmonicMaps.SourcePlot.direction_bracket
#print axioms RicciFlow.HarmonicMaps.SourcePlot.direction_bracket
#check @RicciFlow.HarmonicMaps.SourcePlot.component
#print axioms RicciFlow.HarmonicMaps.SourcePlot.component
#check @RicciFlow.HarmonicMaps.SourcePlot.component_smooth
#print axioms RicciFlow.HarmonicMaps.SourcePlot.component_smooth
#check @RicciFlow.HarmonicMaps.SourcePlot.differential_sum
#print axioms RicciFlow.HarmonicMaps.SourcePlot.differential_sum
#check @RicciFlow.HarmonicMaps.SourcePlot.gradient_sum
#print axioms RicciFlow.HarmonicMaps.SourcePlot.gradient_sum
#check @RicciFlow.HarmonicMaps.SourcePlot.laplacian_sum
#print axioms RicciFlow.HarmonicMaps.SourcePlot.laplacian_sum
#check @RicciFlow.HarmonicMaps.SourcePlot.word
#print axioms RicciFlow.HarmonicMaps.SourcePlot.word
#check @RicciFlow.HarmonicMaps.SourcePlot.word_smooth
#print axioms RicciFlow.HarmonicMaps.SourcePlot.word_smooth
#check @RicciFlow.HarmonicMaps.SourcePlot.word_append
#print axioms RicciFlow.HarmonicMaps.SourcePlot.word_append
#check @RicciFlow.HarmonicMaps.SourcePlot.direction_zero
#print axioms RicciFlow.HarmonicMaps.SourcePlot.direction_zero
#check @RicciFlow.HarmonicMaps.SourcePlot.direction_add
#print axioms RicciFlow.HarmonicMaps.SourcePlot.direction_add
#check @RicciFlow.HarmonicMaps.SourcePlot.direction_sub
#print axioms RicciFlow.HarmonicMaps.SourcePlot.direction_sub
#check @RicciFlow.HarmonicMaps.SourcePlot.direction_mul
#print axioms RicciFlow.HarmonicMaps.SourcePlot.direction_mul
#check @RicciFlow.HarmonicMaps.SourcePlot.Order
#print axioms RicciFlow.HarmonicMaps.SourcePlot.Order
#check @RicciFlow.HarmonicMaps.SourcePlot.Order.smooth
#print axioms RicciFlow.HarmonicMaps.SourcePlot.Order.smooth
#check @RicciFlow.HarmonicMaps.SourcePlot.Order.mono
#print axioms RicciFlow.HarmonicMaps.SourcePlot.Order.mono
#check @RicciFlow.HarmonicMaps.SourcePlot.Order.sum
#print axioms RicciFlow.HarmonicMaps.SourcePlot.Order.sum
#check @RicciFlow.HarmonicMaps.SourcePlot.Order.sub
#print axioms RicciFlow.HarmonicMaps.SourcePlot.Order.sub
#check @RicciFlow.HarmonicMaps.SourcePlot.Order.differentiate
#print axioms RicciFlow.HarmonicMaps.SourcePlot.Order.differentiate
#check @RicciFlow.HarmonicMaps.SourcePlot.Order.append
#print axioms RicciFlow.HarmonicMaps.SourcePlot.Order.append
#check @RicciFlow.HarmonicMaps.SourcePlot.Order.bound
#print axioms RicciFlow.HarmonicMaps.SourcePlot.Order.bound
#check @RicciFlow.HarmonicMaps.SourcePlot.order_bracket
#print axioms RicciFlow.HarmonicMaps.SourcePlot.order_bracket
#check @RicciFlow.HarmonicMaps.SourcePlot.order_word_bracket
#print axioms RicciFlow.HarmonicMaps.SourcePlot.order_word_bracket
#check @RicciFlow.HarmonicMaps.SourcePlot.Order.commute
#print axioms RicciFlow.HarmonicMaps.SourcePlot.Order.commute
#check @RicciFlow.HarmonicMaps.SourcePlot.Order.commute_word
#print axioms RicciFlow.HarmonicMaps.SourcePlot.Order.commute_word
#check @RicciFlow.HarmonicMaps.SourcePlot.laplacian_order
#print axioms RicciFlow.HarmonicMaps.SourcePlot.laplacian_order
#check @RicciFlow.HarmonicMaps.SourcePlot.commutator_bound
#print axioms RicciFlow.HarmonicMaps.SourcePlot.commutator_bound
#check @RicciFlow.HarmonicMaps.SourcePlot.words
#print axioms RicciFlow.HarmonicMaps.SourcePlot.words
#check @RicciFlow.HarmonicMaps.SourcePlot.mem_words
#print axioms RicciFlow.HarmonicMaps.SourcePlot.mem_words
#check @RicciFlow.HarmonicMaps.SourcePlot.squares
#print axioms RicciFlow.HarmonicMaps.SourcePlot.squares
#check @RicciFlow.HarmonicMaps.SourcePlot.squares_nonneg
#print axioms RicciFlow.HarmonicMaps.SourcePlot.squares_nonneg
#check @RicciFlow.HarmonicMaps.SourcePlot.word_le_squares
#print axioms RicciFlow.HarmonicMaps.SourcePlot.word_le_squares
#check @RicciFlow.HarmonicMaps.SourcePlot.gradients
#print axioms RicciFlow.HarmonicMaps.SourcePlot.gradients
#check @RicciFlow.HarmonicMaps.SourcePlot.gradients_nonneg
#print axioms RicciFlow.HarmonicMaps.SourcePlot.gradients_nonneg
#check @RicciFlow.HarmonicMaps.SourcePlot.gradient_le_sum
#print axioms RicciFlow.HarmonicMaps.SourcePlot.gradient_le_sum
#check @RicciFlow.HarmonicMaps.SourcePlot.direction_bound
#print axioms RicciFlow.HarmonicMaps.SourcePlot.direction_bound
#check @RicciFlow.HarmonicMaps.SourcePlot.squares_succ
#print axioms RicciFlow.HarmonicMaps.SourcePlot.squares_succ
#check @RicciFlow.HarmonicMaps.SourcePlot.squares_step
#print axioms RicciFlow.HarmonicMaps.SourcePlot.squares_step
#check @RicciFlow.HarmonicMaps.SourcePlot.commutator
#print axioms RicciFlow.HarmonicMaps.SourcePlot.commutator
#check @RicciFlow.HarmonicMaps.SourcePlot.error_squares
#print axioms RicciFlow.HarmonicMaps.SourcePlot.error_squares
#check @RicciFlow.HarmonicMaps.SourcePlot.square_reaction
#print axioms RicciFlow.HarmonicMaps.SourcePlot.square_reaction
#check @RicciFlow.HarmonicMaps.spatial_letter_smooth
#print axioms RicciFlow.HarmonicMaps.spatial_letter_smooth
#check @RicciFlow.HarmonicMaps.spatial_letter_time
#print axioms RicciFlow.HarmonicMaps.spatial_letter_time
#check @RicciFlow.HarmonicMaps.SourcePlot.slab_read
#print axioms RicciFlow.HarmonicMaps.SourcePlot.slab_read
#check @RicciFlow.HarmonicMaps.SourcePlot.word_slab
#print axioms RicciFlow.HarmonicMaps.SourcePlot.word_slab
#check @RicciFlow.HarmonicMaps.SourcePlot.word_time
#print axioms RicciFlow.HarmonicMaps.SourcePlot.word_time
#check @RicciFlow.HarmonicMaps.SourcePlot.squareRate
#print axioms RicciFlow.HarmonicMaps.SourcePlot.squareRate
#check @RicciFlow.HarmonicMaps.SourcePlot.squares_smooth
#print axioms RicciFlow.HarmonicMaps.SourcePlot.squares_smooth
#check @RicciFlow.HarmonicMaps.SourcePlot.squares_slab
#print axioms RicciFlow.HarmonicMaps.SourcePlot.squares_slab
#check @RicciFlow.HarmonicMaps.SourcePlot.squares_rate
#print axioms RicciFlow.HarmonicMaps.SourcePlot.squares_rate
#check @RicciFlow.HarmonicMaps.SourcePlot.square_inequality
#print axioms RicciFlow.HarmonicMaps.SourcePlot.square_inequality
#check @RicciFlow.HarmonicMaps.SourcePlot.weighted
#print axioms RicciFlow.HarmonicMaps.SourcePlot.weighted
#check @RicciFlow.HarmonicMaps.SourcePlot.weighted_smooth
#print axioms RicciFlow.HarmonicMaps.SourcePlot.weighted_smooth
#check @RicciFlow.HarmonicMaps.SourcePlot.weighted_laplacian
#print axioms RicciFlow.HarmonicMaps.SourcePlot.weighted_laplacian
#check @RicciFlow.HarmonicMaps.SourcePlot.weighted_slab
#print axioms RicciFlow.HarmonicMaps.SourcePlot.weighted_slab
#check @RicciFlow.HarmonicMaps.SourcePlot.weighted_rate
#print axioms RicciFlow.HarmonicMaps.SourcePlot.weighted_rate
#check @RicciFlow.HarmonicMaps.SourcePlot.weighted_subsolution
#print axioms RicciFlow.HarmonicMaps.SourcePlot.weighted_subsolution
#check @RicciFlow.HarmonicMaps.SourcePlot.heat_squares
#print axioms RicciFlow.HarmonicMaps.SourcePlot.heat_squares
#check @RicciFlow.HarmonicMaps.SourcePlot.control_direction
#print axioms RicciFlow.HarmonicMaps.SourcePlot.control_direction
#check @RicciFlow.HarmonicMaps.SourcePlot.control_word
#print axioms RicciFlow.HarmonicMaps.SourcePlot.control_word
#check @RicciFlow.HarmonicMaps.SourcePlot.control_squares
#print axioms RicciFlow.HarmonicMaps.SourcePlot.control_squares
#check @RicciFlow.HarmonicMaps.ScaledJets.multiply
#print axioms RicciFlow.HarmonicMaps.ScaledJets.multiply
#check @RicciFlow.HarmonicMaps.ScaledJets.total
#print axioms RicciFlow.HarmonicMaps.ScaledJets.total
#check @RicciFlow.HarmonicMaps.SourcePlot.projectionRow
#print axioms RicciFlow.HarmonicMaps.SourcePlot.projectionRow
#check @RicciFlow.HarmonicMaps.SourcePlot.row_smooth
#print axioms RicciFlow.HarmonicMaps.SourcePlot.row_smooth
#check @RicciFlow.HarmonicMaps.SourcePlot.read_expansion
#print axioms RicciFlow.HarmonicMaps.SourcePlot.read_expansion
#check @RicciFlow.HarmonicMaps.SourcePlot.recover_differential
#print axioms RicciFlow.HarmonicMaps.SourcePlot.recover_differential
#check @RicciFlow.HarmonicMaps.SourcePlot.recover_jets
#print axioms RicciFlow.HarmonicMaps.SourcePlot.recover_jets
#check @RicciFlow.HarmonicMaps.SourcePlot.heat_derivative
#print axioms RicciFlow.HarmonicMaps.SourcePlot.heat_derivative
#check @RicciFlow.HarmonicMaps.SourcePlot.smooth_heat_gain
#print axioms RicciFlow.HarmonicMaps.SourcePlot.smooth_heat_gain
#check @RicciFlow.HarmonicMaps.smooth_scalar_gain
#print axioms RicciFlow.HarmonicMaps.smooth_scalar_gain
#check @RicciFlow.HarmonicMaps.eells_sampson
#print axioms RicciFlow.HarmonicMaps.eells_sampson
#check @RicciFlow.HarmonicMaps.pairForce
#print axioms RicciFlow.HarmonicMaps.pairForce
#check @RicciFlow.HarmonicMaps.diagonalCopy
#print axioms RicciFlow.HarmonicMaps.diagonalCopy
#check @RicciFlow.HarmonicMaps.defect_diagonal
#print axioms RicciFlow.HarmonicMaps.defect_diagonal
#check @RicciFlow.HarmonicMaps.pair_force_smooth
#print axioms RicciFlow.HarmonicMaps.pair_force_smooth
#check @RicciFlow.HarmonicMaps.observe_vector
#print axioms RicciFlow.HarmonicMaps.observe_vector
#check @RicciFlow.HarmonicMaps.observe_curve
#print axioms RicciFlow.HarmonicMaps.observe_curve
#check @RicciFlow.HarmonicMaps.AmbientArc.test_equation
#print axioms RicciFlow.HarmonicMaps.AmbientArc.test_equation
#check @RicciFlow.HarmonicMaps.AmbientArc.pair
#print axioms RicciFlow.HarmonicMaps.AmbientArc.pair
#check @RicciFlow.HarmonicMaps.HeatArc.embedded_equation
#print axioms RicciFlow.HarmonicMaps.HeatArc.embedded_equation
#check @RicciFlow.HarmonicMaps.HeatArc.embedded
#print axioms RicciFlow.HarmonicMaps.HeatArc.embedded
#check @RicciFlow.HarmonicMaps.AmbientArc.unique
#print axioms RicciFlow.HarmonicMaps.AmbientArc.unique
#check @RicciFlow.HarmonicMaps.HeatArc.unique
#print axioms RicciFlow.HarmonicMaps.HeatArc.unique
#check @RicciFlow.HarmonicMaps.window_continuous
#print axioms RicciFlow.HarmonicMaps.window_continuous
#check @RicciFlow.HarmonicMaps.heat_windows
#print axioms RicciFlow.HarmonicMaps.heat_windows
#check @RicciFlow.HarmonicMaps.HeatArc.window
#print axioms RicciFlow.HarmonicMaps.HeatArc.window
#check @RicciFlow.HarmonicMaps.HeatArc.extend
#print axioms RicciFlow.HarmonicMaps.HeatArc.extend
#check @RicciFlow.HarmonicMaps.heat_past_horizon
#print axioms RicciFlow.HarmonicMaps.heat_past_horizon
#check @RicciFlow.HarmonicMaps.GlobalHeat
#print axioms RicciFlow.HarmonicMaps.GlobalHeat
#check @RicciFlow.HarmonicMaps.global_of_horizons
#print axioms RicciFlow.HarmonicMaps.global_of_horizons
#check @RicciFlow.HarmonicMaps.GlobalHeat.arc
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.arc
#check @RicciFlow.HarmonicMaps.GlobalHeat.smooth
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.smooth
#check @RicciFlow.HarmonicMaps.GlobalHeat.equation
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.equation
#check @RicciFlow.HarmonicMaps.GlobalHeat.slice
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.slice
#check @RicciFlow.HarmonicMaps.GlobalHeat.homotopic
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.homotopic
#check @RicciFlow.HarmonicMaps.GlobalHeat.energy
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.energy
#check @RicciFlow.HarmonicMaps.GlobalHeat.density_bound
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.density_bound
#check @RicciFlow.HarmonicMaps.GlobalHeat.spatial_bounds
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.spatial_bounds
#check @RicciFlow.HarmonicMaps.stationary_arc
#print axioms RicciFlow.HarmonicMaps.stationary_arc
#check @RicciFlow.HarmonicMaps.HeatArc.minimum_initial
#print axioms RicciFlow.HarmonicMaps.HeatArc.minimum_initial
#check @RicciFlow.HarmonicMaps.continue_log
#print axioms RicciFlow.HarmonicMaps.continue_log
#check @RicciFlow.HarmonicMaps.moving_log
#print axioms RicciFlow.HarmonicMaps.moving_log
#check @RicciFlow.HarmonicMaps.reverse_log
#print axioms RicciFlow.HarmonicMaps.reverse_log
#check @RicciFlow.HarmonicMaps.log_rate
#print axioms RicciFlow.HarmonicMaps.log_rate
#check @RicciFlow.HarmonicMaps.integrated_support
#print axioms RicciFlow.HarmonicMaps.integrated_support
#check @RicciFlow.HarmonicMaps.GlobalHeat.exp_path
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.exp_path
#check @RicciFlow.HarmonicMaps.GlobalHeat.exp_velocity
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.exp_velocity
#check @RicciFlow.HarmonicMaps.GlobalHeat.pair_rate
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.pair_rate
#check @RicciFlow.HarmonicMaps.liftCost
#print axioms RicciFlow.HarmonicMaps.liftCost
#check @RicciFlow.HarmonicMaps.cost_derivative
#print axioms RicciFlow.HarmonicMaps.cost_derivative
#check @RicciFlow.HarmonicMaps.GlobalHeat.lift_variation
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.lift_variation
#check @RicciFlow.HarmonicMaps.cost_clock
#print axioms RicciFlow.HarmonicMaps.cost_clock
#check @RicciFlow.HarmonicMaps.GlobalHeat.lift_estimate
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.lift_estimate
#check @RicciFlow.HarmonicMaps.GlobalHeat.energy_tail
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.energy_tail
#check @RicciFlow.HarmonicMaps.GlobalHeat.energy_limit
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.energy_limit
#check @RicciFlow.HarmonicMaps.chord_bound
#print axioms RicciFlow.HarmonicMaps.chord_bound
#check @RicciFlow.HarmonicMaps.separating_cost
#print axioms RicciFlow.HarmonicMaps.separating_cost
#check @RicciFlow.HarmonicMaps.local_lifts
#print axioms RicciFlow.HarmonicMaps.local_lifts
#check @RicciFlow.HarmonicMaps.small_lift
#print axioms RicciFlow.HarmonicMaps.small_lift
#check @RicciFlow.HarmonicMaps.uniform_slices
#print axioms RicciFlow.HarmonicMaps.uniform_slices
#check @RicciFlow.HarmonicMaps.GlobalHeat.clusters
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.clusters
#check @RicciFlow.HarmonicMaps.GlobalHeat.trap
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.trap
#check @RicciFlow.HarmonicMaps.convergence_by_test
#print axioms RicciFlow.HarmonicMaps.convergence_by_test
#check @RicciFlow.HarmonicMaps.GlobalHeat.uniform_limit
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.uniform_limit
#check @RicciFlow.HarmonicMaps.SmoothLimit
#print axioms RicciFlow.HarmonicMaps.SmoothLimit
#check @RicciFlow.HarmonicMaps.GlobalHeat.smooth_limit
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.smooth_limit
#check @RicciFlow.HarmonicMaps.hartman_convergence
#print axioms RicciFlow.HarmonicMaps.hartman_convergence
#check @RicciFlow.HarmonicMaps.cost_secant
#print axioms RicciFlow.HarmonicMaps.cost_secant
#check @RicciFlow.HarmonicMaps.terminal_secant
#print axioms RicciFlow.HarmonicMaps.terminal_secant
#check @RicciFlow.HarmonicMaps.primitive_bound
#print axioms RicciFlow.HarmonicMaps.primitive_bound
#check @RicciFlow.HarmonicMaps.finite_primitive
#print axioms RicciFlow.HarmonicMaps.finite_primitive
#check @RicciFlow.HarmonicMaps.gap_little
#print axioms RicciFlow.HarmonicMaps.gap_little
#check @RicciFlow.HarmonicMaps.speed_little
#print axioms RicciFlow.HarmonicMaps.speed_little
#check @RicciFlow.HarmonicMaps.cost_pair
#print axioms RicciFlow.HarmonicMaps.cost_pair
#check @RicciFlow.HarmonicMaps.mapDissipation
#print axioms RicciFlow.HarmonicMaps.mapDissipation
#check @RicciFlow.HarmonicMaps.GlobalHeat.energy_continuous
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.energy_continuous
#check @RicciFlow.HarmonicMaps.GlobalHeat.loss_rate
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.loss_rate
#check @RicciFlow.HarmonicMaps.forward_log
#print axioms RicciFlow.HarmonicMaps.forward_log
#check @RicciFlow.HarmonicMaps.drop_along_log
#print axioms RicciFlow.HarmonicMaps.drop_along_log
#check @RicciFlow.HarmonicMaps.GlobalHeat.cost_curve
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.cost_curve
#check @RicciFlow.HarmonicMaps.GlobalHeat.initial_loss
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.initial_loss
#check @RicciFlow.HarmonicMaps.GlobalHeat.loss_decreases
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.loss_decreases
#check @RicciFlow.HarmonicMaps.GlobalHeat.finite_gap
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.finite_gap
#check @RicciFlow.HarmonicMaps.GlobalHeat.late_loss
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.late_loss
#check @RicciFlow.HarmonicMaps.GlobalHeat.energy_asymptotics
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.energy_asymptotics
#check @RicciFlow.HarmonicMaps.perspective_support
#print axioms RicciFlow.HarmonicMaps.perspective_support
#check @RicciFlow.HarmonicMaps.weighted_geodesic_support
#print axioms RicciFlow.HarmonicMaps.weighted_geodesic_support
#check @RicciFlow.HarmonicMaps.weighted_density_support
#print axioms RicciFlow.HarmonicMaps.weighted_density_support
#check @RicciFlow.HarmonicMaps.scaled_support
#print axioms RicciFlow.HarmonicMaps.scaled_support
#check @RicciFlow.HarmonicMaps.scaled_drop
#print axioms RicciFlow.HarmonicMaps.scaled_drop
#check @RicciFlow.HarmonicMaps.GlobalHeat.weighted_variation
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.weighted_variation
#check @RicciFlow.HarmonicMaps.GlobalHeat.weighted_cost
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.weighted_cost
#check @RicciFlow.HarmonicMaps.weighted_secant
#print axioms RicciFlow.HarmonicMaps.weighted_secant
#check @RicciFlow.HarmonicMaps.clock_loss
#print axioms RicciFlow.HarmonicMaps.clock_loss
#check @RicciFlow.HarmonicMaps.choose_weight
#print axioms RicciFlow.HarmonicMaps.choose_weight
#check @RicciFlow.HarmonicMaps.divide_cost
#print axioms RicciFlow.HarmonicMaps.divide_cost
#check @RicciFlow.HarmonicMaps.relative_loss
#print axioms RicciFlow.HarmonicMaps.relative_loss
#check @RicciFlow.HarmonicMaps.GlobalHeat.loss_relative
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.loss_relative
#check @RicciFlow.HarmonicMaps.GlobalHeat.energy_cross
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.energy_cross
#check @RicciFlow.HarmonicMaps.GlobalHeat.energy_lower
#print axioms RicciFlow.HarmonicMaps.GlobalHeat.energy_lower
