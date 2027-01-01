/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNativeHeatTermsInFixedMetricCoordinates
import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! # Physical spatial heat terms on an open subset of the prescribed metric chart -/
noncomputable section
open Set TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Compare the native spatial heat operators to the operators on the entire fixed
metric chart at a regular point. The coordinate identification and the smoothness
of the solution are only needed on an open overlap containing this point. -/
theorem native_heat_terms_at_metric_model_point
    {n : ℕ} (hn : n = 4) {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
    [SigmaCompactSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 4) M) (h : SmoothRiemannianMetric (𝓡 n) N)
    (U : Opens M) (k : U → N) (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 n) ∞ k)
    (a : ℝ) (ha : 0 < a) (pull : localPullMetric h k hk = scaleMetric a ha (g.restrictOpen U))
    (u f : M → ℝ) (v d : N → ℝ) (W : ℝ)
    (values : v ∘ k = fun y : U => u y.val) (potential : d ∘ k = fun y : U => f y.val - W)
    (x : U) {V : Set N} (op : IsOpen V) (near : k x ∈ V)
    (native : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ v V) (dd : MDifferentiableAt (𝓡 n) 𝓘(ℝ) d (k x))
    (smooth : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ u U) (df : MDifferentiableAt (𝓡 4) 𝓘(ℝ) f x.val) :
    laplacian (LeviCivita h) h v (k x) = a⁻¹ * laplacian (LeviCivita g) g u x.val ∧
      h.inner (k x) (gradientFun h v (k x)) (gradientFun h d (k x)) =
        a⁻¹ * g.inner x.val (gradientFun g u x.val) (gradientFun g f x.val) ∧
      metricScalarAt h (k x) = a⁻¹ * metricScalarAt g x.val := by
  subst n
  let : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)
  obtain ⟨lap,grad,scalar⟩ := native_heat_terms_on_scaled_model_overlap (g.restrictOpen U) h
    k hk a ha pull v d x op near native dd
  have inc := isLocalDiffeomorph_subtype_val (I := 𝓡 4) U
  have unit : localPullMetric g (Subtype.val : U → M) inc =
      scaleMetric 1 zero_lt_one (g.restrictOpen U) := by
    rw [localPullMetric_subtype_val]
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [scaleMetric_inner,one_mul]
  have shift : gradientFun g (fun y => f y - W) x.val = gradientFun g f x.val := by
    have diff := DifferentialGeometry.Geometry.Connection.gradFun_sub g df
      (h := fun _ : M => W) mdifferentiableAt_const
    change gradientFun g (fun y => f y - W) x.val =
      gradientFun g f x.val - gradientFun g (fun _ : M => W) x.val at diff
    simpa only [gradientFun_const,sub_zero] using diff
  obtain ⟨l,gp,sc⟩ := native_heat_terms_on_scaled_model_overlap (g.restrictOpen U) g
    (Subtype.val : U → M) inc 1 zero_lt_one unit
    u (fun y => f y - W) x U.isOpen x.property smooth (df.sub mdifferentiableAt_const)
  simp only [inv_one,one_mul,Function.comp_def] at l gp sc
  rw [shift] at gp
  rw [values] at lap
  rw [values,potential] at grad
  exact ⟨lap.trans (congrArg (a⁻¹ * ·) l.symm),grad.trans (congrArg (a⁻¹ * ·) gp.symm),
    scalar.trans (congrArg (a⁻¹ * ·) sc.symm)⟩

end RicciFlow.VolumeDichotomy
