/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SurfaceDiskCurvature
import RicciFlow.VolumeDichotomy.ScalarCurvatureMeasure
import DifferentialGeometry.Geometry.Curvature.Closure
import DifferentialGeometry.Geometry.Metric.Evaluation
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison

/-! # Locality of scalar curvature mass and the conformal disk estimate

Metric agreement is required only on an open neighborhood of the set whose
curvature mass is measured. In particular, a local conformal parameterization
does not require a globally conformal metric outside its disk.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Positive scalar-curvature mass is local in the metric: equality of metrics
on an open set gives equal masses of measurable subsets of its closure. -/
theorem positiveScalarCurvatureMeasure_eq_of_metric_eqOn
    (g h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (U : TopologicalSpace.Opens ℂ)
    (heq : ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
      g.inner x v w = h.inner x v w)
    {s : Set ℂ} (hs : MeasurableSet s) (hsU : s ⊆ closure (U : Set ℂ)) :
    positiveScalarCurvatureMeasure g s = positiveScalarCurvatureMeasure h s := by
  classical
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have heqclosure : ∀ x ∈ closure (U : Set ℂ),
      ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x, g.inner x v w = h.inner x v w := by
    intro x hx v w
    obtain ⟨V, hV⟩ := ContMDiffSection.exists_eq_at
      (I := 𝓘(ℝ, ℂ)) (F := ℂ) (V := TangentSpace 𝓘(ℝ, ℂ))
      (n := (⊤ : ℕ∞)) x v
    obtain ⟨W, hW⟩ := ContMDiffSection.exists_eq_at
      (I := 𝓘(ℝ, ℂ)) (F := ℂ) (V := TangentSpace 𝓘(ℝ, ℂ))
      (n := (⊤ : ℕ∞)) x w
    have hvalues : EqOn (fun y => g.inner y (V y) (W y))
        (fun y => h.inner y (V y) (W y)) U := fun y hy => heq y hy (V y) (W y)
    have hc := hvalues.closure (Metric.contMDiff_metric_inner g V W).continuous
      (Metric.contMDiff_metric_inner h V W).continuous hx
    simpa only [hV, hW] using hc
  have hvolume : (riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ g).restrict s =
      (riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ h).restrict s := by
    apply le_antisymm
    · have hle := volumeMeasure_restrict_le h g (Q := 1) (by norm_num) hs
        (fun x hx v => by rw [one_mul, heqclosure x (hsU hx) v v])
      simpa only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_smul] using hle
    · have hle := volumeMeasure_restrict_le g h (Q := 1) (by norm_num) hs
        (fun x hx v => by rw [one_mul, heqclosure x (hsU hx) v v])
      simpa only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_smul] using hle
  unfold positiveScalarCurvatureMeasure
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  change (∫⁻ x, ENNReal.ofReal (metricScalarAt g x)
      ∂(riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ g).restrict s) = _
  rw [hvolume]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [metricScalarAt_eq_of_eqOn_closure g h U heq x
    (hsU hx)]

/-- The disk Gauss–Bonnet scalar-mass estimate remains valid when the actual
metric agrees with a conformal metric on an open set whose closure contains the disk. -/
theorem localConformalDisk_scalar_mass_le_four_pi
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (U : TopologicalSpace.Opens ℂ)
    (hU : Metric.closedBall (0 : ℂ) 1 ⊆ closure (U : Set ℂ))
    (heq : ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
      g.inner x v w = (conformalEuclideanMetric f hf).inner x v w)
    (hscalar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ metricScalarAt g z)
    (hboundary : 0 ≤ ∫ θ in -Real.pi..Real.pi,
      let z := Complex.polarCoord.symm (1, θ)
      conformalCircleGeodesicCurvature f hf z *
        Real.sqrt ((conformalEuclideanMetric f hf).inner z
          (Complex.I * z) (Complex.I * z))) :
    positiveScalarCurvatureMeasure g (Metric.closedBall (0 : ℂ) 1) ≤
      ENNReal.ofReal (4 * Real.pi) := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  rw [positiveScalarCurvatureMeasure_eq_of_metric_eqOn g
    (conformalEuclideanMetric f hf) U heq measurableSet_closedBall hU]
  apply conformalDisk_scalar_mass_le_four_pi hf _ hboundary
  intro z hz
  rw [← metricScalarAt_eq_of_eqOn_closure g (conformalEuclideanMetric f hf) U heq z
    (hU hz)]
  exact hscalar z hz


/-- Hessians of a fixed smooth scalar function agree on the closure of an open
set where their metrics agree. This includes tangent vectors at boundary points. -/
theorem abstractHessian_eq_of_metric_eqOn_closure
    (g h : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (U : TopologicalSpace.Opens ℂ)
    (heq : ∀ x ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, ℂ) x,
      g.inner x v w = h.inner x v w)
    {ρ : ℂ → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    (x : ℂ) (hx : x ∈ closure (U : Set ℂ))
    (v w : TangentSpace 𝓘(ℝ, ℂ) x) :
    Connection.abstractHessian g ρ x v w = Connection.abstractHessian h ρ x v w := by
  classical
  obtain ⟨V, hV⟩ := ContMDiffSection.exists_eq_at
    (I := 𝓘(ℝ, ℂ)) (F := ℂ) (V := TangentSpace 𝓘(ℝ, ℂ))
    (n := (⊤ : ℕ∞)) x v
  obtain ⟨W, hW⟩ := ContMDiffSection.exists_eq_at
    (I := 𝓘(ℝ, ℂ)) (F := ℂ) (V := TangentSpace 𝓘(ℝ, ℂ))
    (n := (⊤ : ℕ∞)) x w
  have hsec (k : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (y : ℂ)
      (a b : TangentSpace 𝓘(ℝ, ℂ) y) :
      Connection.leviHessSec k ρ hρ y (vec2 a b) =
        Connection.abstractHessian k ρ y a b := by
    rw [← Connection.hessFun_eq_abstract k hρ y a b,
      Connection.hessFun_eq_cov_grad k hρ y a b]
    exact Operator.hessSec_inner_cov (Connection.leviCivitaConnectionOfMetric k)
      (Connection.leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally k)
      k (Connection.leviCivitaConnectionOfMetric_isMetricCompatible k) ρ hρ y a b
  have hcont (k : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) :
      Continuous (fun y => Connection.abstractHessian k ρ y (V y) (W y)) := by
    have hfun : (fun y => Connection.leviHessSec k ρ hρ y
        (fun i : Fin 2 => (![V, W] i) y)) =
        (fun y => Connection.abstractHessian k ρ y (V y) (W y)) := by
      funext y
      have hslots : (fun i : Fin 2 => (![V, W] i) y) = vec2 (V y) (W y) := by
        funext i
        fin_cases i <;> rfl
      rw [hslots, hsec]
    rw [← hfun]
    exact continuous_iff_continuousAt.mpr fun y =>
      (Tensor0SBundle.tensor0SField_eval_smooth_slots_contMDiffAt
        (Connection.leviHessSec k ρ hρ) ![V, W] y).continuousAt
  have hvalues : EqOn
      (fun y => Connection.abstractHessian g ρ y (V y) (W y))
      (fun y => Connection.abstractHessian h ρ y (V y) (W y)) U := by
    intro y hy
    change Connection.abstractHessian g ρ y (V y) (W y) =
      Connection.abstractHessian h ρ y (V y) (W y)
    rw [← Connection.hessFun_eq_abstract g hρ y (V y) (W y),
      ← Connection.hessFun_eq_abstract h hρ y (V y) (W y)]
    apply hessFun_apply_congr_metric h g U.isOpen _ ρ hy
    intro z hz
    ext a b
    exact heq z hz a b
  have hc := hvalues.closure (hcont g) (hcont h) hx
  simpa only [hV, hW] using hc

end RicciFlow.VolumeDichotomy
