/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeFrame

/-! # A smooth metric connection with a global parallel orthonormal frame

This bundles actual geometric data, including the full-frame property and
parallelness for the stated connection. It is used to construct geometric
gauge sequences. It is not an assumption of the almost-flat headline.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (ι : Type*) [DecidableEq ι]

/-- An actual smooth metric and connection with a specified full global
parallel orthonormal frame. No small-torsion or analytic bound is stored. -/
structure SmoothOrthonormalParallelism where
  metric : SmoothRiemannianMetric I M
  connection : CovariantDerivative I E (TangentSpace I : M → Type _)
  frame : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
  isFrame : IsLocalFrameOn I E ∞ (fun i x => frame i x) univ
  orthonormal : ∀ x i j, metric.inner x (frame i x) (frame j x) = if i = j then 1 else 0
  parallel : ∀ i x, connection (frame i) x = 0

variable {I M ι} [FiniteDimensional ℝ E] [T2Space M]
namespace SmoothOrthonormalParallelism
variable (P : SmoothOrthonormalParallelism I M ι)
  (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
  (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))

private theorem gaugeFrame_exists :
    ∃ Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      (∀ i x, Y i x = (φ x).symm (P.frame i x)) ∧
      IsLocalFrameOn I E ∞ (fun i x => Y i x) univ ∧
      (∀ x i j, (P.metric.gaugeMetric φ hφ).inner x (Y i x) (Y j x) =
        if i = j then 1 else 0) ∧
      ∀ i x, (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun x => (φ x).toLinearEquiv)
        (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map P.connection)
          (Y i) x = 0 :=
  exists_parallel_orthonormalFrame_gaugeMetric P.metric P.connection P.frame
    P.isFrame P.orthonormal P.parallel φ hφ

/-- The actual simultaneous gauge change of metric, connection, and frame. -/
def gauge : SmoothOrthonormalParallelism I M ι where
  metric := P.metric.gaugeMetric φ hφ
  connection := CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun x => (φ x).toLinearEquiv)
    (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map P.connection
  frame := (gaugeFrame_exists P φ hφ).choose
  isFrame := (gaugeFrame_exists P φ hφ).choose_spec.2.1
  orthonormal := (gaugeFrame_exists P φ hφ).choose_spec.2.2.1
  parallel := (gaugeFrame_exists P φ hφ).choose_spec.2.2.2

@[simp]
theorem gauge_metric : (P.gauge φ hφ).metric = P.metric.gaugeMetric φ hφ := rfl

@[simp]
theorem gauge_connection : (P.gauge φ hφ).connection =
    CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun x => (φ x).toLinearEquiv)
      (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map P.connection := rfl

@[simp]
theorem gauge_frame (i : ι) (x : M) :
    (P.gauge φ hφ).frame i x = (φ x).symm (P.frame i x) :=
  (gaugeFrame_exists P φ hφ).choose_spec.1 i x

end SmoothOrthonormalParallelism
end DifferentialGeometry
