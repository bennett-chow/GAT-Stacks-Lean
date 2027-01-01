import Continuation.SignatureMetricHodge.All

/-! Consumers of original tangent metrics, Hodge operators and both orientation directions. -/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle IndexTheory
open scoped Manifold ContDiff RealInnerProductSpace

section GeneralVolume
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)

example :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology =
      instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        x := tangentMetricData_normedAddCommGroup_eq g x

example (r : ℝ) : metricExteriorVolume g o x ((metricExteriorVolume g o x).symm r) = r :=
  (metricExteriorVolume g o x).apply_symm_apply r

example (u : ⋀[ℝ]^(Module.finrank ℝ (TangentSpace I x)) (TangentSpace I x)) :
    (metricExteriorVolume g o x).symm (metricExteriorVolume g o x u) = u :=
  (metricExteriorVolume g o x).symm_apply_apply u

example (u : ⋀[ℝ]^(Module.finrank ℝ (TangentSpace I x)) (TangentSpace I x)) :
    metricExteriorVolume g o.opposite x u = -metricExteriorVolume g o x u :=
  LinearMap.congr_fun (metricExteriorVolume_opposite g o x) u

example (r : ℝ) :
    (metricExteriorVolume g o.opposite x).symm r = (metricExteriorVolume g o x).symm (-r) :=
  metricExteriorVolume_opposite_symm g o x r
end GeneralVolume

section Four
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)

private def star : (⋀[ℝ]^2 (TangentSpace I x)) ≃ₗ[ℝ] (⋀[ℝ]^2 (TangentSpace I x)) :=
  exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
    (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x) o.dimension_eq.symm

example (u : ⋀[ℝ]^2 (TangentSpace I x)) : star g o x (star g o x u) = u :=
  metric_hodgeStar_apply_twice g o x u

example : LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace I x)) (star g o x).toLinearMap = 0 :=
  metric_hodgeStar_trace_eq_zero g o x

example :
    letI := (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI := (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    Isometry (star g o x) := metric_hodgeStar_isometry g o x

example (u : ⋀[ℝ]^2 (TangentSpace I x)) : star g o.opposite x u = -star g o x u :=
  LinearMap.congr_fun (metric_hodgeStar_opposite g o x) u

example (u v : ⋀[ℝ]^2 (TangentSpace I x)) :
    letI := (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    letI := (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    ContinuousAlternatingMap.wedgeProduct (exteriorPower.musicalEquiv 2 u)
      (exteriorPower.musicalEquiv 2 (star g o x v)) (ContinuousLinearMap.mul ℝ ℝ) =
      ⟪u, v⟫ • metricVolumeFormAt g o x :=
  metric_wedge_musical_hodgeStar_eq_inner_smul_volume g o x u v
end Four

section Zero
local notation "E₀" => EuclideanSpace ℝ (Fin 0)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₀ M]
  [IsManifold 𝓘(ℝ, E₀) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, E₀) M)
  (o : ManifoldOrientation 𝓘(ℝ, E₀) M 0) (x : M)

example : metricExteriorVolume g o.opposite x ((metricExteriorVolume g o x).symm 1) = -1 := by
  have h := LinearMap.congr_fun (metricExteriorVolume_opposite g o x)
    ((metricExteriorVolume g o x).symm 1)
  simpa only [LinearMap.neg_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using h
end Zero
