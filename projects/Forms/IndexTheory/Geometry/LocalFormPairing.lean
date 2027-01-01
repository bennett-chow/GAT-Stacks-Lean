import IndexTheory.Geometry.MetricFormPairing

/-! # Local smoothness of the canonical exterior metric pairing -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The canonical exterior inner product of smooth forms is smooth in every degree. -/
theorem contMDiffOn_metricExteriorInnerAt {k : ℕ} {U : Set M} (g : SmoothRiemannianMetric I M)
    (α β : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) x (α x)) U)
    (hβ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) x (β x)) U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => metricExteriorInnerAt g x (α x) (β x)) U := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toNormedAddCommGroupOfTopology
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toInnerProductSpaceOfTopology
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hi : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x => (⟨x, (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) k).inner
        x (α x) (β x)⟩ : TotalSpace ℝ (Bundle.Trivial M ℝ))) U := by
    apply ContMDiffOn.clm_bundle_apply₂ (F₁ := E [⋀^Fin k]→L[ℝ] ℝ)
      (F₂ := E [⋀^Fin k]→L[ℝ] ℝ) (F₃ := ℝ) (b := id)
    · exact (Bundle.contMDiff_alternatingRiemannianMetric_inner
        (IB := I) (n := ∞) (F := E) (TangentSpace I) k).contMDiffOn
    · exact hα
    · exact hβ
  have hs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x =>
      (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) k).inner x (α x) (β x)) U := by
    intro x hxU
    have hx := hi x hxU
    simp only [Bundle.contMDiffWithinAt_totalSpace] at hx
    exact hx.2
  convert (contMDiffOn_const.mul hs) using 1
  funext x
  exact metricExteriorInnerAt_eq_inv_factorial_alternatingInner g x (α x) (β x)

end IndexTheory
