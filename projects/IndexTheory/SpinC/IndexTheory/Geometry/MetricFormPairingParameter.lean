import IndexTheory.Geometry.MetricFormPairing

/-! # Exterior metric pairings of parameter-dependent forms -/
noncomputable section
open Bundle Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

set_option maxSynthPendingDepth 3 in
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The exterior pairing of two jointly smooth families of forms is jointly
smooth, on the same parameter-and-point domain. -/
theorem contMDiffOn_metricExteriorInnerAt_partial {k : ℕ}
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    {α β : P → ∀ x, TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, α z.1 z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) U)
    (hβ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, β z.1 z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) U) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z => metricExteriorInnerAt g z.2 (α z.1 z.2) (β z.1 z.2)) U := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toNormedAddCommGroupOfTopology
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toInnerProductSpaceOfTopology
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  let : TopologicalSpace (TotalSpace ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M => (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
      (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
      ℝ (Bundle.Trivial M ℝ)
  let : FiberBundle ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M => (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :=
    Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
      (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
      ℝ (Bundle.Trivial M ℝ)
  let : TopologicalSpace (TotalSpace ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M => (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
        (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
      (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
      ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M => (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
  let : ∀ x : M, TopologicalSpace ((TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) := fun x =>
    ContinuousLinearMap.topologicalSpace (σ := RingHom.id ℝ)
      (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
      (F := (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
  let : FiberBundle ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M => (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
        (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) :=
    Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
      (E [⋀^Fin k]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
      ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
      (fun x : M => (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
  have hbil := (Bundle.contMDiff_alternatingRiemannianMetric_inner
    (IB := I) (n := ∞) (F := E) (TangentSpace I) k).comp_contMDiffOn
      (show ContMDiffOn (IP.prod I) I ∞ (fun z : P × M => z.2) U from contMDiffOn_snd)
  have hi := hbil.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hα hβ
  have hs : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z =>
      (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) k).inner
        z.2 (α z.1 z.2) (β z.1 z.2)) U := by
    intro z hz
    have hx := hi z hz
    simp only [Bundle.contMDiffWithinAt_totalSpace] at hx
    exact hx.2
  convert (contMDiffOn_const.mul hs) using 1
  funext z
  exact metricExteriorInnerAt_eq_inv_factorial_alternatingInner g z.2
    (α z.1 z.2) (β z.1 z.2)

end IndexTheory
