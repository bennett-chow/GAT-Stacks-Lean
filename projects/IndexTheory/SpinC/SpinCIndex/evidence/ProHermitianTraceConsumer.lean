import SpinCIndex.evidence.ProComplexConnectionFieldConsumer
import SpinCIndex.evidence.ProChiralAlgebraConsumer
import IndexTheory.SpinCIndex.HermitianConnectionTrace

/-! Actual original spinor metricity supplies the REAL connection-trace field
identity. No radial gauge, curvature comparison, global square or trace-zero
hypothesis is used. The complex trace itself is not asserted to vanish. -/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProComplexConnectionFieldConsumer
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProHermitianTraceConsumer
private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
private local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
private local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
private local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
private local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
private local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)
private local instance : NormedSpace ℝ positiveSpinors :=
  InnerProductSpace.toNormedSpace
private local instance : ∀ x, NormedSpace ℝ (C.positiveCore.Fiber x) := fun _ =>
  InnerProductSpace.toNormedSpace
private local instance : NormedSpace ℝ negativeSpinors :=
  InnerProductSpace.toNormedSpace
private local instance : ∀ x, NormedSpace ℝ (C.negativeCore.Fiber x) := fun _ =>
  InnerProductSpace.toNormedSpace
private local instance : NormedAddCommGroup (positiveSpinors →L[ℂ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := positiveSpinors) (F := positiveSpinors) (σ₁₂ := RingHom.id ℂ)
private local instance : NormedSpace ℝ (positiveSpinors →L[ℂ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := positiveSpinors) (F := positiveSpinors) (σ₁₂ := RingHom.id ℂ) (𝕜' := ℝ)
private local instance : AddCommMonoid (positiveSpinors →L[ℂ] positiveSpinors) :=
  (inferInstance : NormedAddCommGroup (positiveSpinors →L[ℂ] positiveSpinors)).toAddCommGroup.toAddCommMonoid
private local instance : NormedAddCommGroup (negativeSpinors →L[ℂ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := negativeSpinors) (F := negativeSpinors) (σ₁₂ := RingHom.id ℂ)
private local instance : NormedSpace ℝ (negativeSpinors →L[ℂ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := negativeSpinors) (F := negativeSpinors) (σ₁₂ := RingHom.id ℂ) (𝕜' := ℝ)
private local instance : AddCommMonoid (negativeSpinors →L[ℂ] negativeSpinors) :=
  (inferInstance : NormedAddCommGroup (negativeSpinors →L[ℂ] negativeSpinors)).toAddCommGroup.toAddCommMonoid
private local instance : NormedAddCommGroup OriginalChiralEndPair :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalChiralEndPair
    (inferInstance : NonUnitalNormedRing OriginalChiralEndPair)
private local instance : NormedSpace ℝ OriginalChiralEndPair :=
  NormedAlgebra.toNormedSpace OriginalChiralEndPair
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℂ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℂ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℂ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℂ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

private theorem positiveMetricFormula (σ ζ : ∀ y, C.positiveCore.Fiber y) {y : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun z => (⟨z, σ z⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) y)
    (hζ : MDifferentiableAt I (I.prod 𝓘(ℝ, positiveSpinors))
      (fun z => (⟨z, ζ z⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) y)
    (X : TangentSpace I y) :
    mvfderiv I (fun z => inner ℂ (σ z) (ζ z)) y X =
      inner ℂ (A.positiveCovariantDerivative σ y X) (ζ y) +
        inner ℂ (σ y) (A.positiveCovariantDerivative ζ y X) :=
  A.positiveCovariantDerivative_metric hσ hζ X

private theorem negativeMetricFormula (σ ζ : ∀ y, C.negativeCore.Fiber y) {y : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun z => (⟨z, σ z⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) y)
    (hζ : MDifferentiableAt I (I.prod 𝓘(ℝ, negativeSpinors))
      (fun z => (⟨z, ζ z⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) y)
    (X : TangentSpace I y) :
    mvfderiv I (fun z => inner ℂ (σ z) (ζ z)) y X =
      inner ℂ (A.negativeCovariantDerivative σ y X) (ζ y) +
        inner ℂ (σ y) (A.negativeCovariantDerivative ζ y X) :=
  A.negativeCovariantDerivative_metric hσ hζ X

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual positive column form has zero real complex trace throughout
its original unitary chart, using Pro's proved Hermitian compatibility. -/
theorem originalPositiveComplexColumnField_re_trace
    (q : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
    (hq : ∀ ξ : positiveSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) Φ.target)
    {z : Model4} (hz : z ∈ Φ.source) (v : Model4) :
    (LinearMap.trace ℂ positiveSpinors (originalPositiveComplexColumnField A q Φ hq z v).toLinearMap).re = 0 := by
  let X : TangentSpace I (Φ z) := mfderiv 𝓘(ℝ, Model4) I Φ z
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, Model4)) z).symm v)
  have hq1 (ξ : positiveSpinors) : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) (Φ z) :=
    ((hq ξ).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).of_le (by simp)
  apply re_trace_eq_zero_of_skew_inner (F := positiveSpinors)
    (originalPositiveComplexColumnField A q Φ hq z v)
  intro ξ η
  rw [originalPositiveComplexColumnField_apply A q Φ hq hz v ξ,
    originalPositiveComplexColumnField_apply A q Φ hq hz v η]
  change inner ℂ (columnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) (Φ z) X ξ) η +
    inner ℂ ξ (columnConnectionForm A.positiveCovariantDerivative (realUnitaryCoframe q) (Φ z) X η) = 0
  rw [columnConnectionForm_apply _ _ hq1, columnConnectionForm_apply _ _ hq1]
  change inner ℂ (q (Φ z) (A.positiveCovariantDerivative (fun y => (q y).symm ξ) (Φ z) X)) η +
    inner ℂ ξ (q (Φ z) (A.positiveCovariantDerivative (fun y => (q y).symm η) (Φ z) X)) = 0
  have h := positiveMetricFormula A (fun y => (q y).symm ξ) (fun y => (q y).symm η)
    ((hq1 ξ).mdifferentiableAt one_ne_zero) ((hq1 η).mdifferentiableAt one_ne_zero) X
  have hc : (fun y => inner ℂ ((q y).symm ξ) ((q y).symm η)) =
      fun _ : M => inner ℂ ξ η := funext fun y => LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (q y).symm ξ η
  rw [hc, mvfderiv_const, zero_apply] at h
  have hleft : inner ℂ (q (Φ z) (A.positiveCovariantDerivative (fun y => (q y).symm ξ) (Φ z) X)) η =
      inner ℂ (A.positiveCovariantDerivative (fun y => (q y).symm ξ) (Φ z) X) ((q (Φ z)).symm η) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (E := C.positiveCore.Fiber (Φ z))
        (E' := positiveSpinors) (q (Φ z)) (A.positiveCovariantDerivative (fun y => (q y).symm ξ) (Φ z) X) ((q (Φ z)).symm η)
  have hright : inner ℂ ξ (q (Φ z) (A.positiveCovariantDerivative (fun y => (q y).symm η) (Φ z) X)) =
      inner ℂ ((q (Φ z)).symm ξ) (A.positiveCovariantDerivative (fun y => (q y).symm η) (Φ z) X) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (E := C.positiveCore.Fiber (Φ z))
        (E' := positiveSpinors) (q (Φ z)) ((q (Φ z)).symm ξ) (A.positiveCovariantDerivative (fun y => (q y).symm η) (Φ z) X)
  rw [hleft, hright]
  exact h.symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The SAME assertion for the actual negative chiral connection. -/
theorem originalNegativeComplexColumnField_re_trace
    (q : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
    (hq : ∀ ξ : negativeSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) Φ.target)
    {z : Model4} (hz : z ∈ Φ.source) (v : Model4) :
    (LinearMap.trace ℂ negativeSpinors (originalNegativeComplexColumnField A q Φ hq z v).toLinearMap).re = 0 := by
  let X : TangentSpace I (Φ z) := mfderiv 𝓘(ℝ, Model4) I Φ z
    ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, Model4)) z).symm v)
  have hq1 (ξ : negativeSpinors) : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 1
      (fun y => (⟨y, (q y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) (Φ z) :=
    ((hq ξ).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hz))).of_le (by simp)
  apply re_trace_eq_zero_of_skew_inner (F := negativeSpinors)
    (originalNegativeComplexColumnField A q Φ hq z v)
  intro ξ η
  rw [originalNegativeComplexColumnField_apply A q Φ hq hz v ξ,
    originalNegativeComplexColumnField_apply A q Φ hq hz v η]
  change inner ℂ (columnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) (Φ z) X ξ) η +
    inner ℂ ξ (columnConnectionForm A.negativeCovariantDerivative (realUnitaryCoframe q) (Φ z) X η) = 0
  rw [columnConnectionForm_apply _ _ hq1, columnConnectionForm_apply _ _ hq1]
  change inner ℂ (q (Φ z) (A.negativeCovariantDerivative (fun y => (q y).symm ξ) (Φ z) X)) η +
    inner ℂ ξ (q (Φ z) (A.negativeCovariantDerivative (fun y => (q y).symm η) (Φ z) X)) = 0
  have h := negativeMetricFormula A (fun y => (q y).symm ξ) (fun y => (q y).symm η)
    ((hq1 ξ).mdifferentiableAt one_ne_zero) ((hq1 η).mdifferentiableAt one_ne_zero) X
  have hc : (fun y => inner ℂ ((q y).symm ξ) ((q y).symm η)) =
      fun _ : M => inner ℂ ξ η := funext fun y => LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (q y).symm ξ η
  rw [hc, mvfderiv_const, zero_apply] at h
  have hleft : inner ℂ (q (Φ z) (A.negativeCovariantDerivative (fun y => (q y).symm ξ) (Φ z) X)) η =
      inner ℂ (A.negativeCovariantDerivative (fun y => (q y).symm ξ) (Φ z) X) ((q (Φ z)).symm η) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (E := C.negativeCore.Fiber (Φ z))
        (E' := negativeSpinors) (q (Φ z)) (A.negativeCovariantDerivative (fun y => (q y).symm ξ) (Φ z) X) ((q (Φ z)).symm η)
  have hright : inner ℂ ξ (q (Φ z) (A.negativeCovariantDerivative (fun y => (q y).symm η) (Φ z) X)) =
      inner ℂ ((q (Φ z)).symm ξ) (A.negativeCovariantDerivative (fun y => (q y).symm η) (Φ z) X) := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      LinearIsometryEquiv.inner_map_map (𝕜 := ℂ) (E := C.negativeCore.Fiber (Φ z))
        (E' := negativeSpinors) (q (Φ z)) ((q (Φ z)).symm ξ) (A.negativeCovariantDerivative (fun y => (q y).symm η) (Φ z) X)
  rw [hleft, hright]
  exact h.symm

variable (qp : ∀ y, C.positiveCore.Fiber y ≃ₗᵢ[ℂ] positiveSpinors)
  (qm : ∀ y, C.negativeCore.Fiber y ≃ₗᵢ[ℂ] negativeSpinors)
  (Φ : PartialDiffeomorph 𝓘(ℝ, Model4) I Model4 M ∞)
  (hp : ∀ ξ : positiveSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
    (fun y => (⟨y, (qp y).symm ξ⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) Φ.target)
  (hm : ∀ ξ : negativeSpinors, ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
    (fun y => (⟨y, (qm y).symm ξ⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) Φ.target)

/-- This is exactly the real paired field trace used by the actual coefficient
calculation. Its two original complex traces are retained. -/
theorem originalPairedComplexColumnField_chiralRealTrace
    {z : Model4} (hz : z ∈ Φ.source) (v : Model4) :
    chiralRealTrace (originalPositiveComplexColumnField A qp Φ hp z v,
      originalNegativeComplexColumnField A qm Φ hm z v) = 0 := by
  rw [chiralRealTrace_apply, Complex.sub_re,
    originalPositiveComplexColumnField_re_trace A qp Φ hp hz v,
    originalNegativeComplexColumnField_re_trace A qm Φ hm hz v, sub_self]

/-- The cancellation holds as a germ at every point of the SAME source,
so derivatives of linear trace terms may legitimately be cancelled. -/
theorem eventually_originalPairedComplexColumnField_chiralRealTrace
    {z : Model4} (hz : z ∈ Φ.source) :
    ∀ᶠ w in 𝓝 z, ∀ v, chiralRealTrace
      (originalPositiveComplexColumnField A qp Φ hp w v,
       originalNegativeComplexColumnField A qm Φ hm w v) = 0 := by
  filter_upwards [Φ.open_source.mem_nhds hz] with w hw v
  exact originalPairedComplexColumnField_chiralRealTrace A qp qm Φ hp hm hw v

#check @originalPositiveComplexColumnField_re_trace
#print axioms originalPositiveComplexColumnField_re_trace
#check @originalNegativeComplexColumnField_re_trace
#print axioms originalNegativeComplexColumnField_re_trace
#check @originalPairedComplexColumnField_chiralRealTrace
#print axioms originalPairedComplexColumnField_chiralRealTrace
#check @eventually_originalPairedComplexColumnField_chiralRealTrace
#print axioms eventually_originalPairedComplexColumnField_chiralRealTrace
end IndexTheory.SpinCIndex.ProHermitianTraceConsumer
