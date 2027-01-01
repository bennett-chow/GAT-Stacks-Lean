import Continuation.SignatureRadialAlternating.AlternatingSection

/-! Smoothness of the original radial alternating section at its center. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
/-- The zero extension of the canonical radial form is smooth near its center. -/
theorem radialTransportAlternatingSection_contMDiffAt
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, radialTransportAlternatingSection g p a y⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) p := by
  let e := trivializationAt E (TangentSpace I) p
  have he : p ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) p
  let A : M → TangentSpace I p →L[ℝ] E := fun y =>
    (e.continuousLinearMapAt ℝ y).comp (radialTransportLinearMapAt g p y).toContinuousLinearMap
  have hA : ContMDiffAt I 𝓘(ℝ, TangentSpace I p →L[ℝ] E) ∞ A p := by
    apply contMDiffAt_clm_of_pointwise
    intro v
    have hv := (contMDiffAt_totalSpace.mp (radialTransportSection_contMDiffAt_center g p v)).2
    apply hv.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (radialTransportSection g p v y)
  have hAp : A p = (e.continuousLinearEquivAt ℝ p he).toContinuousLinearMap := by
    ext v
    change e.continuousLinearMapAt ℝ p (radialTransportSection g p v p) = _
    rw [radialTransportSection_center]
    exact congrArg (fun L : TangentSpace I p →L[ℝ] E => L v)
      (e.coe_continuousLinearEquivAt_eq' (R := ℝ) he).symm
  have hAi : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] TangentSpace I p) ∞
      (fun y => (A y).inverse) p := by
    have hi := contDiffAt_map_inverse (n := (∞ : WithTop ℕ∞))
      (e.continuousLinearEquivAt ℝ p he)
    rw [← hAp] at hi
    exact hi.comp_contMDiffAt hA
  have hcomp : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun y => a.compContinuousLinearMap (A y).inverse) p :=
    (hAi.compContinuousLinearMapCLM (F₃ := ℝ) (ι := Fin k)).clm_apply
      (contMDiffAt_const (c := a))
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, hcomp.congr_of_eventuallyEq ?_⟩
  filter_upwards [e.open_baseSet.mem_nhds he,
    (radialTransportSectionDomain_isOpen g p).mem_nhds
      (mem_radialTransportSectionDomain_self g p)] with y hy hD
  let T : TangentSpace I p ≃L[ℝ] TangentSpace I y :=
    (LinearEquiv.ofBijective (radialTransportLinearMapAt g p y)
      ⟨radialTransportSection_injective g p y hD,
        radialTransportLinearMapAt_surjective g p y hD⟩).toContinuousLinearEquiv
  let C := T.trans (e.continuousLinearEquivAt ℝ y hy)
  have hAy : A y = C.toContinuousLinearMap := by
    exact (congrArg (fun L : TangentSpace I y →L[ℝ] E => L.comp T.toContinuousLinearMap)
      (e.coe_continuousLinearEquivAt_eq' (R := ℝ) hy)).symm
  rw [hAy, ContinuousLinearMap.inverse_equiv C]
  simp only [radialTransportAlternatingSection, dite_eq_left hD,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  have hcoord : ContinuousAlternatingMap.inCoordinates E ℝ
      (E₁ := TangentSpace I) (E₂ := Bundle.Trivial M ℝ) p y p y
      (a.compContinuousLinearMap (radialTransportInverseAt g p y hD)) =
        (a.compContinuousLinearMap (radialTransportInverseAt g p y hD)).compContinuousLinearMap
          (e.symmL ℝ y) := by
    ext v
    simp [ContinuousAlternatingMap.inCoordinates, e]
  rw [hcoord]
  ext v
  change a (fun i => radialTransportInverseAt g p y hD (e.symmL ℝ y (v i))) =
    a (fun i => C.symm (v i))
  congr 1
  funext i
  change T.symm (e.symmL ℝ y (v i)) =
    T.symm ((e.continuousLinearEquivAt ℝ y hy).symm (v i))
  rw [e.symm_continuousLinearEquivAt_eq hy]

end DifferentialGeometry.Geometry.Riemannian.Variation
