import Continuation.DiracCurvatureIndex.All
import Continuation.DiracCurvatureVolume.All
import Continuation.DiracCurvatureSmooth.All

/-! The index theorem requires only the original compact closed tangent Spin manifold. -/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example (s : TangentSpinLift I M) :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (1 / (192 * Real.pi ^ 2)) * ∫ p,
        let e := (s.frameProjection
          (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
        s.tangentCurvatureTraceFourForm p (fun i => e (Pi.single i 1)) ∂s.metricVolume :=
  positiveSpinorH1Dirac_index_eq_curvature_integral (s := s)

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
example (s : TangentSpinLift I M) (x : M) :
    let _ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)) :=
      .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let _ : Fact (Module.finrank ℝ (TangentSpace I x) = 4) := ⟨s.modelRank⟩
    let e := (s.frameProjection
      (⟨x, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
    (s.tangentCurvatureTraceFourForm x).toAlternatingMap =
      s.tangentCurvatureTraceFourForm x (fun i => e (Pi.single i 1)) •
        (s.orientation x).volumeForm :=
  s.tangentCurvatureTraceFourForm_eq_smul_volumeForm_principal_frame x

end Smoothability.SpinSpinCCompatibility

example (f : (EuclideanSpace ℝ (Fin 0)) [⋀^Fin 0]→ₗ[ℝ] ℝ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0) := ⟨by simp⟩
    let b := EuclideanSpace.basisFun (Fin 0) ℝ
    f = f b • b.toBasis.orientation.volumeForm := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0) := ⟨by simp⟩
  exact f.eq_smul_volumeForm _ (EuclideanSpace.basisFun (Fin 0) ℝ) rfl

section CurvatureSmoothConsumer
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

example (s : Smoothability.TangentSpinLift I M) :
    s.tangentCurvatureTraceSmoothFourForm.IsClosed ∧
      (s.tangentCurvatureTraceSmoothFourForm).1 =
        (fun x => s.tangentCurvatureTraceFourForm x) :=
  ⟨s.tangentCurvatureTraceSmoothFourForm_isClosed,
    s.tangentCurvatureTraceSmoothFourForm_toRoughForm⟩
end CurvatureSmoothConsumer

example (φ : TauCeti.RoughForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
    (EuclideanSpace ℝ (Fin 0)) ℝ 0) : TauCeti.mextDeriv φ = 0 :=
  TauCeti.mextDeriv_eq_zero_of_finrank_le φ (by simp)

example (f : ℝ → (EuclideanSpace ℝ (Fin 0)) [⋀^Fin 0]→L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 0)) [⋀^Fin 0]→L[ℝ] ℝ) ∞ f ↔
      ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => f t (EuclideanSpace.basisFun (Fin 0) ℝ)) :=
  ContinuousAlternatingMap.contMDiff_iff_apply_basis
    (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis
