import Continuation.DiracCurvatureWedge.NativeForm
import Continuation.DiracCurvatureVolume.VolumeForm

/-! The genuine original curvature trace wedge and the original oriented metric volume form. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

/-- In any actual oriented metric frame, the genuine tangent curvature trace wedge is
its frame coefficient times the original orientation metric volume form. -/
theorem tangentCurvatureTraceFourForm_eq_smul_volumeForm (x : M)
    (e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap))
    (he : Orientation.map (Fin 4) e.toLinearEquiv
      (Pi.basisFun ℝ (Fin 4)).orientation = s.orientation x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let _ : Fact (Module.finrank ℝ (TangentSpace I x) = 4) := ⟨s.modelRank⟩
    (s.tangentCurvatureTraceFourForm x).toAlternatingMap =
      s.tangentCurvatureTraceFourForm x (fun i => e (Pi.single i 1)) •
        (s.orientation x).volumeForm := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : Fact (Module.finrank ℝ (TangentSpace I x) = 4) := ⟨s.modelRank⟩
  let b := (Pi.basisFun ℝ (Fin 4)).map e.toLinearEquiv
  have hb (i : Fin 4) : b i = e (Pi.single i 1) := by
    simp [b, Pi.basisFun_apply]
  have ho : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    change s.metric.inner x (b i) (b j) = _
    rw [hb, hb]
    change (s.metric.inner x).toBilinForm (e (Pi.single i 1)) (e (Pi.single j 1)) = _
    rw [bilin_positiveCliffordFrame_coordinate (s.metric.inner x).toBilinForm
      (s.metric.symm x) e]
    simp [Pi.single_apply]
  have hor : (b.toOrthonormalBasis ho).toBasis.orientation = s.orientation x := by
    rw [Module.Basis.toBasis_toOrthonormalBasis]
    change ((Pi.basisFun ℝ (Fin 4)).map e.toLinearEquiv).orientation = _
    rw [Module.Basis.orientation_map]
    exact he
  have h := (s.tangentCurvatureTraceFourForm x).toAlternatingMap.eq_smul_volumeForm
    (s.orientation x) (b.toOrthonormalBasis ho) hor
  have hbfun : (b : Fin 4 → TangentSpace I x) = (fun i => e (Pi.single i 1)) :=
    funext hb
  simpa only [Module.Basis.coe_toOrthonormalBasis, hbfun,
    ContinuousAlternatingMap.coe_toAlternatingMap] using h

/-- The genuine curvature trace four-form is its coefficient in the original oriented
principal metric frame times the original orientation's metric volume form. -/
theorem tangentCurvatureTraceFourForm_eq_smul_volumeForm_principal_frame (x : M) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let _ : Fact (Module.finrank ℝ (TangentSpace I x) = 4) := ⟨s.modelRank⟩
    let e := (s.frameProjection
      (⟨x, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
    (s.tangentCurvatureTraceFourForm x).toAlternatingMap =
      s.tangentCurvatureTraceFourForm x (fun i => e (Pi.single i 1)) •
        (s.orientation x).volumeForm := by
  exact s.tangentCurvatureTraceFourForm_eq_smul_volumeForm x
    (s.frameProjection
      (⟨x, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
    (s.frameProjection
      (⟨x, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).map_orientation

end Smoothability.TangentSpinLift
