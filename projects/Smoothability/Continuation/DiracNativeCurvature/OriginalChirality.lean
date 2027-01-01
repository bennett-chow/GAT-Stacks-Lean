import Continuation.DiracNativeCurvature.ParallelCurvature
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism
import Smoothability.Topology.TangentChiralClifford
import Smoothability.Topology.TangentSpinConnectionChirality

/-! Original spin curvature preserves the original chiral eigenspaces. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E₊" => Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)
local notation "E₋" => Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance spinorFinite (x : M) : FiniteDimensional ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance chiralBundle (r : ℂ) :
    FiberBundle (Module.End.eigenspace (Matrix.toLin' chirality) r)
      (s.chiralSpinorCore r).Fiber := s.chiralSpinorSmoothAtlas r
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

private def positiveProjectionEndo (x : M) :
    s.spinorCore.Fiber x →L[ℝ] s.spinorCore.Fiber x :=
  ((E₊).subtypeL.comp
    ⟨positiveChiralProjection, continuous_positiveChiralProjection⟩).restrictScalars ℝ

/-- The original curvature tensor commutes with the actual parallel positive projection. -/
theorem spinConnection_curvatureTensor_positiveProjection (x : M)
    (u v : TangentSpace I x) (z : s.spinorCore.Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinConnection.curvatureTensor x u v
      (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨x, z⟩)).2 =
      (s.chiralSpinorInclusion 1
        (s.positiveSpinorProjection ⟨x, s.spinConnection.curvatureTensor x u v z⟩)).2 := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  have hP : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (S →L[ℝ] S) y (positiveProjectionEndo s y)) := by
    apply (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := S) (G := S)
      (V := s.spinorCore.Fiber) (W := s.spinorCore.Fiber) (positiveProjectionEndo s)).mpr
    intro ψ hψ
    exact s.contMDiff_positiveSpinorInclusion.comp
      (s.contMDiff_positiveSpinorProjection.comp hψ)
  exact s.spinConnection.curvatureTensor_commutes_of_parallel (positiveProjectionEndo s) hP
    (fun ψ hψ y w => s.spinConnection_positiveProjection y ψ
      ((hψ y).mdifferentiableAt (by simp)) w) x u v z

private theorem curvatureTensor_positive_mem (x : M) (u v : TangentSpace I x)
    (z : (s.chiralSpinorCore 1).Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinConnection.curvatureTensor x u v (s.chiralSpinorInclusion 1 ⟨x, z⟩).2 ∈ E₊ := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  have h := s.spinConnection_curvatureTensor_positiveProjection x u v
    (s.chiralSpinorInclusion 1 ⟨x, z⟩).2
  change s.spinConnection.curvatureTensor x u v
    (positiveChiralProjection ((id (α := E₊) z) : S) : S) =
      (positiveChiralProjection
        (s.spinConnection.curvatureTensor x u v ((id (α := E₊) z) : S)) : S) at h
  simp only [positiveChiralProjection_self] at h
  change s.spinConnection.curvatureTensor x u v ((id (α := E₊) z) : S) ∈ E₊
  rw [h]
  exact (positiveChiralProjection _).property

/-- The independently defined original curvature contraction preserves positive chirality. -/
theorem spinCurvatureEndomorphism_positive_mem (x : M)
    (z : (s.chiralSpinorCore 1).Fiber x) :
    s.spinCurvatureEndomorphism x (s.chiralSpinorInclusion 1 ⟨x, z⟩).2 ∈ E₊ := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let U : Submodule ℝ (s.spinorCore.Fiber x) := (E₊).restrictScalars ℝ
  change s.spinCurvatureEndomorphismInChart x x
    (id (α := s.spinorCore.Fiber x) (s.chiralSpinorInclusion 1 ⟨x, z⟩).2) ∈ U
  rw [s.spinCurvatureEndomorphismInChart_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  let u := s.smoothFrameLiftCover.frameColumn x i x
  let v := s.smoothFrameLiftCover.frameColumn x j x
  let w : (s.chiralSpinorCore 1).Fiber x :=
    ⟨s.spinConnection.curvatureTensor x u v (s.chiralSpinorInclusion 1 ⟨x, z⟩).2,
      s.curvatureTensor_positive_mem x u v z⟩
  exact (s.negativeTangentClifford x u (s.positiveTangentClifford x v w)).property

private def negativeProjectionEndo (x : M) :
    s.spinorCore.Fiber x →L[ℝ] s.spinorCore.Fiber x :=
  ((E₋).subtypeL.comp
    ⟨negativeChiralProjection, continuous_negativeChiralProjection⟩).restrictScalars ℝ

/-- The original curvature tensor commutes with the actual parallel negative projection. -/
theorem spinConnection_curvatureTensor_negativeProjection (x : M)
    (u v : TangentSpace I x) (z : s.spinorCore.Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinConnection.curvatureTensor x u v
      (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨x, z⟩)).2 =
      (s.chiralSpinorInclusion (-1)
        (s.negativeSpinorProjection ⟨x, s.spinConnection.curvatureTensor x u v z⟩)).2 := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  have hP : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (S →L[ℝ] S) y (negativeProjectionEndo s y)) := by
    apply (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := S) (G := S)
      (V := s.spinorCore.Fiber) (W := s.spinorCore.Fiber) (negativeProjectionEndo s)).mpr
    intro ψ hψ
    exact s.contMDiff_negativeSpinorInclusion.comp
      (s.contMDiff_negativeSpinorProjection.comp hψ)
  exact s.spinConnection.curvatureTensor_commutes_of_parallel (negativeProjectionEndo s) hP
    (fun ψ hψ y w => s.spinConnection_negativeProjection y ψ
      ((hψ y).mdifferentiableAt (by simp)) w) x u v z

private theorem curvatureTensor_negative_mem (x : M) (u v : TangentSpace I x)
    (z : (s.chiralSpinorCore (-1)).Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinConnection.curvatureTensor x u v (s.chiralSpinorInclusion (-1) ⟨x, z⟩).2 ∈ E₋ := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  have h := s.spinConnection_curvatureTensor_negativeProjection x u v
    (s.chiralSpinorInclusion (-1) ⟨x, z⟩).2
  change s.spinConnection.curvatureTensor x u v
    (negativeChiralProjection ((id (α := E₋) z) : S) : S) =
      (negativeChiralProjection
        (s.spinConnection.curvatureTensor x u v ((id (α := E₋) z) : S)) : S) at h
  simp only [negativeChiralProjection_self] at h
  change s.spinConnection.curvatureTensor x u v ((id (α := E₋) z) : S) ∈ E₋
  rw [h]
  exact (negativeChiralProjection _).property

/-- The independently defined original curvature contraction preserves negative chirality. -/
theorem spinCurvatureEndomorphism_negative_mem (x : M)
    (z : (s.chiralSpinorCore (-1)).Fiber x) :
    s.spinCurvatureEndomorphism x (s.chiralSpinorInclusion (-1) ⟨x, z⟩).2 ∈ E₋ := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let U : Submodule ℝ (s.spinorCore.Fiber x) := (E₋).restrictScalars ℝ
  change s.spinCurvatureEndomorphismInChart x x
    (id (α := s.spinorCore.Fiber x) (s.chiralSpinorInclusion (-1) ⟨x, z⟩).2) ∈ U
  rw [s.spinCurvatureEndomorphismInChart_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  let u := s.smoothFrameLiftCover.frameColumn x i x
  let v := s.smoothFrameLiftCover.frameColumn x j x
  let w : (s.chiralSpinorCore (-1)).Fiber x :=
    ⟨s.spinConnection.curvatureTensor x u v (s.chiralSpinorInclusion (-1) ⟨x, z⟩).2,
      s.curvatureTensor_negative_mem x u v z⟩
  exact (s.positiveTangentClifford x u (s.negativeTangentClifford x v w)).property

end Smoothability.TangentSpinLift
