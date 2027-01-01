import Continuation.DiracNativeCurvature.ParallelCurvature
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism
import Smoothability.Topology.TangentSpinConnectionComplex
import Continuation.SpinCCompatibility.Donor.ComplexSmoothSections

/-! Complex linearity of the independently defined original spin curvature. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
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
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

private local instance spinorComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
private local instance spinorComplexBundle : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

/-- Constant complex scalars commute with the original curvature tensor. -/
theorem spinConnection_curvatureTensor_complex_smul (x : M)
    (u v : TangentSpace I x) (z : ℂ) (w : s.spinorCore.Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinConnection.curvatureTensor x u v (z • w) =
      z • s.spinConnection.curvatureTensor x u v w := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let P : ∀ y, s.spinorCore.Fiber y →L[ℝ] s.spinorCore.Fiber y :=
    fun y => (z • ContinuousLinearMap.id ℂ (s.spinorCore.Fiber y)).restrictScalars ℝ
  have hP : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (S →L[ℝ] S) y (P y)) := by
    apply (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := S) (G := S)
      (V := s.spinorCore.Fiber) (W := s.spinorCore.Fiber) P).mpr
    intro ψ hψ
    exact IndexTheory.Index.ComplexSmoothSections.contMDiff_complex_smul hψ z
  exact s.spinConnection.curvatureTensor_commutes_of_parallel P hP
    (fun ψ hψ y a => s.spinConnection_complex_smul y ψ
      ((hψ y).mdifferentiableAt (by simp)) z a) x u v w

/-- The original curvature endomorphism is complex-linear as an actual fiber map. -/
theorem spinCurvatureEndomorphism_complex_smul (x : M) (z : ℂ) (w : s.spinorCore.Fiber x) :
    s.spinCurvatureEndomorphism x (z • w) = z • s.spinCurvatureEndomorphism x w := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  rw [spinCurvatureEndomorphism, spinCurvatureEndomorphismInChart_apply,
    spinCurvatureEndomorphismInChart_apply]
  rw [smul_comm z (1 / 2 : ℝ)]
  apply congrArg (fun a : s.spinorCore.Fiber x => (1 / 2 : ℝ) • a)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [s.spinConnection_curvatureTensor_complex_smul, map_smul, map_smul]

/-- Bundle the same original curvature value complex-linearly, preserving its original topology. -/
def complexSpinCurvatureEndomorphism (x : M) :
    s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x where
  toFun := s.spinCurvatureEndomorphism x
  map_add' := (s.spinCurvatureEndomorphism x).map_add
  map_smul' := fun z w => s.spinCurvatureEndomorphism_complex_smul x z w
  cont := (s.spinCurvatureEndomorphism x).continuous

/-- Restriction of scalars recovers exactly the independently defined original real operator. -/
@[simp] theorem complexSpinCurvatureEndomorphism_restrictScalars (x : M) :
    (s.complexSpinCurvatureEndomorphism x).restrictScalars ℝ = s.spinCurvatureEndomorphism x := rfl

/-- The complex bundle changes no value of the original curvature contraction. -/
@[simp] theorem complexSpinCurvatureEndomorphism_apply (x : M) (w : s.spinorCore.Fiber x) :
    s.complexSpinCurvatureEndomorphism x w = s.spinCurvatureEndomorphism x w := rfl

/-- The same complex curvature acts smoothly jointly in the original base and fiber. -/
theorem contMDiff_complexSpinCurvatureEndomorphism_apply :
    ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, S)) ∞
      (fun p : Bundle.TotalSpace S s.spinorCore.Fiber =>
        TotalSpace.mk' S p.proj (s.complexSpinCurvatureEndomorphism p.proj p.2)) :=
  ((s.contMDiff_spinCurvatureEndomorphism).comp
    (contMDiff_proj (F := S) s.spinorCore.Fiber)).clm_bundle_apply contMDiff_id

end Smoothability.TangentSpinLift
