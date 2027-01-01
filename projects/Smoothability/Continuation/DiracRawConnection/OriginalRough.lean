import Continuation.DiracRawConnection.RawBundleConnectionLaplacian
import Continuation.SpinCCompatibility.LeviCivitaCompatibility
import Continuation.SpinCCompatibility.Donor.ConnectionEnergy4
import Smoothability.Topology.TangentSpinorHessian

/-! The original rough Laplacian is the negative of the literal corrected raw trace. -/
noncomputable section
open Bundle Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
private instance modelFinrankNeZero : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The literal raw frame computes the diagonal trace of the original corrected Hessian. -/
theorem originalRawConnectionLaplacian_eq_hessian_trace
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    rawBundleConnLap s.metric s.spinConnection ψ x =
      ∑ i : Fin (Module.finrank ℝ E4), s.spinConnectionHessian ψ hψ x
        (smoothOrthoFrame s.metric x i x) (smoothOrthoFrame s.metric x i x) := by
  rw [rawBundleConnLap_def]
  apply Finset.sum_congr rfl
  intro i _
  have hE := ((smoothOrthoFrame_smooth s.metric x i) x).mdifferentiableAt (by simp)
  symm
  rw [s.spinConnectionHessian_apply ψ hψ x (smoothOrthoFrame s.metric x i) hE,
    originalLeviCivita_eq_donor s (smoothOrthoFrame s.metric x i) x hE]
  rfl

/-- The original positive-sign rough Laplacian has exactly the opposite raw-trace sign.
The raw operator retains its original smooth frame and Levi-Civita correction. -/
theorem originalRoughLaplacian_eq_neg_raw
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    s.spinorRoughLaplacian ψ hψ x = -rawBundleConnLap s.metric s.spinConnection ψ x := by
  classical
  let c := s.smoothFrameLiftCover
  let A := s.spinConnectionHessian ψ hψ x
  have holdtrace : s.spinorRoughLaplacian ψ hψ x =
      -∑ i : Fin 4, A (c.frameColumn x i x) (c.frameColumn x i x) := by
    rw [s.spinorRoughLaplacian_inChart ψ hψ x x (c.mem_cover x)]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    have hE := ((c.contMDiffOn_frameColumn x i).contMDiffAt
      ((c.cover x).isOpen.mem_nhds (c.mem_cover x))).mdifferentiableAt (by simp)
    exact (s.spinConnectionHessian_apply ψ hψ x (c.frameColumn x i) hE
      (c.frameColumn x i x)).symm
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup s.metric
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace s.metric
  let old : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).map (metricCoframe c x x).symm
  have hold (i : Fin 4) : old i = c.frameColumn x i x := by
    simp only [old, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
    exact metricCoframe_symm_single c x x (c.mem_cover x) i
  have hon : Orthonormal ℝ (fun i : Fin (Module.finrank ℝ E4) =>
      smoothOrthoFrame s.metric x i x) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact smoothOrthoFrame_orthonormal_at_center s.metric x i j
  have hcard : Fintype.card (Fin (Module.finrank ℝ E4)) =
      Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  let raw : OrthonormalBasis (Fin (Module.finrank ℝ E4)) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have htrace := old.sum_bilinear_diag_eq raw A.toLinearMap₁₂
  change (∑ i, A (old i) (old i)) = ∑ i, A (raw i) (raw i) at htrace
  have htrace' : (∑ i : Fin 4, A (c.frameColumn x i x) (c.frameColumn x i x)) =
      ∑ i : Fin (Module.finrank ℝ E4), A
        (smoothOrthoFrame s.metric x i x) (smoothOrthoFrame s.metric x i x) := by
    simpa only [hold, raw, OrthonormalBasis.coe_mk] using htrace
  exact holdtrace.trans ((congrArg Neg.neg htrace').trans
    (congrArg Neg.neg (originalRawConnectionLaplacian_eq_hessian_trace s ψ hψ x)).symm)

end Smoothability.SpinSpinCCompatibility
