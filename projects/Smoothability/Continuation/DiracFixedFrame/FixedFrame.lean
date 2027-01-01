import Continuation.DiracRawConnection.RawBundleConnectionLaplacian
import Continuation.DiracNormalLaplacian.NormalDerivative
import Continuation.DiracCurvatureContraction.NativeFrame
import Continuation.SpinCCompatibility.LeviCivitaCompatibility
import Continuation.SpinCCompatibility.Donor.ConnectionEnergy4
import Smoothability.Topology.TangentSpinorHessian

/-! The original corrected raw Laplacian in a fixed original local orthonormal frame. -/
noncomputable section
open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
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

private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

/-- A fixed original smooth orthonormal frame computes the same corrected raw Laplacian
throughout its original chart. Only a C2 germ of the section at the evaluation point is needed. -/
theorem spinor_rawLaplacian_eq_fixed_frame_trace
    (c : s.SmoothFrameLiftCover) (a x : M) (hx : x ∈ c.cover a)
    (σ : ∀ y, s.spinorCore.Fiber y)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => (⟨y, σ y⟩ : TotalSpace S s.spinorCore.Fiber)) x) :
    rawBundleConnLap s.metric s.spinConnection σ x =
      ∑ i : Fin 4,
        (s.spinConnection (fun y => s.spinConnection σ y (c.frameColumn a i y)) x
          (c.frameColumn a i x) - s.spinConnection σ x
            (s.tangentMetricConnection (c.frameColumn a i) x (c.frameColumn a i x))) := by
  classical
  have hA : MDifferentiableAt I (I.prod 𝓘(ℝ, E4 →L[ℝ] S))
      (fun y => (⟨y, s.spinConnection σ y⟩ : TotalSpace (E4 →L[ℝ] S)
        (fun y => TangentSpace I y →L[ℝ] s.spinorCore.Fiber y))) x :=
    (s.spinConnection_contMDiff.contMDiffAt (m := 1) hσ (by norm_num)).mdifferentiableAt
      one_ne_zero
  let A := s.spinConnectionHomAt (s.spinConnection σ) x hA
  have hraw : rawBundleConnLap s.metric s.spinConnection σ x =
      ∑ i : Fin (Module.finrank ℝ E4), A
        (smoothOrthoFrame s.metric x i x) (smoothOrthoFrame s.metric x i x) := by
    rw [rawBundleConnLap_def]
    apply Finset.sum_congr rfl
    intro i _
    have hi := ((smoothOrthoFrame_smooth s.metric x i) x).mdifferentiableAt (by simp)
    have h := s.spinConnectionHomAt_apply (s.spinConnection σ) x hA
      (smoothOrthoFrame s.metric x i) hi (smoothOrthoFrame s.metric x i x)
    rw [originalLeviCivita_eq_donor s (smoothOrthoFrame s.metric x i) x hi] at h
    exact h.symm
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup s.metric
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace s.metric
  let fixed : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).map (metricCoframe c a x).symm
  have hfixed (i : Fin 4) : fixed i = c.frameColumn a i x := by
    simp only [fixed, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
    exact metricCoframe_symm_single c a x hx i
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
  have htrace := fixed.sum_bilinear_diag_eq raw A.toLinearMap₁₂
  change (∑ i, A (fixed i) (fixed i)) = ∑ i, A (raw i) (raw i) at htrace
  have htrace' : (∑ i : Fin 4, A (c.frameColumn a i x) (c.frameColumn a i x)) =
      ∑ i : Fin (Module.finrank ℝ E4), A
        (smoothOrthoFrame s.metric x i x) (smoothOrthoFrame s.metric x i x) := by
    simpa only [hfixed, raw, OrthonormalBasis.coe_mk] using htrace
  rw [hraw, ← htrace']
  apply Finset.sum_congr rfl
  intro i _
  exact s.spinConnectionHomAt_apply (s.spinConnection σ) x hA (c.frameColumn a i)
    (((c.contMDiffOn_frameColumn a i).contMDiffAt
      ((c.cover a).isOpen.mem_nhds hx)).mdifferentiableAt (by simp)) (c.frameColumn a i x)

end Smoothability.SpinSpinCCompatibility
