import Continuation.DiracRawConnection.OriginalRough
import Smoothability.Topology.TangentSpinorHomDerivative

/-! The actual raw spinor Laplacian in a fixed frame under local differentiability. -/

noncomputable section

open Bundle Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance traceSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance traceSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance traceSpinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance traceSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance traceSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The original raw Laplacian is the corrected trace in any frame orthonormal at the point.
Only the first covariant derivative and the frame germs need to be differentiable there. -/
theorem originalRawConnectionLaplacian_eq_sum_of_orthonormal
    (ψ : ∀ y, s.spinorCore.Fiber y) (x : M)
    (hDψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E4 →L[ℝ] S))
      (fun y => TotalSpace.mk' (E4 →L[ℝ] S) y (s.spinConnection ψ y)) x)
    (e : Fin 4 → ∀ y, TangentSpace I y)
    (he : ∀ i j, s.metric.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (heD : ∀ i, MDifferentiableAt I I.tangent
      (fun y => (⟨y, e i y⟩ : TangentBundle I M)) x) :
    rawBundleConnLap s.metric s.spinConnection ψ x =
      ∑ i : Fin 4, (s.spinConnection (fun y => s.spinConnection ψ y (e i y)) x (e i x) -
        s.spinConnection ψ x (s.tangentMetricConnection (e i) x (e i x))) := by
  classical
  let A := s.spinConnectionHomAt (s.spinConnection ψ) x hDψ
  have hraw : rawBundleConnLap s.metric s.spinConnection ψ x =
      ∑ i : Fin (Module.finrank ℝ E4),
        A (smoothOrthoFrame s.metric x i x) (smoothOrthoFrame s.metric x i x) := by
    rw [rawBundleConnLap_def]
    apply Finset.sum_congr rfl
    intro i _
    have hE := ((smoothOrthoFrame_smooth s.metric x i) x).mdifferentiableAt (by simp)
    symm
    rw [s.spinConnectionHomAt_apply (s.spinConnection ψ) x hDψ
      (smoothOrthoFrame s.metric x i) hE,
      originalLeviCivita_eq_donor s (smoothOrthoFrame s.metric x i) x hE]
    rfl
  have hetrace : (∑ i : Fin 4, A (e i x) (e i x)) =
      ∑ i : Fin 4, (s.spinConnection (fun y => s.spinConnection ψ y (e i y)) x (e i x) -
        s.spinConnection ψ x (s.tangentMetricConnection (e i) x (e i x))) := by
    apply Finset.sum_congr rfl
    intro i _
    exact s.spinConnectionHomAt_apply (s.spinConnection ψ) x hDψ (e i) (heD i) (e i x)
  let B := A.toLinearMap₁₂
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup s.metric
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace s.metric
  have heon : Orthonormal ℝ (fun i : Fin 4 => e i x) := by
    rw [orthonormal_iff_ite]
    exact he
  have hecard : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    change Fintype.card (Fin 4) = Module.finrank ℝ E4
    simp
  let old : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk heon (heon.linearIndependent.span_eq_top_of_card_eq_finrank' hecard).ge
  have hrawon : Orthonormal ℝ (fun i : Fin (Module.finrank ℝ E4) =>
      smoothOrthoFrame s.metric x i x) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact smoothOrthoFrame_orthonormal_at_center s.metric x i j
  have hrawcard : Fintype.card (Fin (Module.finrank ℝ E4)) =
      Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  let raw : OrthonormalBasis (Fin (Module.finrank ℝ E4)) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk hrawon
      (hrawon.linearIndependent.span_eq_top_of_card_eq_finrank' hrawcard).ge
  have htrace := old.sum_bilinear_diag_eq raw B
  change (∑ i, A (old i) (old i)) = ∑ i, A (raw i) (raw i) at htrace
  have htrace' : (∑ i : Fin 4, A (e i x) (e i x)) =
      ∑ i : Fin (Module.finrank ℝ E4),
        A (smoothOrthoFrame s.metric x i x) (smoothOrthoFrame s.metric x i x) := by
    simpa only [old, raw, OrthonormalBasis.coe_mk] using htrace
  exact hraw.trans (htrace'.symm.trans hetrace)

end Smoothability.SpinSpinCCompatibility
