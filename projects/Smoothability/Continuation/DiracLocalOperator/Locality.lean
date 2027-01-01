import Continuation.DiracLocalOperator.LocalDerivative
import Continuation.DiracRawConnection.RawBundleConnectionLaplacian
import Smoothability.Topology.TangentSpinConnectionRegularity

/-! Locality of the original raw spinor Laplacian on actual C² section germs. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

private local instance localityBaseRank : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance localitySpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance localitySpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance localitySpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance localitySpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance localitySpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The original raw Laplacian depends only on the C² germ of the supplied section.
The second section's regularity follows from its actual agreement near the point. -/
theorem originalRawConnectionLaplacian_congr_of_eventuallyEq
    (ψ φ : ∀ y, s.spinorCore.Fiber y) (x : M)
    (hψ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (hψφ : ∀ᶠ y in 𝓝 x, ψ y = φ y) :
    rawBundleConnLap s.metric s.spinConnection ψ x =
      rawBundleConnLap s.metric s.spinConnection φ x := by
  classical
  have hφ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => TotalSpace.mk' S y (φ y)) x :=
    hψ.congr_of_eventuallyEq
      (hψφ.mono fun y hy => congrArg (TotalSpace.mk' S y) hy.symm)
  have hψD := hψ.mdifferentiableAt (by norm_num)
  have hφD := hφ.mdifferentiableAt (by norm_num)
  have hDψ := s.spinConnection_contMDiff.contMDiffAt (m := 1) (n := 2) hψ (by norm_num)
  have hDφ := s.spinConnection_contMDiff.contMDiffAt (m := 1) (n := 2) hφ (by norm_num)
  have hψN := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hψ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  have hφN := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  have hcov := s.spinConnection.isCovariantDerivativeOnUniv
  have hnear : ∀ᶠ y in 𝓝 x, s.spinConnection ψ y = s.spinConnection φ y := by
    filter_upwards [hψN, hφN, eventually_eventually_nhds.2 hψφ] with y hyψ hyφ hyEq
    exact hcov.congr_of_eventuallyEq
      (hyψ.mdifferentiableAt (by simp)) (hyφ.mdifferentiableAt (by simp))
      Filter.univ_mem hyEq
  have hpoint := hcov.congr_of_eventuallyEq hψD hφD Filter.univ_mem hψφ
  rw [rawBundleConnLap_def, rawBundleConnLap_def]
  apply Finset.sum_congr rfl
  intro i _
  let e := smoothOrthoFrame s.metric x i
  have he : ContMDiffAt I I.tangent 1
      (fun y => (⟨y, e y⟩ : TangentBundle I M)) x :=
    ((smoothOrthoFrame_smooth s.metric x i) x).of_le (by simp)
  have hA := hDψ.clm_bundle_apply he
  have hB := hDφ.clm_bundle_apply he
  have hdir : ∀ᶠ y in 𝓝 x,
      s.spinConnection ψ y (e y) = s.spinConnection φ y (e y) :=
    hnear.mono fun y hy => congrArg (fun A => A (e y)) hy
  have hout := hcov.congr_of_eventuallyEq
    (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
    Filter.univ_mem hdir
  have houter := congrArg (fun A => A (e x)) hout
  have hinner := congrArg (fun A => A (LeviCivita s.metric e x (e x))) hpoint
  change s.spinConnection (fun y => s.spinConnection ψ y (e y)) x (e x) -
      s.spinConnection ψ x (LeviCivita s.metric e x (e x)) = _
  rw [houter, hinner]
  rfl

end Smoothability.SpinSpinCCompatibility
