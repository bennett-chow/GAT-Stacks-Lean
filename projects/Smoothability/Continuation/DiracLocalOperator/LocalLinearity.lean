import Continuation.DiracLocalOperator.LocalDerivative
import Continuation.DiracRawConnection.RawBundleConnectionLaplacian
import Continuation.SpinCCompatibility.Donor.ComplexSmoothSections
import Smoothability.Topology.TangentSpinConnectionRegularity
import Smoothability.Topology.TangentSpinConnectionComplex

/-! Algebraic laws for the original raw spinor Laplacian on actual C² germs. -/

noncomputable section

open Bundle Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

private local instance localBaseRank : NeZero (Module.finrank ℝ E4) := ⟨by simp⟩

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance localSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance localSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance localSpinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance localSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance localSpinorComplex : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
private local instance localSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private theorem directional_contMDiffAt {ψ : ∀ y, s.spinorCore.Fiber y} {x : M}
    (hψ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (e : ∀ y, TangentSpace I y)
    (he : ContMDiffAt I I.tangent 1 (fun y => (⟨y, e y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, S)) 1
      (fun y => TotalSpace.mk' S y (s.spinConnection ψ y (e y))) x := by
  have hD := s.spinConnection_contMDiff.contMDiffAt (m := 1) (n := 2) hψ (by norm_num)
  exact hD.clm_bundle_apply he

/-- The literal raw connection Laplacian is additive on original C² section germs. -/
theorem originalRawConnectionLaplacian_add
    (ψ φ : ∀ y, s.spinorCore.Fiber y) (x : M)
    (hψ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => TotalSpace.mk' S y (ψ y)) x)
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => TotalSpace.mk' S y (φ y)) x) :
    rawBundleConnLap s.metric s.spinConnection (fun y => ψ y + φ y) x =
      rawBundleConnLap s.metric s.spinConnection ψ x +
        rawBundleConnLap s.metric s.spinConnection φ x := by
  classical
  have hψD := hψ.mdifferentiableAt (by norm_num)
  have hφD := hφ.mdifferentiableAt (by norm_num)
  have hψN := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hψ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  have hφN := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  have hcov := s.spinConnection.isCovariantDerivativeOnUniv
  rw [rawBundleConnLap_def, rawBundleConnLap_def, rawBundleConnLap_def,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let e := smoothOrthoFrame s.metric x i
  have he : ContMDiffAt I I.tangent 1
      (fun y => (⟨y, e y⟩ : TangentBundle I M)) x :=
    ((smoothOrthoFrame_smooth s.metric x i) x).of_le (by simp)
  have hA := directional_contMDiffAt s hψ e he
  have hB := directional_contMDiffAt s hφ e he
  have hAD := hA.mdifferentiableAt (by simp)
  have hBD := hB.mdifferentiableAt (by simp)
  have hnear : ∀ᶠ y in 𝓝 x,
      s.spinConnection (fun z => ψ z + φ z) y (e y) =
        s.spinConnection ψ y (e y) + s.spinConnection φ y (e y) := by
    filter_upwards [hψN, hφN] with y hyψ hyφ
    exact congrArg (fun A => A (e y))
      (hcov.add (hyψ.mdifferentiableAt (by simp)) (hyφ.mdifferentiableAt (by simp)))
  have hright := (hA.add_section hB).mdifferentiableAt (by simp)
  have hleft := hright.congr_of_eventuallyEq
    (hnear.mono fun y hy => congrArg (TotalSpace.mk' S y) hy)
  have hout := hcov.congr_of_eventuallyEq hleft hright Filter.univ_mem hnear
  have houter := congrArg (fun A => A (e x)) (hout.trans (hcov.add hAD hBD))
  have hinner := congrArg (fun A => A (LeviCivita s.metric e x (e x)))
    (hcov.add hψD hφD)
  change s.spinConnection (fun y => ψ y + φ y) x (LeviCivita s.metric e x (e x)) =
    s.spinConnection ψ x (LeviCivita s.metric e x (e x)) +
      s.spinConnection φ x (LeviCivita s.metric e x (e x)) at hinner
  change s.spinConnection (fun y => s.spinConnection (fun z => ψ z + φ z) y (e y))
      x (e x) - s.spinConnection (fun y => ψ y + φ y) x
        (LeviCivita s.metric e x (e x)) = _
  rw [houter, hinner]
  simp only [add_apply]
  exact add_sub_add_comm _ _ _ _

/-- Every constant complex scalar commutes with the raw Laplacian on a C² germ. -/
theorem originalRawConnectionLaplacian_complex_smul
    (ψ : ∀ y, s.spinorCore.Fiber y) (x : M)
    (hψ : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
      (fun y => TotalSpace.mk' S y (ψ y)) x) (z : ℂ) :
    rawBundleConnLap s.metric s.spinConnection (fun y => z • ψ y) x =
      z • rawBundleConnLap s.metric s.spinConnection ψ x := by
  classical
  have hψD := hψ.mdifferentiableAt (by norm_num)
  have hψN := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hψ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  rw [rawBundleConnLap_def, rawBundleConnLap_def, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let e := smoothOrthoFrame s.metric x i
  have he : ContMDiffAt I I.tangent 1
      (fun y => (⟨y, e y⟩ : TangentBundle I M)) x :=
    ((smoothOrthoFrame_smooth s.metric x i) x).of_le (by simp)
  have hA := directional_contMDiffAt s hψ e he
  have hAD := hA.mdifferentiableAt (by simp)
  have hnear : ∀ᶠ y in 𝓝 x,
      s.spinConnection (fun w => z • ψ w) y (e y) =
        z • s.spinConnection ψ y (e y) := by
    filter_upwards [hψN] with y hy
    exact s.spinConnection_complex_smul y ψ (hy.mdifferentiableAt (by simp)) z (e y)
  have hrightC : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 1
      (fun y => TotalSpace.mk' S y (z • s.spinConnection ψ y (e y))) x := by
    rw [← contMDiffWithinAt_univ]
    exact ComplexSmoothSections.contMDiffWithinAt_complex_smul hA.contMDiffWithinAt z
  have hright := hrightC.mdifferentiableAt (by simp)
  have hleft := hright.congr_of_eventuallyEq
    (hnear.mono fun y hy => congrArg (TotalSpace.mk' S y) hy)
  have hout := s.spinConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hleft hright Filter.univ_mem hnear
  have houter := (congrArg (fun A => A (e x)) hout).trans
    (s.spinConnection_complex_smul x (fun y => s.spinConnection ψ y (e y)) hAD z (e x))
  have hinner := s.spinConnection_complex_smul x ψ hψD z
    (LeviCivita s.metric e x (e x))
  change s.spinConnection (fun y => s.spinConnection (fun w => z • ψ w) y (e y))
      x (e x) - s.spinConnection (fun y => z • ψ y) x
        (LeviCivita s.metric e x (e x)) = _
  rw [houter, hinner]
  exact (smul_sub z _ _).symm

end Smoothability.SpinSpinCCompatibility
