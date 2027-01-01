import Continuation.DiracBundleIntegral.All
import Continuation.DiracComplexCurvature.OriginalComplex
import Continuation.DiracPartialConnection.BundleOperations
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-! A nonzero original-spinor integral on a domain with variable radius. -/

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff Topology

private theorem consumer_radialIntegral_center
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (f : ℝ → F) (y : F) (h : f 0 = y) :
    radialIntegral k f 0 = ((k + 1 : ℕ) : ℝ)⁻¹ • y :=
  (radialIntegral_zero k f).trans (congrArg (fun a => ((k + 1 : ℕ) : ℝ)⁻¹ • a) h)

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)

private local instance consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorComplete (x : M) : CompleteSpace (s.spinorCore.Fiber x) :=
  inferInstanceAs (CompleteSpace S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

example (k : ℕ) (r : M → ℝ) (hr : Continuous r) (hrpos : ∀ x, 0 < r x) :
    let D : Set (M × ℝ) := {q | ‖q.2‖ < r q.1}
    let A (q : M × ℝ) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1 :=
      ContinuousLinearMap.id ℂ (s.spinorCore.Fiber q.1) +
        q.2 • s.complexSpinCurvatureEndomorphism q.1
    let B (q : M × ℝ) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1 :=
      radialIntegral k (fun t => A (q.1, t)) q.2
    IsOpen D ∧ (∀ x, (x, (0 : ℝ)) ∈ D) ∧
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × ℝ =>
          (⟨z.1.proj, B (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ D} ∧
      (∀ x, B (x, 0) = ((k + 1 : ℕ) : ℝ)⁻¹ •
        ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) ∧
      ∀ x (v : s.spinorCore.Fiber x), v ≠ 0 → B (x, 0) v ≠ 0 := by
  dsimp only
  let D : Set (M × ℝ) := {q | ‖q.2‖ < r q.1}
  let A (q : M × ℝ) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1 :=
    ContinuousLinearMap.id ℂ (s.spinorCore.Fiber q.1) +
      q.2 • s.complexSpinCurvatureEndomorphism q.1
  have hD : IsOpen D := isOpen_lt continuous_snd.norm (hr.comp continuous_fst)
  have hstar : ∀ q ∈ D, ∀ a ∈ Icc (0 : ℝ) 1, (q.1, a • q.2) ∈ D := by
    intro q hq a ha
    change ‖q.2‖ < r q.1 at hq
    change ‖a • q.2‖ < r q.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
    calc
      a * ‖q.2‖ ≤ 1 * ‖q.2‖ := mul_le_mul_of_nonneg_right ha.2 (norm_nonneg q.2)
      _ < r q.1 := by simpa only [one_mul] using hq
  have hA : ContMDiff ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × ℝ =>
        (⟨z.1.proj, A (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber)) := by
    have hK : ContMDiff ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × ℝ =>
          (⟨z.1.proj, s.complexSpinCurvatureEndomorphism z.1.proj z.1.2⟩ :
            TotalSpace S s.spinorCore.Fiber)) :=
      s.contMDiff_complexSpinCurvatureEndomorphism_apply.comp contMDiff_fst
    have hscale : ContMDiff ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × ℝ =>
          (⟨z.1.proj, z.2 • s.complexSpinCurvatureEndomorphism z.1.proj z.1.2⟩ :
            TotalSpace S s.spinorCore.Fiber)) :=
      contMDiff_snd.smul_totalSpace hK
    have hadd := ContMDiff.add_bundle
      (b := fun z : TotalSpace S s.spinorCore.Fiber × ℝ => z.1.proj)
      (s := fun z => z.1.2)
      (t := fun z => z.2 • s.complexSpinCurvatureEndomorphism z.1.proj z.1.2)
      (contMDiff_fst (N := ℝ) (J := 𝓘(ℝ, ℝ))) hscale
    simpa only [A, add_apply, smul_apply, ContinuousLinearMap.id_apply]
      using! hadd
  have hAzero (x : M) : A (x, 0) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x) := by
    dsimp only [A]
    simpa only using! (show ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x) +
      (0 : ℝ) • s.complexSpinCurvatureEndomorphism x =
        ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x) from by
          rw [zero_smul ℝ (s.complexSpinCurvatureEndomorphism x), add_zero])
  have hzero (x : M) :
      radialIntegral k (fun t => A (x, t)) 0 = ((k + 1 : ℕ) : ℝ)⁻¹ •
        ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x) := by
    simpa only using! consumer_radialIntegral_center k (fun t : ℝ => A (x, t))
      (ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) (hAzero x)
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · intro x
    change ‖(0 : ℝ)‖ < r x
    simpa only [norm_zero] using hrpos x
  · simpa only [A, D] using!
      contMDiffOn_originalSpinorRadialIntegral s k hD hstar A hA.contMDiffOn
  · intro x
    simpa only [A] using! hzero x
  · intro x v hv
    have hp : (radialIntegral k (fun t : ℝ => A (x, t)) 0 :
        s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x) v =
          ((k + 1 : ℕ) : ℝ)⁻¹ • v := by
      simpa only [smul_apply, ContinuousLinearMap.id_apply] using!
        congrArg (fun T : s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x => T v) (hzero x)
    have hn : (radialIntegral k (fun t : ℝ => A (x, t)) 0 :
        s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x) v ≠ 0 := by
      rw [hp]
      exact smul_ne_zero (inv_ne_zero (by positivity)) hv
    simpa only [A] using! hn

end Smoothability.SpinSpinCCompatibility
