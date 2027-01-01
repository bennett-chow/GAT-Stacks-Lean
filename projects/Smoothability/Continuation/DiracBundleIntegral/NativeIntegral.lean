import Continuation.DiracBundleIntegral.BundleRadial
import Continuation.DiracBundleIntegral.LinearMapRadial
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism

/-! Jointly smooth radial integration of original spinor endomorphisms. -/

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance integralSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance integralSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance integralSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance integralSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance integralSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance integralSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance integralSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance integralSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrate the actual complex-linear endomorphism family in each original initial fiber.
The genuine action remains jointly smooth on the same open radial domain. -/
theorem contMDiffOn_originalSpinorRadialIntegral
    (k : ℕ) {D : Set (M × E)} (hD : IsOpen D)
    (hstar : ∀ q ∈ D, ∀ r ∈ Icc (0 : ℝ) 1, (q.1, r • q.2) ∈ D)
    (A : ∀ q : M × E, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1)
    (hA : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × E =>
        (⟨z.1.proj, A (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ D}) :
    ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × E =>
        (⟨z.1.proj, (radialIntegral k (fun v => A (z.1.proj, v)) z.2 :
          s.spinorCore.Fiber z.1.proj →L[ℂ] s.spinorCore.Fiber z.1.proj) z.1.2⟩ :
          TotalSpace S s.spinorCore.Fiber)) {z | (z.1.proj, z.2) ∈ D} := by
  let U : Set (TotalSpace S s.spinorCore.Fiber × E) := {z | (z.1.proj, z.2) ∈ D}
  have hU : IsOpen U := hD.preimage
    (((FiberBundle.continuous_proj S s.spinorCore.Fiber).comp continuous_fst).prodMk
      continuous_snd)
  have hUstar : ∀ z ∈ U, ∀ r ∈ Icc (0 : ℝ) 1, (z.1, r • z.2) ∈ U :=
    fun z hz r hr => hstar (z.1.proj, z.2) hz r hr
  have hi (q : M × E) (hq : q ∈ D) :
      IntervalIntegrable (ε := s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1)
        (fun r : ℝ => (r ^ k • A (q.1, r • q.2) :
        s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1)) volume 0 1 := by
    have hc : ContinuousOn (Y := s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1)
        (fun r : ℝ => (A (q.1, r • q.2) :
        s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.1)) (Icc (0 : ℝ) 1) := by
      apply continuousOn_clm_apply.mpr
      intro v
      have harg : Continuous (fun r : ℝ =>
          ((⟨q.1, v⟩ : TotalSpace S s.spinorCore.Fiber), r • q.2)) := by fun_prop
      have ht : ContinuousOn
          (fun r : ℝ => (⟨q.1, A (q.1, r • q.2) v⟩ : TotalSpace S s.spinorCore.Fiber))
          (Icc (0 : ℝ) 1) :=
        hA.continuousOn.comp harg.continuousOn (fun r hr => hstar q hq r hr)
      intro r hr
      exact (FiberBundle.totalSpaceMk_isInducing S s.spinorCore.Fiber q.1).tendsto_nhds_iff.mpr
        (ht r hr)
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le zero_le_one] using! (continuousOn_id.pow k).smul hc
  have hint := contMDiffOn_radialIntegral_bundle
    (IP := I.prod 𝓘(ℝ, S)) (IB := I) (V := s.spinorCore.Fiber) (⊤ : ℕ∞) k hU hUstar
    (b := TotalSpace.proj) (f := fun p v => A (p.proj, v) p.2) hA
  apply hint.congr
  intro z hz
  apply congrArg (TotalSpace.mk' S z.1.proj)
  exact radialIntegral_clm_apply k (fun v => A (z.1.proj, v)) z.2
    (hi (z.1.proj, z.2) hz) z.1.2

end Smoothability.SpinSpinCCompatibility
