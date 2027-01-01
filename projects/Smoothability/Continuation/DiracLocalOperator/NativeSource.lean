import Continuation.DiracLocalOperator.LocalLinearity
import Continuation.DiracPartialConnection.PartialLaplacian
import Continuation.DiracComplexCurvature.OriginalComplex

/-! The original local heat source as a smooth family of complex linear fiber maps. -/

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance sourceSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance sourceSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance sourceSpinorComplexSMul (x : M) :
    ContinuousSMul ℂ (s.spinorCore.Fiber x) := inferInstanceAs (ContinuousSMul ℂ S)
private local instance sourceSpinorT2 (x : M) : T2Space (s.spinorCore.Fiber x) :=
  inferInstanceAs (T2Space S)
private local instance sourceSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance sourceSpinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance sourceSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance sourceSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- Applying the literal raw-minus-curvature operator in the second variable gives a
complex linear fiber map on the same open domain. Its genuine total-space action is smooth.
The family is extended by zero outside the domain, without asserting smoothness there. -/
theorem exists_originalLocalHeatSource
    {W : Set (M × M)} (hW : IsOpen W)
    (A : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hA : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, A (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W}) :
    ∃ F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
        F q v = rawBundleConnLap s.metric s.spinConnection (fun y => A (q.1, y) v) q.2 -
          s.spinCurvatureEndomorphism q.2 (A q v)) ∧
      (∀ q ∉ W, F q = 0) ∧
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, F (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W} := by
  classical
  let U : Set (TotalSpace S s.spinorCore.Fiber × M) := {z | (z.1.proj, z.2) ∈ W}
  have hU : IsOpen U := hW.preimage
    (((FiberBundle.continuous_proj S s.spinorCore.Fiber).comp continuous_fst).prodMk
      continuous_snd)
  let f (q : M × M) (v : s.spinorCore.Fiber q.1) :=
    rawBundleConnLap s.metric s.spinConnection (fun y => A (q.1, y) v) q.2 -
      s.spinCurvatureEndomorphism q.2 (A q v)
  have hC2 (q : M × M) (hq : q ∈ W) (v : s.spinorCore.Fiber q.1) :
      ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
        (fun y => (⟨y, A (q.1, y) v⟩ : TotalSpace S s.spinorCore.Fiber)) q.2 := by
    have hp : ((⟨q.1, v⟩ : TotalSpace S s.spinorCore.Fiber), q.2) ∈ U := hq
    have h := (hA.contMDiffAt (hU.mem_nhds hp)).comp q.2
      (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h.of_le (by simp)
  let L (q : M × M) (hq : q ∈ W) : s.spinorCore.Fiber q.1 →ₗ[ℂ] s.spinorCore.Fiber q.2 :=
    { toFun := f q
      map_add' := by
        intro v w
        dsimp only [f]
        simp only [map_add]
        rw [originalRawConnectionLaplacian_add s _ _ q.2 (hC2 q hq v) (hC2 q hq w)]
        exact add_sub_add_comm _ _ _ _
      map_smul' := by
        intro z v
        change f q (z • v) = z • f q v
        dsimp only [f]
        simp only [map_smul]
        rw [originalRawConnectionLaplacian_complex_smul s _ q.2 (hC2 q hq v),
          s.spinCurvatureEndomorphism_complex_smul]
        exact (smul_sub z _ _).symm }
  let F (q : M × M) : s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2 :=
    if hq : q ∈ W then (L q hq).toContinuousLinearMap else 0
  have hF (q : M × M) (hq : q ∈ W) (v : s.spinorCore.Fiber q.1) : F q v = f q v := by
    simp only [F, dite_eq_left hq]
    rfl
  refine ⟨F, hF, ?_, ?_⟩
  · intro q hq
    simp only [F, dite_eq_right hq]
  · have hraw := contMDiffOn_originalRawConnectionLaplacian_partial
      (IP := I.prod 𝓘(ℝ, S)) s hU
      (ψ := fun b : TotalSpace S s.spinorCore.Fiber => fun y => A (b.proj, y) b.2) hA
    have hK : ContMDiff ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, s.spinCurvatureEndomorphism z.2⟩ : TotalSpace (S →L[ℝ] S)
            (fun y => s.spinorCore.Fiber y →L[ℝ] s.spinorCore.Fiber y))) :=
      s.contMDiff_spinCurvatureEndomorphism.comp contMDiff_snd
    have hcurv : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          TotalSpace.mk' S z.2 (s.spinCurvatureEndomorphism z.2 (A (z.1.proj, z.2) z.1.2)))
            U := hK.contMDiffOn.clm_bundle_apply hA
    intro q hq
    have hneg : ContMDiffWithinAt ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M => TotalSpace.mk' S z.2
          (-s.spinCurvatureEndomorphism z.2 (A (z.1.proj, z.2) z.1.2))) U q := by
      have hh : ContMDiffWithinAt ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z : TotalSpace S s.spinorCore.Fiber × M => TotalSpace.mk' S z.2
            ((-1 : ℝ) • s.spinCurvatureEndomorphism z.2 (A (z.1.proj, z.2) z.1.2))) U q :=
        (contMDiffWithinAt_const (c := (-1 : ℝ))).smul_totalSpace (hcurv q hq)
      simpa only [neg_one_smul] using hh
    have hplus := ContMDiffWithinAt.add_bundle (b := Prod.snd)
      (s := fun z : TotalSpace S s.spinorCore.Fiber × M =>
        rawBundleConnLap s.metric s.spinConnection (fun y => A (z.1.proj, y) z.1.2) z.2)
      (t := fun z : TotalSpace S s.spinorCore.Fiber × M =>
        -s.spinCurvatureEndomorphism z.2 (A (z.1.proj, z.2) z.1.2)) (hraw q hq) hneg
    have hf : ContMDiffWithinAt ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          TotalSpace.mk' S z.2 (f (z.1.proj, z.2) z.1.2)) U q := by
      simpa only [f, sub_eq_add_neg] using hplus
    exact hf.congr (fun z hz => congrArg (TotalSpace.mk' S z.2)
      (hF (z.1.proj, z.2) hz z.1.2))
        (congrArg (TotalSpace.mk' S q.2) (hF (q.1.proj, q.2) hq q.1.2))

end Smoothability.SpinSpinCCompatibility
