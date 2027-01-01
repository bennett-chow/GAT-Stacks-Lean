import Continuation.DiracPartialConnection.All
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism

/-! Arbitrary local iterates of the actual raw-minus-curvature operator. -/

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

private local instance consumerSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance consumerSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

example {U : Set (P × M)} (hU : IsOpen U) {ψ : P → ∀ y, s.spinorCore.Fiber y}
    (hψ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun q => TotalSpace.mk' S q.2 (ψ q.1 q.2)) U) :
    let L : (∀ y, s.spinorCore.Fiber y) → ∀ y, s.spinorCore.Fiber y :=
      fun τ y => rawBundleConnLap s.metric s.spinConnection τ y -
        s.spinCurvatureEndomorphism y (τ y)
    ∀ n : ℕ, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun q => TotalSpace.mk' S q.2 ((L^[n]) (ψ q.1) q.2)) U := by
  dsimp only
  let L : (∀ y, s.spinorCore.Fiber y) → ∀ y, s.spinorCore.Fiber y :=
    fun τ y => rawBundleConnLap s.metric s.spinConnection τ y -
      s.spinCurvatureEndomorphism y (τ y)
  have hL {τ : P → ∀ y, s.spinorCore.Fiber y}
      (hτ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun q => TotalSpace.mk' S q.2 (τ q.1 q.2)) U) :
      ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun q => TotalSpace.mk' S q.2 (L (τ q.1) q.2)) U := by
    have hraw := contMDiffOn_originalRawConnectionLaplacian_partial s hU hτ
    have hK : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
        (fun q : P × M => (⟨q.2, s.spinCurvatureEndomorphism q.2⟩ :
          TotalSpace (S →L[ℝ] S)
            (fun y => s.spinorCore.Fiber y →L[ℝ] s.spinorCore.Fiber y))) :=
      s.contMDiff_spinCurvatureEndomorphism.comp contMDiff_snd
    have hcurv : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun q => TotalSpace.mk' S q.2 (s.spinCurvatureEndomorphism q.2 (τ q.1 q.2))) U :=
      hK.contMDiffOn.clm_bundle_apply hτ
    intro q hq
    have hneg : ContMDiffWithinAt (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z => TotalSpace.mk' S z.2 (-s.spinCurvatureEndomorphism z.2 (τ z.1 z.2)))
          U q := by
      have hh : ContMDiffWithinAt (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
          (fun z => TotalSpace.mk' S z.2
            ((-1 : ℝ) • s.spinCurvatureEndomorphism z.2 (τ z.1 z.2))) U q :=
        (contMDiffWithinAt_const (c := (-1 : ℝ))).smul_totalSpace (hcurv q hq)
      simpa only [neg_one_smul] using hh
    have hplus := ContMDiffWithinAt.add_bundle (b := Prod.snd)
      (s := fun z : P × M => rawBundleConnLap s.metric s.spinConnection (τ z.1) z.2)
      (t := fun z : P × M => -s.spinCurvatureEndomorphism z.2 (τ z.1 z.2))
      (hraw q hq) hneg
    change ContMDiffWithinAt (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2
        (rawBundleConnLap s.metric s.spinConnection (τ z.1) z.2 -
          s.spinCurvatureEndomorphism z.2 (τ z.1 z.2))) U q
    simpa only [sub_eq_add_neg] using hplus
  change ∀ n : ℕ, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
    (fun q => TotalSpace.mk' S q.2 ((L^[n]) (ψ q.1) q.2)) U
  intro n
  induction n with
  | zero => exact hψ
  | succ n ih =>
      have hn := hL (τ := fun p => (L^[n]) (ψ p)) ih
      simpa only [Function.iterate_succ_apply'] using hn

end Smoothability.SpinSpinCCompatibility
