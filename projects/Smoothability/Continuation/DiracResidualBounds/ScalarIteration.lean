import Continuation.DiracGaussianIteration.All
import Continuation.DiracLocalOperator.Locality

/-! Constant scalar multiplication through every local original heat-operator power. -/

noncomputable section

open Bundle Set Filter
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance gaussianSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance gaussianSpinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance gaussianSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance gaussianSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance gaussianSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private theorem generator_smooth_on
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (σ y)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (rawBundleConnLap (F := S) (V := s.spinorCore.Fiber)
        s.metric s.spinConnection σ x -
        s.spinCurvatureEndomorphism x (σ x))) U := by
  have hσP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : ℝ × M => TotalSpace.mk' S z.2 (σ z.2)) (univ ×ˢ U) :=
    hσ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have h := contMDiffOn_originalRawConnectionLaplacian_partial (IP := 𝓘(ℝ, ℝ)) s
    (isOpen_univ.prod hU) (ψ := fun _ => σ) hσP
  have hraw : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (rawBundleConnLap s.metric s.spinConnection σ x)) U :=
    h.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_id)
      (fun _ hx => ⟨mem_univ _, hx⟩)
  have hpot := s.contMDiff_spinCurvatureEndomorphism.contMDiffOn.clm_bundle_apply hσ
  have hneg := (contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hpot
  simpa only [neg_one_smul, sub_eq_add_neg] using hraw.add_bundle hneg

/-- The actual heat operator preserves smoothness under each finite local iterate. -/
theorem contMDiffOn_iterate_originalHeatOperator
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (σ x)) U) (j : ℕ) :
    let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
      s.spinCurvatureEndomorphism x (ψ x)
    ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x ((L^[j]) σ x)) U := by
  dsimp only
  induction j with
  | zero => exact hσ
  | succ j ih =>
    simpa only [Function.iterate_succ_apply'] using! generator_smooth_on s hU ih

/-- Constant real scalar multiplication commutes with every finite power of the original
heat operator on a smooth section germ. No smoothness outside the open domain is needed. -/
theorem originalHeatOperator_iterate_const_smul
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (σ x)) U)
    (c : ℝ) (j : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
      s.spinCurvatureEndomorphism x (ψ x)
    ((L^[j]) (fun x => c • σ x)) q = c • ((L^[j]) σ) q := by
  let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
    s.spinCurvatureEndomorphism x (ψ x)
  have hcs : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (c • σ x)) U := contMDiffOn_const.smul_totalSpace hσ
  have hLs := contMDiffOn_iterate_originalHeatOperator s hU hσ
  have hLcs := contMDiffOn_iterate_originalHeatOperator s hU hcs
  change ((L^[j]) (fun x => c • σ x)) q = c • ((L^[j]) σ) q
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    have heq : ∀ᶠ x in 𝓝 q, ((L^[j]) (fun y => c • σ y)) x = c • ((L^[j]) σ) x := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact ih hx
    have hraw := originalRawConnectionLaplacian_congr_of_eventuallyEq s _ _ q
      (((hLcs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    have hLc : L ((L^[j]) (fun x => c • σ x)) q =
        L (fun x => c • ((L^[j]) σ) x) q := by
      simpa only [L] using! congrArg₂
        (fun a b : s.spinorCore.Fiber q => a - s.spinCurvatureEndomorphism q b) hraw (ih hq)
    have hsc : L (fun x => c • ((L^[j]) σ) x) q = c • L ((L^[j]) σ) q := by
      have hcst := rawBundleConnLap_const_smul_at s.metric s.spinConnection
        s.spinConnection_contMDiff
        (((hLs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) c
      simpa only [L, Pi.smul_apply, map_smul, smul_sub] using! congrArg
        (fun v => v - c • s.spinCurvatureEndomorphism q (((L^[j]) σ) q)) hcst
    simpa only [Function.iterate_succ_apply'] using hLc.trans hsc

end Smoothability.SpinSpinCCompatibility
