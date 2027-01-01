import Continuation.DiracResidualBounds.ScalarIteration

/-! Locality of every finite power of the original spinor heat operator. -/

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

/-- On an open set, every finite heat-operator power depends only on the original
smooth section germ. Regularity of the second section follows from its local equality. -/
theorem originalHeatOperator_iterate_congr_of_eqOn
    {U : Set M} (hU : IsOpen U) {ψ φ : ∀ x, s.spinorCore.Fiber x}
    (hψ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (ψ x)) U)
    (hψφ : ∀ x ∈ U, ψ x = φ x) (j : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun σ x => rawBundleConnLap s.metric s.spinConnection σ x -
      s.spinCurvatureEndomorphism x (σ x)
    ((L^[j]) ψ) q = ((L^[j]) φ) q := by
  let L := fun σ x => rawBundleConnLap s.metric s.spinConnection σ x -
    s.spinCurvatureEndomorphism x (σ x)
  have hLs := contMDiffOn_iterate_originalHeatOperator s hU hψ
  change ((L^[j]) ψ) q = ((L^[j]) φ) q
  induction j generalizing q with
  | zero => exact hψφ q hq
  | succ j ih =>
    have heq : ∀ᶠ x in 𝓝 q, ((L^[j]) ψ) x = ((L^[j]) φ) x := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact ih hx
    have hraw := originalRawConnectionLaplacian_congr_of_eventuallyEq s _ _ q
      (((hLs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    simpa only [Function.iterate_succ_apply', L] using! congrArg₂
      (fun a b : s.spinorCore.Fiber q => a - s.spinCurvatureEndomorphism q b) hraw (ih hq)

end Smoothability.SpinSpinCCompatibility
