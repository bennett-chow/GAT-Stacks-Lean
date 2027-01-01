import Continuation.DiracResidualBounds.Locality

/-! Support locality for the original spinor heat residual and its iterates. -/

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

/-- Every finite original heat-operator power vanishes where the supplied section
vanishes on an open neighborhood. No regularity away from that neighborhood is required. -/
theorem originalHeatOperator_iterate_eq_zero_of_eqOn_zero
    {U : Set M} (hU : IsOpen U) {ψ : ∀ x, s.spinorCore.Fiber x}
    (hψ : ∀ x ∈ U, ψ x = 0) (j : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun σ x => rawBundleConnLap s.metric s.spinConnection σ x -
      s.spinCurvatureEndomorphism x (σ x)
    ((L^[j]) ψ) q = 0 := by
  have hzero : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (0 : s.spinorCore.Fiber x)) U :=
    (contMDiff_zeroSection ℝ s.spinorCore.Fiber).contMDiffOn
  have hlocal := originalHeatOperator_iterate_congr_of_eqOn s hU hzero
    (fun x hx => (hψ x hx).symm) j hq
  have hscale := originalHeatOperator_iterate_const_smul s hU hzero 0 j hq
  have hz := hscale
  simp only [zero_smul] at hz
  exact hlocal.symm.trans hz

/-- The literal residual of a spatially cut-off family, and all its finite original
heat-operator powers, vanish outside the closed support of the cutoff. -/
theorem iterate_originalHeatResidual_eq_zero_of_notMem_tsupport
    (η : M → ℝ) (Q : ℝ → ∀ x, s.spinorCore.Fiber x) (t : ℝ) (j : ℕ)
    {q : M} (hq : q ∉ tsupport η) :
    let L := fun σ x => rawBundleConnLap s.metric s.spinConnection σ x -
      s.spinCurvatureEndomorphism x (σ x)
    let R := fun x => deriv (fun u => η x • Q u x) t - L (fun y => η y • Q t y) x
    ((L^[j]) R) q = 0 := by
  let L := fun σ x => rawBundleConnLap s.metric s.spinConnection σ x -
    s.spinCurvatureEndomorphism x (σ x)
  let U := (tsupport η)ᶜ
  have hU : IsOpen U := (isClosed_tsupport η).isOpen_compl
  have hzero (x : M) (hx : x ∈ U) : η x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hQ : ∀ x ∈ U, η x • Q t x = 0 := by
    intro x hx
    rw [hzero x hx, zero_smul]
  have hL : ∀ x ∈ U, L (fun y => η y • Q t y) x = 0 := by
    intro x hx
    simpa only [Function.iterate_one] using!
      originalHeatOperator_iterate_eq_zero_of_eqOn_zero s hU hQ 1 hx
  apply originalHeatOperator_iterate_eq_zero_of_eqOn_zero s hU (j := j) (q := q) ?_ hq
  intro x hx
  change deriv (fun u => η x • Q u x) t - L (fun y => η y • Q t y) x = 0
  simp only [hzero x hx, zero_smul, deriv_const, hL x hx, sub_self]

end Smoothability.SpinSpinCCompatibility
