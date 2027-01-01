/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNegativeGradientCharacteristicDerivative
import RicciFlow.Geometry.RicciFlowConjugateHeat

/-! # Heat transport on a physical soliton trajectory in forward time and backward age -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

omit [T2Space M] in
/-- A forward heat solution observed along a negative potential-gradient trajectory
has its Laplacian diminished by the spatial derivative in the positive gradient direction. -/
theorem forward_heat_derivative_on_physical_soliton_trajectory
    (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) {c d : ℝ} (cd : c ≤ d)
    {u : ℝ → M → ℝ} (heat : IsHeatOn (RealTimeInterval.closed c d cd) (leviCivitaFamily g) u)
    (f : M → ℝ) (γ : ℝ → M) {t : ℝ} (ht : t ∈ Ioo c d)
    (vel : HasMFDerivAt 𝓘(ℝ) (𝓡 n) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g t) f (γ t)))) :
    HasDerivAt (fun s => u s (γ s))
      (sliceLaplacian g t (u t) (γ t) -
        (g t).inner (γ t) (gradientFun (g t) (u t) (γ t)) (gradientFun (g t) f (γ t))) t := by
  have sm := heat.jointSmooth.contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t,γ t) ∈ Ioo c d ×ˢ univ from ⟨ht,mem_univ _⟩))
  have along := closedChart_derivative_along_soliton_characteristic (g t) f u γ
    (sm.mdifferentiableAt (by simp)) vel
  have rate := (heat.equation t ht (γ t)).deriv
  simp only [zero_mul,add_zero,laplacianAt_leviCivitaFamily] at rate
  rwa [rate] at along

/-- In backward age the same physical trajectory contributes positive gradient drift
to the time derivative of the conjugate density and scalar curvature contributes
with a minus sign. The Ricci-flow and classical conjugate equations are taken on
the actual chart slab. -/
theorem conjugate_heat_age_derivative_on_physical_soliton_trajectory
    (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) {c d : ℝ} {J : Set ℝ}
    (flow : IsRicciFlowOn g J) (inside : Ioo c d ⊆ J) {v : ℝ → M → ℝ}
    (heat : IsConjugateHeatOn g c d v) (f : M → ℝ) (γ : ℝ → M)
    {a : ℝ} (ht : -a ∈ Ioo c d)
    (vel : HasMFDerivAt 𝓘(ℝ) (𝓡 n) γ (-a)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g (-a)) f (γ (-a))))) :
    let t := -a
    let x := γ t
    HasDerivAt (fun s => v (-s) (γ (-s)))
      (sliceLaplacian g t (v t) x - metricScalarAt (g t) x * v t x +
        (g t).inner x (gradientFun (g t) (v t) x) (gradientFun (g t) f x)) a := by
  intro t x
  have sm := heat.jointSmooth.contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (t,x) ∈ Ioo c d ×ˢ univ from ⟨ht,mem_univ _⟩))
  have along := closedChart_derivative_along_soliton_characteristic (g t) f v γ
    (sm.mdifferentiableAt (by simp)) vel
  have rate := (((flow.isConjugateHeatOn_iff inside).mp heat).2.2.2 t ht x).deriv
  rw [rate] at along
  have clock : HasDerivAt (fun s : ℝ => -s) (-1) a := (hasDerivAt_id a).neg
  have age := along.comp a clock
  apply age.congr_deriv
  dsimp only [x]
  ring

end RicciFlow.VolumeDichotomy
