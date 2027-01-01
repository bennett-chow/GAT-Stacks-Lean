/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import RicciFlow.Analysis.Parabolic.PotentialEvolution

/-!
# Finite-regularity comparison with supplied kernel evolution

Joint continuity on the closed slab, C2 spatial slices, and interior time
 derivatives suffice. No kernel existence or all-order regularity is inferred.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
omit [T2Space M] in
/-- A finite-regularity heat subsolution lies below any supplied heat solution
whose initial value dominates it. All differentiability assumptions are interior. -/
theorem heat_subsolution_le_solution
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ} {u v : ℝ → M → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc s t ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc s t ×ˢ univ))
    (hu2 : ∀ r ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (u r))
    (hv2 : ∀ r ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (v r))
    (hud : ∀ r ∈ Ioo s t, ∀ y, DifferentiableAt ℝ (fun q => u q y) r)
    (hvd : ∀ r ∈ Ioo s t, ∀ y, HasDerivAt (fun q => v q y)
      (sliceLaplacian g r (v r) y) r)
    (hsub : ∀ r ∈ Ioo s t, ∀ y,
      deriv (fun q => u q y) r ≤ sliceLaplacian g r (u r) y)
    (hinit : ∀ y, u s y ≤ v s y) :
    ∀ r ∈ Icc s t, ∀ y, u r y ≤ v r y := by
  let G : MetricConnectionFamily (I := I) (M := M) ℝ :=
    { metric := g
      connection := fun r => LeviCivita (g r)
      metricCompatible := fun r => leviCivitaConnectionOfMetric_isMetricCompatible (g r) }
  apply Parabolic.compact_potential_le G s t 0 (fun _ _ => 0) u v hu hv hu2 hv2 hud
    (fun r hr y => (hvd r hr y).differentiableAt) (fun _ _ _ => by norm_num)
  · intro r hr y
    change deriv (fun q => u q y) r - sliceLaplacian g r (u r) y + 0 * u r y ≤
      deriv (fun q => v q y) r - sliceLaplacian g r (v r) y + 0 * v r y
    rw [(hvd r hr y).deriv]
    linarith [hsub r hr y]
  · exact hinit

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Negation preserves the exact classical heat-solution class. -/
theorem IsHeatSolution.neg
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ} {φ : M → ℝ} {u : ℝ → M → ℝ}
    (hu : IsHeatSolution g s t φ u) :
    IsHeatSolution g s t (fun y => -φ y) (fun r y => -u r y) := by
  refine ⟨hu.continuous.neg, fun r hr => (hu.spatialC2 r hr).neg, ?_, fun y => by rw [hu.initial]⟩
  intro r hr y
  have hl := laplacian_const_smul (LeviCivita (g r)) (g r) (-1) (x := y)
    (fun z => (hu.spatialC2 r hr).mdifferentiableAt (by norm_num))
    ((gradientFun_contMDiffAt_one (g r)
      (hu.spatialC2 r hr).contMDiffAt).mdifferentiableAt one_ne_zero)
  have he : sliceLaplacian g r (fun z => -u r z) y = -sliceLaplacian g r (u r) y := by
    have hn : (-1 : ℝ) • u r = (fun z => -u r z) := by
      funext z
      simp
    rw [hn] at hl
    simpa only [sliceLaplacian,neg_one_mul] using hl
  rw [he]
  exact (hu.equation r hr y).neg

/-- Canonical heat evolution dominates a classical subsolution from any
continuous majorant of its initial data. No smoothness of the initial data is added. -/
theorem subsolution_le_kernelEvolution_of_C2
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s t ×ˢ univ))
    (hu2 : ∀ r ∈ Ioo s t, ContMDiff I 𝓘(ℝ, ℝ) 2 (u r))
    (hud : ∀ r ∈ Ioo s t, ∀ y, DifferentiableAt ℝ (fun q => u q y) r)
    (hsub : ∀ r ∈ Ioo s t, ∀ y,
      deriv (fun q => u q y) r ≤ sliceLaplacian g r (u r) y)
    (φ : M → ℝ) (hφ : Continuous φ) (hinit : ∀ y, u s y ≤ φ y) :
    ∀ r ∈ Icc s t, ∀ y, u r y ≤ kernelEvolution g K s φ r y := by
  have hv := hK.solvesContinuousData s ⟨has,hst.trans_le htb⟩ φ hφ
  apply heat_subsolution_le_solution hu
    (hv.continuous.mono (fun z hz => ⟨⟨hz.1.1,hz.1.2.trans htb⟩,hz.2⟩)) hu2
    (fun r hr => hv.spatialC2 r ⟨hr.1,hr.2.trans_le htb⟩) hud
    (fun r hr y => hv.equation r ⟨hr.1,hr.2.trans_le htb⟩ y) hsub
  simpa only [kernelEvolution_self] using hinit

/-- Absolute-value comparison for a signed finite-regularity solution. -/
theorem IsHeatSolution.abs_le_kernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {u : ℝ → M → ℝ} {φ : M → ℝ} (hu : IsHeatSolution g s t φ u)
    (ψ : M → ℝ) (hψ : Continuous ψ) (hinit : ∀ y, |φ y| ≤ ψ y) :
    ∀ r ∈ Icc s t, ∀ y, |u r y| ≤ kernelEvolution g K s ψ r y := by
  have upper := subsolution_le_kernelEvolution_of_C2 hK has hst htb u
    hu.continuous hu.spatialC2 (fun r hr y => (hu.equation r hr y).differentiableAt)
    (fun r hr y => (hu.equation r hr y).deriv.le) ψ hψ
    (fun y => by rw [hu.initial]; exact (le_abs_self _).trans (hinit y))
  have lower := subsolution_le_kernelEvolution_of_C2 hK has hst htb (fun r y => -u r y)
    hu.neg.continuous hu.neg.spatialC2 (fun r hr y => (hu.neg.equation r hr y).differentiableAt)
    (fun r hr y => (hu.neg.equation r hr y).deriv.le) ψ hψ
    (fun y => by rw [hu.initial]; exact (neg_le_abs _).trans (hinit y))
  intro r hr y
  exact abs_le.mpr ⟨by linarith [lower r hr y],upper r hr y⟩
end RicciFlow.Analysis.Heat.Evolving
