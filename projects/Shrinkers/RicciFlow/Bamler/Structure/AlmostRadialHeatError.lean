/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialHeatResidual
import RicciFlow.Analysis.Heat.Evolving.HeatResidualDrift

/-! # The unshifted heat error of the canonical radial function -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Calculus RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Removing the actual dimensional drift gives the heat error needed
for the appended splitting coordinate, with no supplied error budget. -/
theorem almostRadialPotential_heat_error_le_splitting_errors
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T U s d r : ℝ} {p z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hdU : d < U)
    (hTb : T ≤ b) (hUb : U ≤ b) (hcarrier : Icc s d ⊆ J.carrier)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc s d ×ˢ univ)) :
    let g := S.base.metric
    let q := almostRadialPotential g K T r p y
    let ν := fun t => conjugateKernelMeasure g K U z t
    let Hq := fun t x => normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
        (differential1FormFun (I := I) (y j t) x).product
          (differential1FormFun (I := I) (y j t) x)))
    let G := fun t x => ∑ i : Fin k, ∑ j : Fin k,
      |(g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
    let D := fun t x => |deriv (fun v => q v x) t|
    let B := fun t x => |derivWithin (fun v => q v x) (Icc s d) t -
      laplacian (LeviCivita (g t)) (g t) (q t) x|
    let A := fun F => ∫ t in s..d, ∫ x, F t x ∂ν t
    IntegrableOn (fun t => ∫ x, B t x ∂ν t) (Icc s d) ∧
      A B ≤ A D + Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt (d - s) *
        Real.sqrt (A Hq) + 2 * Real.sqrt (k : ℝ) * Real.sqrt (d - s) * Real.sqrt (A G) +
        |2 * ((Module.finrank ℝ E : ℝ) - (k : ℝ))| * (d - s) := by
  have htimeT : Icc s d ⊆ Ico a T := fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have hq := almostRadialPotential_contMDiffOn hK hTb htimeT hy r p
  have hd := heat_residual_l1_le_drift_residual hK hg has hsd hdU hUb z
    (almostRadialPotential S.base.metric K T r p y) hq
    (2 * ((Module.finrank ℝ E : ℝ) - (k : ℝ)))
  have hr := almostRadialPotential_heat_residual_le_splitting_errors (r := r) (p := p) (z := z)
    hS hK hg has hsd hdT hdU hTb hUb hcarrier hy
  exact ⟨hd.1, hd.2.trans (add_le_add hr.2 le_rfl)⟩

end RicciFlow.Bamler.Structure
