/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalPositivity.SmoothMetric
import RicciFlow.Geometry.Flow.RicciFlow.BackwardRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Equation
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-! # Strict positivity of the actual nonnegative backward heat solution -/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Flow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- A nonzero value of a nonnegative backward heat solution forces strict
positivity everywhere at a later time. Global curvature control supplies the
potential bound; no mass conservation, completeness or bound on u is required. -/
theorem backward_heat_positive_later_of_nonzero {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    {a b R : ℝ} (hab : a < b) (hheatreg : Icc a b ⊆ Dr.regular)
    (hreg : ∀ r ∈ Icc a b, T - r ∈ D.regular)
    (hcurv : ∀ r ∈ Icc a b, ∀ x,
      normSq0S (S.base.metric (T - r)) x 4 (metricRm04At (S.base.metric (T - r)) x) ≤ R)
    (hnonneg : ∀ r ∈ Icc a b, ∀ x, 0 ≤ u r x)
    {c : M} (hc : u a c ≠ 0) (x : M) : 0 < u b x := by
  let g := fun r => S.base.metric (T - r)
  have hg := contMDiffOn_reverse_solution_metric S hS T hreg
  have hu' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ) :=
    hu.jointSmooth.mono (Set.prod_mono hheatreg Subset.rfl)
  have hscalar : ∀ r ∈ Icc a b, ∀ z,
      -((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R) ≤ -metricScalarAt (g r) z := by
    intro r hr z
    have hbound := (scalar_abs_le_rm (g r) z).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hcurv r hr z)) (sq_nonneg _))
    change |metricScalarAt (g r) z| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R at hbound
    exact neg_le_neg ((le_abs_self _).trans hbound)
  have hX : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, (0 : TangentSpace I p.2)⟩ : TangentBundle I M)) (Icc a b ×ˢ univ) :=
    ((continuous_zeroSection ℝ (F := E) (E := TangentSpace I)).comp continuous_snd).continuousOn
  have hsuper : ∀ r ∈ Ioc a b, ∀ z,
      (-metricScalarAt (g r) z) * u r z ≤ derivWithin (fun q => u q z) (Icc a b) r -
        (laplacian (LeviCivita (g r)) (g r) (u r) z +
          (g r).inner z 0 (gradientFun (g r) (u r) z)) := by
    intro r hr z
    have hrcc : r ∈ Icc a b := ⟨hr.1.le, hr.2⟩
    have hd := (hu.equation r (hheatreg hrcc) z).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Icc hab) r hrcc)
    rw [hd]
    simp only [laplacianAt, reverseFamily, flowG, SolutionFamily.connection,
      LeviCivita_eq_leviCivitaConnectionOfMetric, SolutionOn.scalar, SolutionFamily.scalar,
      map_zero, zero_apply, add_zero, g]
    linarith
  have hp := (strong_maximum_principle_of_smooth_metric g hab hg (fun _ _ => 0) hX u
    hu'.continuousOn (hu'.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)) hnonneg
    (fun r z => -metricScalarAt (g r) z) (-((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R))
    hscalar hsuper).2.1
  exact hp a b le_rfl hab le_rfl c
    (lt_of_le_of_ne (hnonneg a ⟨le_rfl, hab.le⟩ c) hc.symm) x

end RicciFlow.Geometry.Flow
