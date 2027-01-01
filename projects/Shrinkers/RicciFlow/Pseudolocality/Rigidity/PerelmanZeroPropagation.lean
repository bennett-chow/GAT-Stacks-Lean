/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.PerelmanEvolution
import RicciFlow.Analysis.Entropy.SlicePerelmanRegularity
import RicciFlow.Analysis.Parabolic.LocalPositivity.Subsolution
import RicciFlow.Geometry.Flow.RicciFlow.BackwardRegularity
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-! # A single Harnack equality forces zero density on the past backward slab -/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality.Rigidity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- On a positive backward-time slab, one zero of the nonpositive actual
Perelman density forces it to vanish everywhere at every earlier backward time.
The global curvature bound supplies the required scalar-potential lower bound. -/
theorem zero_perelman_density_on_slab_of_zero {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {a b R : ℝ} (ha : 0 < a) (hab : a < b)
    (hheatreg : Icc a b ⊆ Dr.regular)
    (hreg : ∀ r ∈ Icc a b, T - r ∈ D.regular)
    (hcurv : ∀ r ∈ Icc a b, ∀ x,
      normSq0S (S.base.metric (T - r)) x 4 (metricRm04At (S.base.metric (T - r)) x) ≤ R)
    (hnonpos : ∀ r ∈ Icc a b, ∀ x,
      slicePerelmanV (S.base.metric (T - r)) (u r) r x ≤ 0)
    {y : M} (hy : slicePerelmanV (S.base.metric (T - b)) (u b) b y = 0) :
    ∀ r ∈ Icc a b, ∀ x, slicePerelmanV (S.base.metric (T - r)) (u r) r x = 0 := by
  let g := fun r => S.base.metric (T - r)
  let v := fun r => slicePerelmanV (g r) (u r) r
  have hg := contMDiffOn_reverse_solution_metric S hS T hreg
  have hu' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ) :=
    hu.jointSmooth.mono (Set.prod_mono hheatreg Subset.rfl)
  have hp : ∀ r ∈ Icc a b, ∀ x, 0 < u r x :=
    fun r hr => hpos r ⟨hheatreg hr, ha.trans_le hr.1⟩
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Icc a b ×ˢ univ) :=
    contMDiffOn_slicePerelmanV_of_time_parameter hg hu' hp contDiffOn_id
      (fun r hr => ha.trans_le hr.1)
  have hscalar : ∀ r ∈ Icc a b, ∀ x,
      -((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R) ≤ -metricScalarAt (g r) x := by
    intro r hr x
    have hbound := (scalar_abs_le_rm (g r) x).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hcurv r hr x)) (sq_nonneg _))
    change |metricScalarAt (g r) x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R at hbound
    exact neg_le_neg ((le_abs_self _).trans hbound)
  have hX : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, (0 : TangentSpace I p.2)⟩ : TangentBundle I M)) (Icc a b ×ˢ univ) :=
    ((continuous_zeroSection ℝ (F := E) (E := TangentSpace I)).comp continuous_snd).continuousOn
  have hsub : ∀ r ∈ Ioc a b, ∀ x,
      derivWithin (fun q => v q x) (Icc a b) r -
        (laplacian (LeviCivita (g r)) (g r) (v r) x +
          (g r).inner x 0 (gradientFun (g r) (v r) x)) ≤
        (-metricScalarAt (g r) x) * v r x := by
    intro r hr x
    have hrcc : r ∈ Icc a b := ⟨hr.1.le, hr.2⟩
    have hd := slicePerelmanV_backward_evolution S hS T u hu hpos
      (hheatreg hrcc) (ha.trans hr.1) (hreg r hrcc) x
    have hi := slicePerelmanV_backward_adjoint_nonpos S hS T u hu hpos
      (hheatreg hrcc) (ha.trans hr.1) (hreg r hrcc) x
    have hw := hd.differentiableAt.derivWithin ((uniqueDiffOn_Icc hab) r hrcc)
    change derivWithin (fun q => v q x) (Icc a b) r = deriv (fun q => v q x) r at hw
    rw [hw]
    simp only [map_zero, zero_apply, add_zero]
    change deriv (fun q => v q x) r - laplacian (LeviCivita (g r)) (g r) (v r) x +
      metricScalarAt (g r) x * v r x ≤ 0 at hi
    linarith only [hi]
  exact nonpositive_subsolution_zero_on_past g hab hg (fun _ _ => 0) hX v hv.continuousOn
    (hv.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)) hnonpos
    (fun r x => -metricScalarAt (g r) x) (-((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt R))
    hscalar hsub hy

/-- Varying the positive lower endpoint propagates a single equality through
the entire positive past, without assuming any value or regularity at zero. -/
theorem zero_perelman_density_on_positive_past_of_zero {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {b R : ℝ}
    (hheatreg : Ioc 0 b ⊆ Dr.regular)
    (hreg : ∀ r ∈ Ioc 0 b, T - r ∈ D.regular)
    (hcurv : ∀ r ∈ Ioc 0 b, ∀ x,
      normSq0S (S.base.metric (T - r)) x 4 (metricRm04At (S.base.metric (T - r)) x) ≤ R)
    (hnonpos : ∀ r ∈ Ioc 0 b, ∀ x,
      slicePerelmanV (S.base.metric (T - r)) (u r) r x ≤ 0)
    {y : M} (hy : slicePerelmanV (S.base.metric (T - b)) (u b) b y = 0) :
    ∀ r ∈ Ioc 0 b, ∀ x, slicePerelmanV (S.base.metric (T - r)) (u r) r x = 0 := by
  intro r hr x
  have hsub : Icc (r / 2) b ⊆ Ioc (0 : ℝ) b := by
    intro q hq
    exact ⟨(half_pos hr.1).trans_le hq.1, hq.2⟩
  have hab : r / 2 < b := (half_lt_self hr.1).trans_le hr.2
  exact zero_perelman_density_on_slab_of_zero S hS T u hu hpos (half_pos hr.1) hab
    (fun _ hq => hheatreg (hsub hq)) (fun q hq => hreg q (hsub hq))
    (fun q hq => hcurv q (hsub hq)) (fun q hq => hnonpos q (hsub hq)) hy
    r ⟨(half_lt_self hr.1).le, hr.2⟩ x

end RicciFlow.Pseudolocality.Rigidity
