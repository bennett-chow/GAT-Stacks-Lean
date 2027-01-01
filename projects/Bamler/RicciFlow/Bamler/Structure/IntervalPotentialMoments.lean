/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Inequalities.ExponentialPowerMajorant
import RicciFlow.Bamler.Structure.WeightedInnerSlab
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Uniform real moments of the original kernel potential

A positive exponential weight and the actual potential lower bound choose a
single constant before all geometric data, radii, poles and earlier slices.
-/

set_option autoImplicit false
noncomputable section
universe uE uH uM
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure

/-- Every finite nonnegative real moment has a uniform positive budget,
including the oldest inner slice and excluding the diagonal. -/
theorem exists_uniform_kernelPotential_rpow_moment_on_interval
    (n : ℕ) (hn : 0 < n) (Y p : ℝ) (hp : 0 ≤ p) :
  ∃ C : ℝ, 0 < C ∧
    ∀ (E : Type uE) (H : Type uH) (M : Type uM)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M],
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ (_hdim : Module.finrank ℝ E = n),
      ∀ {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
        (_hinterval : OrdConnected D.carrier) (_hregular : interior D.carrier ⊆ D.regular)
        (_hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
        {K : KernelFunction M} (_hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
        {T r t : ℝ} (_hr : 0 < r) (_hslab : Icc (T - 2 * r ^ 2) T ⊆ D.carrier)
        (_ht : t ∈ Ico (T - r ^ 2) T) (x : M)
        (_hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T x),
        Integrable (fun y => |kernelPotential S.base.metric K t T x y| ^ p)
          (conjugateKernelMeasure S.base.metric K T x t) ∧
        (∫ y, |kernelPotential S.base.metric K t T x y| ^ p
          ∂conjugateKernelMeasure S.base.metric K T x t) ≤ C := by
  obtain ⟨A, hA, hmajor⟩ := Real.exists_abs_rpow_le_mul_exp_of_lower_bound
    p (1 / 2) (weightedPotentialLowerConstant n Y) hp (by norm_num)
  refine ⟨A * Real.exp (11 * (n : ℝ) * (1 / 2)), mul_pos hA (Real.exp_pos _), ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ hdim D S hi hreg hf K hK T r t hr hslab ht x hN
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have haT : T - 2 * r ^ 2 < T := by linarith
  have hk := hK (T - 2 * r ^ 2) T haT hslab
  let : PreconnectedSpace M := hk.preconnectedSpace haT
  let : ConnectedSpace M := ⟨⟨x⟩⟩
  have hS := hf.isSolutionOn_of_ordConnected hi haT hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn hf.metric_local_extension hslab
  have hregular : Ioo (T - 2 * r ^ 2) T ⊆ D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans hreg
  have ht' : t ∈ Ico (T - (19 / 10) * r ^ 2) T := ⟨by linarith [ht.1], ht.2⟩
  have hat : T - 2 * r ^ 2 ≤ t := by linarith [ht.1]
  have hlower := kernelPotential_ge_on_inner_slab S hS hregular hslab hg hk
    le_rfl hr le_rfl ht' x hN
  have hexp := integral_exp_kernelPotential_le_on_inner_slab S hS hregular hslab hg hk
    le_rfl hr le_rfl ht' x (show (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) by norm_num)
  rw [hdim] at hlower hexp
  let := hk.isProbabilityMeasure_conjugate hat ht.2.le le_rfl x
  have hfc := (kernelPotential_contMDiff hk hat ht.2 le_rfl x).continuous
  have hpc := (Real.continuous_rpow_const hp).comp hfc.abs
  have hpi : Integrable (fun y => |kernelPotential S.base.metric K t T x y| ^ p)
      (conjugateKernelMeasure S.base.metric K T x t) :=
    hpc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hei : Integrable (fun y => Real.exp ((1 / 2) * kernelPotential S.base.metric K t T x y))
      (conjugateKernelMeasure S.base.metric K T x t) :=
    (Real.continuous_exp.comp (hfc.const_mul (1 / 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨hpi, ?_⟩
  calc
    _ ≤ ∫ y, A * Real.exp ((1 / 2) * kernelPotential S.base.metric K t T x y)
        ∂conjugateKernelMeasure S.base.metric K T x t :=
      integral_mono hpi (hei.const_mul A) (fun y => hmajor _ (hlower y))
    _ = A * (∫ y, Real.exp ((1 / 2) * kernelPotential S.base.metric K t T x y)
        ∂conjugateKernelMeasure S.base.metric K T x t) := integral_const_mul _ _
    _ ≤ A * Real.exp (11 * (n : ℝ) * (1 / 2)) := mul_le_mul_of_nonneg_left hexp hA.le

end RicciFlow.Bamler.Structure
