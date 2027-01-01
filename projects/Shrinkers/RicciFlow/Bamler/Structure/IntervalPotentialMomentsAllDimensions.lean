/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalPotentialMoments
import RicciFlow.Bamler.Entropy.ZeroDimension

/-!
# Uniform real moments of the original potential in every dimension

The coefficient precedes all geometry and times. In dimension zero it is one:
the actual potential is zero, its zeroth moment is one, and positive moments
vanish. The positive-dimensional branch reuses the accepted uniform theorem.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff
universe uE uH uM
open RicciFlow.Bamler.Entropy

namespace RicciFlow.Bamler.Structure

/-- One positive coefficient controls the actual integrable real moment for
all original interval data of the given dimension, including dimension zero. -/
theorem exists_uniform_kernelPotential_rpow_moment_on_interval_all_dimensions
    (n : ℕ) (Y p : ℝ) (hp : 0 ≤ p) :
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
  by_cases hn : n = 0
  · subst n
    refine ⟨1, zero_lt_one, ?_⟩
    intro E H M _ _ _ _ I _ _ _ _ _ _ hdim D S _hi _hreg _hf K hK T r t hr hslab ht x _hN
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have haT : T - 2 * r ^ 2 < T := by linarith
    have hk := hK (T - 2 * r ^ 2) T haT hslab
    have hat : T - 2 * r ^ 2 ≤ t := by linarith [ht.1]
    have hf (y : M) := kernelPotential_eq_zero_of_finrank_eq_zero
      hdim hk hat ht.2 le_rfl x y
    let := hk.isProbabilityMeasure_conjugate hat ht.2.le le_rfl x
    simp only [hf, abs_zero]
    refine ⟨integrable_const _, ?_⟩
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      using Real.zero_rpow_le_one p
  · exact exists_uniform_kernelPotential_rpow_moment_on_interval
      n (Nat.pos_of_ne_zero hn) Y p hp

end RicciFlow.Bamler.Structure
