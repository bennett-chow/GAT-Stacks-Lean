/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCore
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCore

/-!
# Actual potential-kernel mass and the zero-potential specialization

Time-dependent scalar potentials have the exact exponential earlier mass.
The zero-potential classical interface is equivalent to the original one,
including its mass-one field, derived from the actual solution uniqueness.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open RicciFlow.Geometry.Operator
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For a potential depending only on time, its genuine earlier mass is the
exponential of minus its time primitive difference, on the actual moving metric. -/
theorem IsClassicalPotentialKernelCore.mass_time_potential
    {g : ℝ → SmoothRiemannianMetric I M} {q A : ℝ → ℝ}
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g (fun r _ => q r) a b K)
    (hA : ContinuousOn A (Icc a b)) (hA' : ∀ r ∈ Ioo a b, HasDerivAt A (q r) r)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    (∫ y, K x t y s ∂sliceVolume g s) = Real.exp (A s - A t) := by
  let u : ℝ → M → ℝ := fun r _ => Real.exp (A s - A r)
  have hu : IsPotentialHeatSolution g (fun r _ => q r) s b (fun _ => 1) u := by
    refine ⟨?_, fun _ _ => contMDiff_const, ?_, ?_⟩
    · have hc : ContinuousOn (fun p : ℝ × M => A p.1) (Icc s b ×ˢ univ) :=
        hA.comp continuousOn_fst (fun _ hp => ⟨has.trans hp.1.1, hp.1.2⟩)
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hc)
    · intro r hr y
      have hd := ((hA' r ⟨has.trans_lt hr.1, hr.2⟩).const_sub (A s)).exp
      apply hd.congr_deriv
      rw [laplacianSubPotential_const]
      ring
    · intro y
      simp only [u, sub_self, Real.exp_zero]
  have he := hK.uniqueContinuousData s ⟨has, hst.trans_le htb⟩ (fun _ => 1)
    continuous_const u hu t ⟨hst.le, htb⟩ x
  simpa only [kernelEvolution, ite_eq_right hst.ne', mul_one, u] using he.symm

/-- A constant potential c has exact earlier mass exp(-c(t-s)), including
negative c. It is generally not a probability kernel. -/
theorem IsClassicalPotentialKernelCore.mass_constant_potential
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t c : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g (fun _ _ => c) a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    (∫ y, K x t y s ∂sliceVolume g s) = Real.exp (-c * (t - s)) := by
  have he := hK.mass_time_potential (A := fun r => c * r)
    (continuous_const.mul continuous_id).continuousOn
    (fun r _ => by simpa only [mul_one, id_eq] using! (hasDerivAt_id r).const_mul c) has hst htb x
  convert he using 1
  congr 1
  ring

/-- Zero potential recovers exactly the original classical heat-kernel
interface; its original mass-one law follows from genuine solution uniqueness. -/
theorem potentialKernelCore_zero_iff
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) (K : KernelFunction M) :
    IsClassicalPotentialKernelCore g (fun _ _ => 0) a b K ↔ IsClassicalHeatKernelCore g a b K := by
  constructor
  · intro h
    refine ⟨h.continuousPoles, h.spatialSmooth, h.nonnegative, ?_, h.integrableEarlier,
      h.integrableLater, ?_, h.composition, ?_, ?_, h.uniformInitial⟩
    · intro s t has hst htb x y
      simpa only [laplacianSubPotential, sliceLaplacian, zero_mul, sub_zero] using
        h.forward s t has hst htb x y
    · intro s t has hst htb x
      simpa only [neg_zero, zero_mul, Real.exp_zero] using h.mass_constant_potential has hst htb x
    · intro s hs φ hφ
      exact (isHeatSolution_iff_potential_zero g s b φ _).mpr (h.solvesContinuousData s hs φ hφ)
    · intro s hs φ hφ u hu
      exact h.uniqueContinuousData s hs φ hφ u ((isHeatSolution_iff_potential_zero g s b φ u).mp hu)
  · intro h
    refine ⟨h.continuousPoles, h.spatialSmooth, h.nonnegative, ?_, h.integrableEarlier,
      h.integrableLater, h.composition, ?_, ?_, h.uniformInitial⟩
    · intro s t has hst htb x y
      simpa only [laplacianSubPotential, sliceLaplacian, zero_mul, sub_zero] using
        h.forward s t has hst htb x y
    · intro s hs φ hφ
      exact (isHeatSolution_iff_potential_zero g s b φ _).mp (h.solvesContinuousData s hs φ hφ)
    · intro s hs φ hφ u hu
      exact h.uniqueContinuousData s hs φ hφ u
        ((isHeatSolution_iff_potential_zero g s b φ u).mpr hu)

end RicciFlow.Analysis.Heat.Evolving
