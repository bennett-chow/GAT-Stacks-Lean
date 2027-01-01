/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGoodTime
import RicciFlow.Bamler.Structure.EntropyRigidityInputBounds
import RicciFlow.Bamler.Structure.EntropyRigidityGoodTimeParameters

/-! # All analytic entropy-rigidity inputs at one actual time

The unit-radius step in the proof of Bamler III `Prop_eps_regularity_np2`:
the original geometric data give all four displayed inequalities of
`Lem_lower_bound_WW` at one time, with a uniform positive threshold.
This does not assert the entropy-rigidity conclusion or curvature regularity.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A dimension/entropy/accuracy threshold, independent of the geometric data,
produces one time satisfying every analytic input of the entropy-rigidity lemma.
All quantities use the actual heat kernel and the original splitting coordinates. -/
theorem IsStrongSplittingMap.exists_entropy_rigidity_input_time
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε Y : ℝ} {p : M} {y : Fin (Module.finrank ℝ E) → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ 1 p y)
    (hss : IsAlmostSelfsimilar S K T δ 1 p) (hst : IsAlmostStatic S K T δ 1 p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : 0 < ε)
    (hsmall : δ ≤ entropyRigidityGoodTimeThreshold (Module.finrank ℝ E) Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p) :
    let g := S.base.metric
    let A := entropyRigidityInputBound (Module.finrank ℝ E) Y
    pointedNashEntropy g K (T - 1) T p ≤ 0 ∧
      ∃ τ ∈ Icc (1 : ℝ) 2,
        (∫ x, (Real.sqrt τ * ∑ i, Real.sqrt (normSq0S (g (T - τ)) x 2
            (hessTensorAt (g (T - τ)) (y i (T - τ)) x))) +
          (∑ i, ∑ j, |(g (T - τ)).inner x
            (gradientFun (g (T - τ)) (y i (T - τ)) x)
            (gradientFun (g (T - τ)) (y j (T - τ)) x) - (if i = j then 1 else 0)|) +
          |kernelPotential g K (T - τ) T p x - (∑ i, y i (T - τ) x ^ 2) / (4 * τ) -
            pointedNashEntropy g K (T - 1) T p|
          ∂conjugateKernelMeasure g K T p (T - τ)) ≤ ε ∧
        (∫ x, normGradSqFun (g (T - τ)) (kernelPotential g K (T - τ) T p) x
          ∂conjugateKernelMeasure g K T p (T - τ)) ≤ A ∧
        (∀ i, (∫ x, y i (T - τ) x ^ 2 ∂conjugateKernelMeasure g K T p (T - τ)) ≤ A) ∧
        ∀ x, -A ≤ kernelPotential g K (T - τ) T p x := by
  have hs := entropyRigidityGoodTimeThreshold_spec (Module.finrank ℝ E) Y hε
  have hc := hs.2.2 δ hss.epsilon_pos.le hsmall
  obtain ⟨τ, hτ, hgood⟩ := hy.exists_radial_coordinate_good_time hss hst hS hK hg
    ha hTb hflow hc.1 hs.2.1 hc.2.1 hanchor
  have hA := hy.entropy_rigidity_bounds_on_unit_band hss hS hK hg ha hTb hflow hc.1 hanchor
  exact ⟨hA.1, τ, hτ, hgood.trans hc.2.2, hA.2 τ hτ⟩

end RicciFlow.Bamler.Structure
