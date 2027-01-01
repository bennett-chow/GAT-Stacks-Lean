/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.InteriorChartDerivative
public import Smoothability.Topology.TangentMetricWeightedDivergence

/-! # The original weighted divergence in ordinary interior chart coordinates -/

public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual interior membership suffices to read the SAME weighted metric divergence
in ordinary coordinates, without assuming the entire model is boundaryless. -/
theorem chartVolumeDensity_mul_divergence_fderiv (s : TangentSpinLift I M) (a x : M)
    (hx : x ∈ (trivializationAt F (TangentSpace I) a).baseSet) (hInt : I.IsInteriorPoint x)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    let e := trivializationAt F (TangentSpace I) a
    let b := Module.finBasis ℝ F
    chartVolumeDensity (I := I) a x * divergence I Y x =
      ∑ i, fderiv ℝ ((fun y => chartVolumeDensity (I := I) a y *
        e.localFrameCoeff I b i y (Y y)) ∘ (extChartAt I a).symm) (extChartAt I a x) (b i) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt F (TangentSpace I) a
  let b := Module.finBasis ℝ F
  have hδ := ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hq (i) := mdifferentiableAt_localFrameCoeff b hx hY i
  refine (s.chartVolumeDensity_mul_divergence a x hx Y hY).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact mvfderiv_localFrame_eq_fderiv_chart b a x hx hInt _ (hδ.mul (hq i)) i

end Smoothability.TangentSpinLift
