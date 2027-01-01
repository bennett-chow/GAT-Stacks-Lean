/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetObservation
import RicciFlow.Analysis.Calculus.SpatialJetBounds
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar

/-!
# Continuous finite observations of actual smooth parameter families

The compact cores carry the usual continuous-map topology. The parameter set
may be any subset of the open smooth domain, including a compact time triangle.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set
open scoped ContDiff Topology Manifold
namespace ChartedSpace
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Joint smoothness of an actual family gives continuity of its finite
observations, restricted to any parameter subset of the open domain. -/
theorem continuous_finiteChartJetObservation_of_joint_contMDiffOn
    {ι : Type*} (K : ι → CompactPreferredChartCore I M) (m : ℕ)
    {U S : Set P} (hU : IsOpen U) (hSU : S ⊆ U)
    (F : P → M → ℝ)
    (hF : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry F) (U ×ˢ univ))
    (hFs : ∀ p : S, ContMDiff I 𝓘(ℝ, ℝ) m (F p.val)) :
    Continuous (fun p : S => finiteChartJetObservation K m (F p.val) (hFs p)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro q
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hG := scalarOnE_contDiffOn_prod (K i).center hF
  have hj := contDiffOn_iteratedFDeriv_prod_slice hU
    (isOpen_extChartAt_target (K i).center) hG q.val (m := ∞) (by simp)
  have hc : Continuous (fun z : S × (K i).carrier =>
      iteratedFDeriv ℝ q.val (F z.1.val ∘ (extChartAt I (K i).center).symm)
        z.2.val) :=
    hj.continuousOn.comp_continuous
      (continuous_subtype_val.prodMap continuous_subtype_val)
      (fun z => ⟨hSU z.1.property, (K i).subset_target z.2.property⟩)
  exact hc

end ChartedSpace
