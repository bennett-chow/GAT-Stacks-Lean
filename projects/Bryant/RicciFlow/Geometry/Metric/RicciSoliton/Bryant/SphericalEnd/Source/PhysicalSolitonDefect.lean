/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalAlmostSelfsimilar

/-! # Vanishing original-source soliton defects on fixed physical windows

The widening bands supplied by almost selfsimilarity contain every fixed
inner band eventually. Monotonicity of the nonnegative tensor-defect integral
then gives convergence to zero on that band. The scalar error has the same
conclusion at every one of its times, against the genuine conjugate heat law.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open RicciFlow.Bamler.Structure
open scoped Topology NNReal ENNReal ContDiff Manifold
namespace BryantBlueprint.EntropyFlatTangent
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
variable (E : EntropyFlatTangent S Q) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)

/-- The integral of the squared shrinker tensor tends to zero on every fixed
inner band, as does the scalar differential-bracket error at each fixed time. -/
theorem tendsto_soliton_defects {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    let p := fun j => (S.coords (E.physicalPoleTime (B.index j))).symm
      (E.physicalPole (B.index j))
    Tendsto (fun j => selfsimilarTensorError (B.originalSolution j).family.metric
      (B.normalizedKernel j) 0 θ r (p j)) atTop (𝓝 0) ∧
    ∀ t ∈ Icc (splittingStart 0 θ r) (splittingEnd 0 θ r),
      Tendsto (fun j => selfsimilarScalarError (B.originalSolution j).family.metric
        (B.normalizedKernel j) 0 r (p j) t) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨ε,hε,ha⟩ := E.exists_vanishing_selfsimilar_error B hr
  have hb : ∀ᶠ j in atTop, Icc (splittingStart 0 θ r) (splittingEnd 0 θ r) ⊆
      Icc (splittingStart 0 (ε j) r) (splittingEnd 0 (ε j) r) := by
    filter_upwards [ha,hε.eventually_lt_const hθ] with j hj hjθ
    exact Icc_subset_Icc
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hj.epsilon_pos hjθ.le)
        (sq_nonneg r)) 0)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hjθ.le (sq_nonneg r)) 0)
  have hlim : Tendsto (fun j => ENNReal.ofReal (ε j)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hε
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [ha,hb] with j hj hjb
    exact (lintegral_mono_set hjb).trans hj.tensor_error
  · intro t ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [ha,hb] with j hj hjb
    exact hj.scalar_error t (hjb ht)

end BryantBlueprint.EntropyFlatTangent
