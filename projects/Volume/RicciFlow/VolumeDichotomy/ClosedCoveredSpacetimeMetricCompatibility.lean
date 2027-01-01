/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricChart
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricTransition
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeMetricDifferential
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeTransition

/-! # Exact metric preservation by the actual overlapping product charts -/
noncomputable section
open Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The actual inverse-chart composition preserves the original full product
metrics at every overlap point. Its differential is derived from native
time-independent spatial compatibility. -/
theorem characteristicProductMetric_transition
    (φ ψ : SpacetimeChart I X time) (hφ : φ ∈ A) (hψ : ψ ∈ A)
    (hnφ : φ.dim = n) (hnψ : ψ.dim = n) (compatible : φ.Compatible ψ)
    (p : φ.interiorTimeDomain × φ.Carrier) (q : ψ.interiorTimeDomain × ψ.Carrier)
    (same : φ.toCoveredSpacetime hφ hnφ p = ψ.toCoveredSpacetime hψ hnψ q)
    (c : ℝ) (positive : 0 < c) :
    letI : Nonempty (ψ.interiorTimeDomain × ψ.Carrier) := ⟨q⟩
    let Γ := fun w : φ.interiorTimeDomain × φ.Carrier =>
      (ψ.coveredPartialHomeomorph hψ hnψ).symm (φ.toCoveredSpacetime hφ hnφ w)
    ∀ v w : TangentSpace (𝓘(ℝ).prod (𝓡 φ.dim)) p,
      (ψ.characteristicProductMetric c positive).inner (Γ p)
        (mfderiv (𝓘(ℝ).prod (𝓡 φ.dim)) (𝓘(ℝ).prod (𝓡 ψ.dim)) Γ p v)
        (mfderiv (𝓘(ℝ).prod (𝓡 φ.dim)) (𝓘(ℝ).prod (𝓡 ψ.dim)) Γ p w) =
      (φ.characteristicProductMetric c positive).inner p v w := by
  let : Nonempty (ψ.interiorTimeDomain × ψ.Carrier) := ⟨q⟩
  dsimp only
  let Γ := fun w : φ.interiorTimeDomain × φ.Carrier =>
    (ψ.coveredPartialHomeomorph hψ hnψ).symm (φ.toCoveredSpacetime hφ hnφ w)
  obtain ⟨χ, U, J, _, pointU, _, near, _, _, smooth, metric, event⟩ :=
    exists_characteristic_metric_transition_germ φ ψ hφ hψ hnφ hnψ compatible p q same
  have point : ((Γ p).1 : ℝ) = (p.1 : ℝ) ∧ (Γ p).2 = χ p.2 := event.self_of_nhds
  have differentiable : MDifferentiableAt (𝓘(ℝ).prod (𝓡 φ.dim))
      (𝓘(ℝ).prod (𝓡 ψ.dim)) Γ p :=
    (contMDiffAt_symm_comp_toCovered φ ψ hφ hψ hnφ hnψ compatible
      (p := p) ⟨q, same.symm⟩).mdifferentiableAt (by simp)
  have spatial := (smooth ⟨p.2, pointU⟩).mdifferentiableAt (by simp)
  have germ : (fun w => (((Γ w).1 : ℝ), (Γ w).2)) =ᶠ[𝓝 p]
      (fun w => ((w.1 : ℝ), χ w.2)) :=
    event.mono (fun _ h => Prod.ext h.1 h.2)
  have differential := RicciFlow.VolumeDichotomy.mfderiv_time_product_of_coordinate_germ
    φ.interiorTimeDomain ψ.interiorTimeDomain Γ χ p differentiable spatial germ
  intro v w
  calc
    _ = c * v.1 * w.1 + (ψ.metric p.1).inner (χ p.2)
        (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ p.2 v.2)
        (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ p.2 w.2) := by
      rw [characteristicProductMetric_inner, differential v, differential w, point.1, point.2]
    _ = c * v.1 * w.1 + (φ.metric p.1).inner p.2 v.2 w.2 :=
      congrArg (fun z => c * v.1 * w.1 + z)
        (metric p.1 (mem_of_mem_nhds near) p.2 pointU v.2 w.2)
    _ = _ := (characteristicProductMetric_inner φ c positive p v w).symm

end RicciFlow.Geometry.SpacetimeChart
