import IndexTheory.Analysis.ComponentDecay
import IndexTheory.Geometry.MetricChartCoefficients
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Scalar coordinate decay for the actual Euclidean exterior metric -/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

variable (R₀ : ℝ)
local notation "Ext" => (TopologicalSpace.Opens.mk
  (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))

/-- Scalar coordinate bounds for the actual metric error imply operator-norm
bounds through the same finite order. Smoothness is derived inside the exterior;
the extension across its inner boundary is never assumed differentiable. -/
theorem exists_exterior_metric_coefficient_decay_of_scalar_components
    (g : SmoothRiemannianMetric (𝓡 4) Ext) (N : ℕ)
    {C τ Rdecay : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ k : ℕ, k ≤ N → ∀ x : Ext, Rdecay ≤ ‖(x : E4)‖ →
      ∀ s : Fin k → Fin 4, ∀ i j : Fin 4,
      |iteratedFDeriv ℝ k (fun y =>
        (metricCoefficientsOnOpen Ext g y -
          (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ))
          ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
          ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) x
        (fun d => (EuclideanSpace.basisFun (Fin 4) ℝ) (s d))| ≤
          C * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    ∃ R₁ D : ℝ, Rdecay ≤ R₁ ∧ R₀ < R₁ ∧ 0 ≤ D ∧
      ∀ k : ℕ, k ≤ N → ∀ x : Ext, R₁ ≤ ‖(x : E4)‖ →
        ‖iteratedFDeriv ℝ k (fun y => metricCoefficientsOnOpen Ext g y -
          (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
            D * ‖(x : E4)‖ ^ (-τ - (k : ℝ)) := by
  let R₁ := max Rdecay (R₀+1)
  have hR₁ : R₀ < R₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hdom (y : E4) (hy : R₁ ≤ ‖y‖) : y ∈ Ext :=
    lt_of_lt_of_le hR₁ hy
  let f : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ := fun y =>
    metricCoefficientsOnOpen Ext g y - (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)
  have hreg (y : E4) (hy : R₁ ≤ ‖y‖) : ContDiffAt ℝ N f y := by
    have hr : ContDiffAt ℝ ∞ f y :=
      (contDiffAt_metricCoefficientsOnOpen Ext g ⟨y,hdom y hy⟩).sub contDiffAt_const
    exact hr.of_le (by simp)
  have hd : ∀ k : ℕ, k ≤ N → ∀ y : E4, R₁ ≤ ‖y‖ →
      ∀ s : Fin k → Fin 4, ∀ i j : Fin 4,
      |iteratedFDeriv ℝ k (fun z => f z
        ((EuclideanSpace.basisFun (Fin 4) ℝ) i)
        ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) y
        (fun d => (EuclideanSpace.basisFun (Fin 4) ℝ) (s d))| ≤
          C * ‖y‖ ^ (-τ - (k : ℝ)) := by
    intro k hk y hy s i j
    exact hdecay k hk ⟨y,hdom y hy⟩ ((le_max_left _ _).trans hy) s i j
  obtain ⟨D,hD,hbound⟩ := exists_iteratedFDeriv_decay_of_scalar_components
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis N f hC hreg hd
  exact ⟨R₁,D,le_max_left _ _,hR₁,hD,fun k hk x hx => hbound k hk x hx⟩

end IndexTheory
