/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.CoordinateEntries
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.CollarMeasure
import DifferentialGeometry.Geometry.Metric.Construction.OpenExtension
import DifferentialGeometry.Geometry.Metric.Construction.OpenCoefficients

/-! # Realizing the pullback collar metric and its shape form for the original annular map -/

noncomputable section
open Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius
local notation "E" => Coordinates 4
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]

/-- A Euclidean metric agreeing with the pulled-back original metric on a neighborhood of the
entire closed collar. The shape estimate follows solely from the component bounds on Φ* g. -/
theorem exists_lifted_collar_metric_with_shape_bound (g : SmoothRiemannianMetric (𝓡 4) M)
    (φ : E → M) (U : Opens E) {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ 2)
    (hKU : coordinateCollar 4 a b ⊆ (U : Set E)) (hφ : ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ U)
    (h0 : ∀ z ∈ U, ∀ i j, |coefficient g φ i j z - if i = j then 1 else 0| ≤ (1 / 64 : ℝ))
    (h1 : ∀ z ∈ coordinateCollar 4 a b, ∀ i j k,
      |fderiv ℝ (coefficient g φ i j) z (EuclideanSpace.single k 1)| ≤ 1 / 64) :
    ∃ (G : SmoothRiemannianMetric (𝓡 4) E) (V : Opens E),
      coordinateCollar 4 a b ⊆ (V : Set E) ∧
      (∀ z ∈ V, ∀ v w : E, G.inner z v w =
        g.inner (φ z) (mfderiv (𝓡 4) (𝓡 4) φ z v) (mfderiv (𝓡 4) (𝓡 4) φ z w)) ∧
      ∀ z ∈ coordinateCollar 4 a b, ∀ v w : E, G.inner z v v = 1 → G.inner z w w = 1 →
        inner ℝ z w = 0 → |levelSecondForm G gaussianPotential z v w| ≤ 104 := by
  let B := pullbackMetricCoefficients g φ
  have hpos (z : E) (hz : z ∈ U) (v : E) (hv : v ≠ 0) : 0 < B z v v := by
    have h := quadratic_error_le_of_entrywise (g := g) (φ := φ)
      (by norm_num : (0:ℝ) ≤ 1/64) (h0 z hz) v
    change 0 < g.inner (φ z) (mfderiv (𝓡 4) (𝓡 4) φ z v) (mfderiv (𝓡 4) (𝓡 4) φ z v)
    norm_num at h
    nlinarith [(abs_le.mp h).1,sq_pos_of_pos (norm_pos_iff.mpr hv)]
  obtain ⟨G₀,hG₀⟩ := exists_smoothMetric_of_contDiffOn_bilinearField U B
    (fun z _ v w => g.symm (φ z) _ _) hpos (contDiffOn_pullback_metric_coefficients g U.isOpen hφ)
  obtain ⟨G,V,hKV,hVU,hG,_⟩ := exists_smooth_metric_agrees_on_neighborhood_of_is_compact
    (euclideanMetric : SmoothRiemannianMetric (𝓡 4) E) U G₀ (isCompact_coordinateCollar a b) hKU
  have hG' (z : E) (hz : z ∈ V) (v w : E) : G.inner z v w = B z v w :=
    (hG z hz v w).trans (hG₀ ⟨z,hVU hz⟩ _ _)
  refine ⟨G,V,hKV,hG',?_⟩
  intro z hz v w hv hw ht
  have hnear (i j : Fin 4) : collarMetricEntry G i j =ᶠ[𝓝 z] coefficient g φ i j := by
    filter_upwards [V.isOpen.mem_nhds (hKV hz)] with y hy
    exact hG' y hy (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  exact abs_secondForm_le_of_collar_entries G z v w (ha.trans hz.1) (hz.2.trans hb)
    (fun i j => by rw [(hnear i j).eq_of_nhds]; exact h0 z (hKU hz) i j)
    (fun i j k => by rw [(hnear i j).fderiv_eq (𝕜 := ℝ)]; exact h1 z hz i j k) hv hw ht

end DifferentialGeometry.FourManifold
