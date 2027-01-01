/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.BoundaryEstimate

/-! Uniformity of the Gaussian cutoff-boundary constant. The constant is chosen
before the manifold, metric, curvature scale, kernel, cutoff and time. The
pointwise heat bounds are explicit remaining analytic inputs. -/

noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The exact printed Gaussian boundary estimate follows uniformly from
Theorem 4.14's epsilon=2 bounds and the stated smooth cutoff estimates.
The range δ²t ≤ 1 is equivalent to the positive-time range t ≤ δ⁻². -/
theorem exists_uniform_entropy_boundary_constant (n : ℕ) (hn : 0 < n)
    (C Ccut : ℝ) (hC : 0 ≤ C) (hCcut : 0 ≤ Ccut) :
    ∃ Cerror : ℝ, 0 < Cerror ∧ ∀ δ : ℝ, 0 < δ →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (_hg : RiemannianMetricComplete g) (p : M)
      (K : PositiveHeatKernel g) (A : EntropyCutoff g p δ Ccut),
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
      ∀ t : ℝ, 0 < t → δ ^ 2 * t ≤ 1 → ∀ x : M,
      x ∈ riemannianBallOf g p (δ⁻¹ / 2) →
      (∀ y ∈ riemannianBallOf g p (3 * δ⁻¹), GaussianLogBoundsAt g n K.density C t x y) →
      (∫ y, pointedEntropyDensity g n K.density t x y * laplacian (LeviCivita g) g A.value y
        ∂kernelMeasure g K.density t x) ≤
          Cerror * δ ^ 2 * Real.exp (-1 / (100 * δ ^ 2 * t)) := by
  have hV : 0 ≤ modelVolume (-1) n 3 := by
    apply (modelVolume_pos hn (by norm_num : (0 : ℝ) < 3) ?_).le
    exact ⟨by norm_num, by intro h; norm_num at h⟩
  obtain ⟨Cerror, hpos, hbound⟩ := exists_entropyBoundaryEnvelope_bound n hC hCcut hV
  refine ⟨Cerror, hpos, ?_⟩
  intro δ hδ M _ _ _ _ _ _ _ g hg p K A hRic t ht hs x hx hlog
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hb := A.boundary_integral_abs_le_modelVolume K hg hC hCcut hδ ht
    (by simpa using hRic) hx (by simpa using hlog)
  have hb' : |∫ y, pointedEntropyDensity g n K.density t x y *
      laplacian (LeviCivita g) g A.value y ∂kernelMeasure g K.density t x| ≤
      entropyBoundaryEnvelope n C Ccut δ t * ((δ⁻¹) ^ n * modelVolume (-1) n 3) := by
    simpa using hb
  exact (le_abs_self _).trans (hb'.trans (hbound δ t hδ ht hs))

end CheegerJiangNaber
