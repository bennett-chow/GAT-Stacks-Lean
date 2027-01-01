/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.VolumeGap.Dyadic
import RicciFlow.CheegerNaber2015.FourManifold.OrbitConvergence.OriginalCone

/-! Lemma 8.53. A dyadic volume drop across the next integer group order. -/
noncomputable section
open Set Metric Manifold Filter MeasureTheory
open scoped ContDiff Manifold ENNReal Topology NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure VolumeScales
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- The original sequence itself has quantized unit volume at a cone tip. The integer is
the deck order of the actual round quotient in the based metric cone classification. -/
theorem quantizedFourConeVolumes : HasQuantizedFourConeVolumes := by
  intro M _ _ _ _ _ _ _ g hg p κ hκ hRic v hv Z _ _
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  obtain ⟨m,hm,_,h⟩ := exists_tendsto_unit_volume_of_cone_limit M g hg p hκ hRic hv hvol hlim
  exact ⟨id,m,strictMono_id,hm,h⟩

/-- Cheeger–Naber Lemma 8.53 on the original manifolds. One last dyadic index works for
all centers in the unit ball and all initial group-order thresholds. -/
theorem exists_uniform_volume_gap {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ B : ℕ, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∀ x ∈ riemannianBallOf g p 1, ∀ N : ℕ,
      logVolumeRatio g δ x (dyadicRadius 1) < Real.log N - δ →
      logVolumeRatio g δ x (dyadicRadius B) < Real.log (N - 1 : ℕ) + δ :=
  exists_uniform_volume_gap_of_cone_volumes quantizedFourConeVolumes hv hδ hδ₁

end DifferentialGeometry.FourManifold
