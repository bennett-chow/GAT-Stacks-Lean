/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit
import RicciFlow.Geometry.Measure.ChartMass
import RicciFlow.Geometry.Measure.LocalPullbackMass

/-! # Original pointed embeddings transport global density mass to chart slice mass -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    MeasurableSpace (L.domain k) := borel (L.domain k)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    BorelSpace (L.domain k) := ⟨rfl⟩

namespace ClosedPointedFlowLimit

omit [I.Boundaryless] in
/-- The local maps inherit injectivity from the same original pointed partial
diffeomorphism; it is not an extra hypothesis of the kernel mass consumer. -/
theorem localMap_injective (L : ClosedPointedFlowLimit X g T hT)
    (k n : ℕ) (hn : L.tail k ≤ n) : Function.Injective (L.localMap k n hn) := by
  intro x y hxy
  apply Subtype.ext
  apply (L.maps.partialDiffeomorph n).injOn
    (L.in_source k n hn x.property) (L.in_source k n hn y.property)
  simpa only [L.localMap_eq k n hn, PointedRiemannianConvergenceMaps.map] using hxy

/-- The exact original local pullback of a density has mass at most its original
global mass at the same time and subsequence index. -/
theorem local_pullback_mass_le (L : ClosedPointedFlowLimit X g T hT)
    (k n : ℕ) (hn : L.tail k ≤ n) (t : ℝ) (u : (X.obj (L.subseq n)).M → ℝ≥0∞) :
    (∫⁻ x : L.domain k, u (L.localMap k n hn x)
      ∂riemannianVolumeMeasure I (L.domain k)
        (localPullMetric (g (L.subseq n) t) (L.localMap k n hn) (L.localDiffeomorph k n hn))) ≤
      ∫⁻ y, u y ∂riemannianVolumeMeasure I (X.obj (L.subseq n)).M (g (L.subseq n) t) := by
  exact RicciFlow.Geometry.Measure.lintegral_localPullMetric_le
    (g (L.subseq n) t) (L.localMap k n hn) (L.localDiffeomorph k n hn)
    (L.localMap_injective k n hn) u

/-- The original global mass bounds the exact Euclidean weighted slice mass
through the original pointed map, with the actual pulled-back volume density. -/
theorem euclidean_chart_mass_le (L : ClosedPointedFlowLimit X g T hT)
    (k n : ℕ) (hn : L.tail k ≤ n) (t : ℝ) (p : L.domain k)
    {A K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hK : IsCompact K) (hKt : (toEuclidean (E := E)) ⁻¹' K ⊆ (extChartAt I p).target)
    (hAK : A ⊆ K) (u : (X.obj (L.subseq n)).M → ℝ) (hu : Measurable u) :
    let m := localPullMetric (g (L.subseq n) t)
      (L.localMap k n hn) (L.localDiffeomorph k n hn)
    (∫⁻ z in A, ENNReal.ofReal
      (u (L.localMap k n hn ((extChartAt I p).symm ((toEuclidean (E := E)).symm z))) *
        chartDensityOnE m p ((toEuclidean (E := E)).symm z))) ≤
      ∫⁻ y, ENNReal.ofReal (u y)
        ∂riemannianVolumeMeasure I (X.obj (L.subseq n)).M (g (L.subseq n) t) := by
  dsimp only
  have hmeas := hu.comp (L.localDiffeomorph k n hn).contMDiff.continuous.measurable
  exact (RicciFlow.Geometry.Measure.lintegral_euclidean_chartDensity_le
    (localPullMetric (g (L.subseq n) t) (L.localMap k n hn) (L.localDiffeomorph k n hn))
    p hK hKt hAK (fun x => u (L.localMap k n hn x)) hmeas).trans
      (L.local_pullback_mass_le k n hn t (fun y => ENNReal.ofReal (u y)))

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
