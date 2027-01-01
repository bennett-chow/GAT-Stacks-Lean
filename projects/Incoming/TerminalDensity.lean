/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import PositiveDeterminant

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


/-- The Riemannian density against a fixed smooth metric converges at
each point. The tangent basis is fixed while the time varies. -/
theorem terminal_density {g : ℝ → SmoothRiemannianMetric II N}
    {k : SmoothRiemannianMetric II N} {T : ℝ} (h : SmoothRiemannianMetric II N)
    (x : N) (lim : ∀ v w : TangentSpace II x,
      Tendsto (fun t => (g t).inner x v w) (𝓝[<] T) (𝓝 (k.inner x v w))) :
    Tendsto (fun t => riemannianVolumeDensity h (g t) x) (𝓝[<] T)
      (𝓝 (riemannianVolumeDensity h k x)) := by
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace II x) := Module.finBasis ℝ E
  let n := Module.finrank ℝ E
  have hm : Tendsto (fun t => MixedTrace.metricGram (g t) x b) (𝓝[<] T)
      (𝓝 (MixedTrace.metricGram k x b)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => lim (b i) (b j)
  have hc : Continuous (fun m : Matrix (Fin n) (Fin n) ℝ => m.det) :=
    continuous_id.matrix_det
  have hd := (hc.tendsto _).comp hm
  simp_rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio h _ x b]
  exact (hd.div_const _).sqrt

end MMPCheck
end
