/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscIntrinsicLevi

/-! # Physical volume in the real disc frame -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure

/-- Compute the physical volume ratio in the same real chart
frame for both metrics, allowing arbitrary basis normalization. -/
def nativeDiscVolumeRatioContract (h g : SmoothRiemannianMetric II M) : Prop :=
  ∀ (x : M) (d : E →L[ℝ] TangentSpace II x) (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
    Function.Injective d →
    let H := Matrix.of (fun i j => h.inner x (d (e i)) (d (e j)))
    let G := Matrix.of (fun i j => g.inner x (d (e i)) (d (e j)))
    Function.Surjective d ∧ 0 < H.det ∧ 0 < G.det ∧
      riemannianVolumeDensity h g x = Real.sqrt G.det / Real.sqrt H.det

/-- Turn the given derivative into a real tangent basis. Its
determinant factor is common to both physical volume densities. -/
theorem native_disc_volume_ratio (h g : SmoothRiemannianMetric II M) :
    nativeDiscVolumeRatioContract h g := by
  intro x d e hd H G
  let D := LinearEquiv.ofInjectiveOfFinrankEq d.toLinearMap hd rfl
  let b := e.map D
  have hh : 0 < H.det := (MixedTrace.metricGram_posDef h x b).det_pos
  have hg : 0 < G.det := (MixedTrace.metricGram_posDef g x b).det_pos
  exact ⟨D.surjective, hh, hg, (MixedTrace.riemannianVolumeDensity_eq_gram_ratio h g x b).trans
    (Real.sqrt_div hg.le _)⟩

end DifferentialGeometry.PDE.RicciFlow
end
