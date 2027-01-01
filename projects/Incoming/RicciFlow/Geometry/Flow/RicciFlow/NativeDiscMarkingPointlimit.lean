/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrows

/-! # Gluing one smooth terminal metric with all chart rates -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

/-- Convergence of all tangent pairings and chart derivatives
to a single metric, with a rate on each compact chart set. -/
def nativeDiscPointLimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (T : ℝ) : Prop :=
  (∀ (x : Y) (v w : TangentSpace 𝓘(ℝ, F) x),
    Tendsto (fun t => (g t).inner x v w) (𝓝[<] T) (𝓝 (h.inner x v w))) ∧
  ∀ x : Y, let r := chartAt F x
    let H := fun t => pullbackMetricCoefficients (g t) r.symm
    let Q := pullbackMetricCoefficients h r.symm
    (∀ k : ℕ, TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (H t))
      (iteratedFDeriv ℝ k Q) (𝓝[<] T) r.target ∧
      ∀ V : Set F, IsCompact V → V ⊆ r.target → ∀ σ ∈ Ioo 0 T,
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
          ‖iteratedFDeriv ℝ k Q z - iteratedFDeriv ℝ k (H t) z‖ ≤ B * (T - t)) ∧
    ∀ V : Set F, IsCompact V → V ⊆ r.target → ∀ σ ∈ Ioo 0 T,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V, ‖Q z - H t z‖ ≤ B * (T - t)

/-- The limit fields in the maximal atlas are fixed by the family.
No global terminal metric or rate in physical length is supplied. -/
def nativeDiscMarkingPointlimitContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ),
    (∀ x : Y, let r := chartAt F x
      let H := fun t => pullbackMetricCoefficients (g t) r.symm
      ∃ Q, nativePositiveChart r.target Q ∧ TendstoLocallyUniformlyOn H Q (𝓝[<] T) r.target ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn (fun t => iteratedFDeriv ℝ k (H t))
        (iteratedFDeriv ℝ k Q) (𝓝[<] T) r.target ∧
        ∀ V : Set F, IsCompact V → V ⊆ r.target → ∀ σ ∈ Ioo 0 T,
          ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
            ‖iteratedFDeriv ℝ k Q z - iteratedFDeriv ℝ k (H t) z‖ ≤ B * (T - t)) →
    ∃ h, nativeDiscPointLimit g h T

/-- A chart equality on an open target identifies every derivative.
At order zero the linear isometry removes the empty multilinear slot. -/
theorem native_disc_marking_pointlimit : nativeDiscMarkingPointlimitContract := by
  intro F _ _ _ Y _ _ _ _ _ g T hcharts
  choose Q hQ hlim hr using hcharts
  obtain ⟨h, hconv, heq, _⟩ := native_disc_limit_metric g T Q (fun x => ⟨hQ x, hlim x⟩)
  refine ⟨h, hconv, ?_⟩
  intro x r H G
  have hj (k : ℕ) : EqOn (iteratedFDeriv ℝ k G) (iteratedFDeriv ℝ k (Q x)) r.target := by
    intro z hz
    exact (((heq x).eventuallyEq_of_mem (r.open_target.mem_nhds hz)).iteratedFDeriv ℝ k).eq_of_nhds
  constructor
  · intro k
    refine ⟨((hr x k).1.congr_right (hj k).symm), ?_⟩
    intro V hV hsub σ hσ
    obtain ⟨B, hB, hrate⟩ := (hr x k).2 V hV hsub σ hσ
    refine ⟨B, hB, ?_⟩
    intro t ht z hz
    rw [hj k (hsub hz)]
    exact hrate t ht z hz
  intro V hV hsub σ hσ
  obtain ⟨B, hB, hrate⟩ := (hr x 0).2 V hV hsub σ hσ
  refine ⟨B, hB, ?_⟩
  intro t ht z hz
  have hb := hrate t ht z hz
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at hb
  exact (congrArg (fun w => ‖w - H t z‖ ≤ B * (T - t)) (heq x (hsub hz))).mpr hb

end DifferentialGeometry.PDE.RicciFlow
end
