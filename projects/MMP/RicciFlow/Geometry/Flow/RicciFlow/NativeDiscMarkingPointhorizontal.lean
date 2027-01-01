/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointisopositive
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgaporder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCompactTwist
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # Horizontal bounds in the original speed normalization -/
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

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ConvexLogCutoff

open GromovHausdorff
open scoped ENNReal

/-- Keep the physical volume formula and both delayed comparisons in the
original gauge, with one density for the whole evolution. -/
def nativeDiscPointHorizontal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {U : Type*} [TopologicalSpace U] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ U] [T2Space U] [SigmaCompactSpace U]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U) (ν : ℝ → C^∞⟮𝓘(ℝ, F), U; ℝ⟯)
    (B : Form F U 2) (T : ℝ) : Prop :=
  ∃ (b : SmoothRiemannianMetric 𝓘(ℝ, F) U) (W : U → ℝ), (∀ x, 0 < W x) ∧
    (∀ t ∈ Ioo 0 T, ∀ x, ν t x = 2 * Real.log (riemannianVolumeDensity b (g t) x / W x)) ∧
    ∀ s ∈ Ioo 0 T, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Ico s T, ∀ x,
      riemannianVolumeDensity b (g t) x ≤ C * W x ∧
      ∀ v : TangentSpace 𝓘(ℝ, F) x, c * B x ![v, J x v] ≤ (g t).inner x v v

/-- Undo a smooth static speed shift on the compact resolution, without
any lower bound for the adapted density near the omitted set. -/
def nativeDiscMarkingPointhorizontalContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] (U : TopologicalSpace.Opens Y) [T2Space U] [SigmaCompactSpace U]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U) (ν : ℝ → C^∞⟮𝓘(ℝ, F), U; ℝ⟯)
    (B : Form F U 2) (T : ℝ) (b : SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (W : U → ℝ) (σ : Y → ℝ), Continuous σ → (∀ x, 0 < W x) →
    (∀ t ∈ Ioo 0 T, ∀ x, Real.exp (-(ν t x / 2)) * riemannianVolumeDensity b (g t) x = W x) →
    (∀ s ∈ Ioo 0 T, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Ico s T, ∀ x,
      riemannianVolumeDensity b (g t) x ≤ C * (Real.exp (σ x.val / 2) * W x) ∧
      ∀ v : TangentSpace 𝓘(ℝ, F) x, c * B x ![v, J x v] ≤ (g t).inner x v v) →
      nativeDiscPointHorizontal g ν B T

/-- The moving determinant gives a single weight in the original normalization.
Bound the static shift on the compact model before choosing the delay. -/
theorem native_disc_marking_pointhorizontal : nativeDiscMarkingPointhorizontalContract := by
  intro F _ _ _ Y _ _ _ _ U _ _ g ν B T b W σ hσ hw hdet hd
  refine ⟨b, W, hw, ?_, ?_⟩
  · intro t ht x
    have he : riemannianVolumeDensity b (g t) x / W x = Real.exp (ν t x / 2) := by
      apply (div_eq_iff (hw x).ne').mpr
      rw [← hdet t ht x, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [he, Real.log_exp]
    ring
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hσ.div_const 2).rexp.continuousOn)
  intro s hs
  obtain ⟨c, C, hc, hC, h⟩ := hd s hs
  refine ⟨c, C * max 1 K, hc, mul_pos hC (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro t ht x
  refine ⟨(h t ht x).1.trans ?_, (h t ht x).2⟩
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hw x).le
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hb : ‖Real.exp (σ x.val / 2)‖ ≤ K := hK x.val (mem_univ _)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb
  exact hb.trans (le_max_right _ _)

end DifferentialGeometry.PDE.RicciFlow
end
