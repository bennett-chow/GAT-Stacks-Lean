/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalCompletion

/-! # Proper completions and a common lower volume bound -/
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

/-- At every proper time the original volume has the same total mass
after completion. Ball volumes have a common lower modulus after any
fixed positive restart, including at points outside the regular set. -/
def nativeDiscPointProperCompact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V] [SigmaCompactSpace V] [PreconnectedSpace V]
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (T : ℝ) : Prop :=
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  ∀ a ∈ Ioo 0 T, ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico a T,
    let μ := riemannianVolumeMeasure 𝓘(ℝ, F) V (h t)
    let : PseudoMetricSpace V := (h t).toPseudoMetricSpace
    letI : MeasurableSpace (Completion V) := borel _
    let ν := μ.map (fun x : V => (x : Completion V))
    IsFiniteMeasure μ ∧ CompactSpace (Completion V) ∧ ν univ = μ univ ∧
      ∀ y : Completion V, ∀ r : ℝ, 0 < r → r ≤ 1 →
        ENNReal.ofReal (c * r ^ (2 * (Module.finrank ℝ F : ℝ))) ≤
          ν (Metric.eball y (ENNReal.ofReal r))

/-- Only the Laplacian cost at the time of the slice is needed.
There is no requirement of uniform convergence of the cutoffs in time. -/
def nativeDiscMarkingPointpropercompactContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [PreconnectedSpace V] {I : RealTimeInterval}
    (A : SolutionOn (I := 𝓘(ℝ, F)) (M := V) I) (T : ℝ),
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    let g := A.family.metric
    let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) V (g t)
    (∀ t ∈ Ioo 0 T, IsFiniteMeasure (μ t)) →
    (∀ t ∈ Ioo 0 T, slabLogLaplacian A t 0) →
    (∀ a ∈ Ioo 0 T, ∃ q S : ℝ, 1 < q ∧ 0 < S ∧ q / (q - 1) = Module.finrank ℝ F ∧
      ∀ t ∈ Ico a T, ∀ u : V → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ u → HasCompactSupport u →
        (∫ x, |u x| ^ (2 * q) ∂μ t) ^ (1 / q) ≤
          S * ((∫ x, normGradSqFun (g t) u x ∂μ t) + ∫ x, u x ^ 2 ∂μ t)) →
    nativeDiscPointProperCompact g T

open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost gradient_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation

/-- Choose the common Sobolev constants first. At each time, exhaust the
carrier with the logarithmic tests before applying the volume recurrence. -/
theorem native_disc_marking_pointpropercompact : nativeDiscMarkingPointpropercompactContract := by
  intro F _ _ _ V _ _ _ _ _ _ I A T g μ hvol hlog hs a ha
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  obtain ⟨q, S, hq, hS, hd, hsob⟩ := hs a ha
  refine ⟨(5 * S) ^ (-(q / (q - 1))) * (2 : ℝ) ^ (-(2 * q / (q - 1) ^ 2)),
    by positivity, ?_⟩
  intro t ht
  have ht' : t ∈ Ioo 0 T := ⟨ha.1.trans_le ht.1, ht.2⟩
  have hμ : IsFiniteMeasure (μ t) := hvol t ht'
  obtain ⟨L, K, hL, hp, hΔ⟩ := hlog t ht'
  have h0 := hΔ 0 (by simp)
  rw [add_zero] at h0
  let χ := logCut L
  have hc := logCut_support L hp
  have hb (i : ℕ) (x : V) : χ i x ∈ Icc (0 : ℝ) 1 :=
    (cutoff_spec i).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have he : Tendsto (fun i => ∫ x, normGradSqFun (g t) (χ i) x ∂μ t) atTop (𝓝 0) := by
    have hk : Tendsto (fun i : ℕ => 2 * K / ((i : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun i : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun i => integral_nonneg (normGradSqFun_nonneg (g t) (χ i)))
      (fun i => ?_) hk
    obtain ⟨hi, hi'⟩ := lap_cost (g t) L i (hc i) K h0
    exact (gradient_cost (g t) (χ i) (hc i) (hb i) hi).2.trans hi'
  obtain ⟨hcomp, hm, hv⟩ := Geometry.Measure.compact_intrinsic_completion_of_ae_core_sobolev
    (g t) hS hq (fun i x => χ i x) (fun i => ⟨(χ i).contMDiff, hc i⟩) hb
    (Eventually.of_forall fun x => tendsto_cutoff (-L x)) he (hsob t ht)
  refine ⟨hμ, hcomp, hm, fun y r hr hr' => ?_⟩
  have hpow : 2 * q / (q - 1) = 2 * (Module.finrank ℝ F : ℝ) := by
    rw [mul_div_assoc, hd]
  rw [← hpow]
  exact hv y r hr hr'

end DifferentialGeometry.PDE.RicciFlow
end
