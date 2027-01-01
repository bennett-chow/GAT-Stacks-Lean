/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgaporder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz

/-! # Sharp proper heat estimates on a compact carrier -/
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

/-- Interior reverse variance on a compact flow, with no regularity
of either caloric path at the initial time. -/
def nativeDiscPointCompactVariance {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D) (T : ℝ) : Prop :=
  ∀ s ∈ Ioo 0 T, ∀ u v, nativeInteriorHeat S s T u → nativeInteriorHeat S s T v →
    (∀ r ∈ Ioo s T, ∀ x, u r x ^ 2 ≤ v r x) →
    ∀ t ∈ Ioo s T, ∀ x, 2 * (t - s) * normGradSqFun (S.family.metric t) (u t) x ≤
      v t x - u t x ^ 2

/-- Combine proper compact variance with the actual short and long time caps. -/
def nativeDiscMarkingPointcompactsharpContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D) (T : ℝ),
    Ioo 0 T ⊆ D.regular → IsSolutionOn S →
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let μ := fun t => riemannianVolumeMeasure 𝓘(ℝ, F) Y (S.family.metric t)
    ∀ P, nativeDiscPointHeat S T P →
    nativeDiscPointPeak μ (Module.finrank ℝ F) T P →
      nativeDiscPointCompactVariance S T ∧
      ∀ a ∈ Ioo 0 T, ∃ A K, nativeScalarSmoothing S a T A K

open DifferentialGeometry.Integral.DivergenceTheorem

/-- Take a compact bound only strictly inside the open interval. Fix
the source before selecting either part of the smoothing estimate. -/
theorem native_disc_marking_pointcompactsharp : nativeDiscMarkingPointcompactsharpContract := by
  classical
  intro E _ _ _ M _ _ _ _ _ _ D S T hr hS μ P hp hcap
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨_, hsl, _⟩ := native_disc_marking_pointheat S T hr hS
  constructor
  · intro s hs u v hu hv hj t ht
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let g := S.family.metric
    have hg : Ioo s T ⊆ D.regular := fun _ h => hr ⟨hs.1.trans h.1, h.2⟩
    have hq : ContinuousOn (fun p : ℝ × M => normGradSqFun (g p.1) (u p.1) p.2)
        (Ioo s T ×ˢ (univ : Set M)) :=
      (gradSq_joint g isOpen_Ioo (fun α i j => hS.smoothMetric.chartGramMatrix_contDiffOn
        (G := S.family) hg α i j) (fun r y => u r y) hu.1).continuousOn
    refine native_interior_variance S hS s T hg u v hu hv hj t ht ?_
    intro a ha
    obtain ⟨hl, K, hk, hr⟩ :=
      (hsl a ⟨hs.1.trans ha.1, ha.2.trans ht.2⟩ t ⟨ha.2, ht.2⟩).2 a ⟨le_rfl, ha.2⟩
    have hi : Icc a t ⊆ Ioo s T := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans_lt ht.2⟩
    have hc : ContinuousOn (fun p : ℝ × M =>
        2 * (p.1 - a) * normGradSqFun (g p.1) (u p.1) p.2 + u p.1 p.2 ^ 2)
        (Ioo s T ×ˢ (univ : Set M)) :=
      ((continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const)).mul hq).add
        (hu.1.continuousOn.pow 2)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (hc.mono (prod_mono_left hi))
    refine ⟨K, C, hk, hl, fun r h w => ⟨hr r h w, ?_⟩⟩
    exact (le_abs_self _).trans (hC (r, w) ⟨⟨h.1.le, h.2⟩, mem_univ _⟩)
  intro a ha
  let n := Module.finrank ℝ E
  choose! b hb C K hc hk hbound using hcap
  let A := fun s t => if t < b s then C s / Real.sqrt (t - s) ^ n else K s
  refine ⟨A, K, ?_⟩
  intro s hs
  have hs' : s ∈ Ioo 0 T := ⟨ha.1.trans_le hs.1, hs.2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (hb s hs').2] with t ht
    exact (ite_eq_right (not_lt.mpr ht.1.le)).symm
  · intro t _
    unfold A
    split
    · exact div_nonneg (hc s hs').le (pow_nonneg (Real.sqrt_nonneg _) _)
    exact (hk s hs').le
  intro f
  refine ⟨_, (hp.1 s hs' f).1, ?_, ?_⟩
  · rw [(hp.1 s hs' f).2]
  intro hf t ht x
  unfold A
  split
  · rename_i h
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr ht.1)) n)]
    exact (hbound s hs' f hf).1 t ⟨ht.1, h.le⟩ x
  rename_i h
  exact (hbound s hs' f hf).2 t ⟨le_of_not_gt h, ht.2⟩ x

end DifferentialGeometry.PDE.RicciFlow
end
