/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointordinary
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Initial potential convergence in the actual metric volumes -/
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

open scoped ENNReal

private local instance {F : Type*} [NormedAddCommGroup F] : MeasurableSpace F := borel F
private local instance {F : Type*} [NormedAddCommGroup F] : BorelSpace F := ⟨rfl⟩

/-- One compact coordinate neighborhood per point, using unweighted model Haar measure. -/
def nativeDiscPointChartTrace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    (Φ : ℝ → V → ℝ) (u : V → ℝ) : Prop :=
  ∀ x : V, ∃ K ∈ 𝓝 x, IsCompact K ∧ K ⊆ (chartAt F x).source ∧
    let c := extChartAt 𝓘(ℝ, F) x
    Tendsto (fun t => ∫⁻ z in c '' K, ‖Φ t (c.symm z) - u (c.symm z)‖ₑ
      ∂(modelHaar (E := F))) (𝓝[>] 0) (𝓝 0)

/-- One density bound works for every Borel test on a compact chart piece.
Consequently the initial trace holds in every smooth reference volume. -/
def nativeDiscMarkingPointcharttraceContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type*} [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V]
    [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V] (g : SmoothRiemannianMetric 𝓘(ℝ, F) V),
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    let μ := riemannianVolumeMeasure 𝓘(ℝ, F) V g
    Measure.IsOpenPosMeasure μ ∧ IsLocallyFiniteMeasure μ ∧
    (∀ x : V, ∀ K : Set V, IsCompact K → K ⊆ (chartAt F x).source →
      let c := extChartAt 𝓘(ℝ, F) x
      ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f : V → ℝ≥0∞, Measurable f →
        (∫⁻ y in K, f y ∂μ) ≤ B * ∫⁻ z in c '' K, f (c.symm z) ∂(modelHaar (E := F))) ∧
    ∀ (Φ : ℝ → V → ℝ) (u : V → ℝ) (K₀ : ℝ),
      (∀ᶠ t in 𝓝[>] 0, Continuous (Φ t)) → Measurable u → (∀ x, -K₀ ≤ u x) →
      nativeDiscPointChartTrace F Φ u → nativeDiscPointLocalTrace μ Φ u K₀

/-- A compact piece sees only a bounded continuous density. Assemble the
pieces by compact induction before taking the initial limit. -/
theorem native_disc_marking_pointcharttrace :
    nativeDiscMarkingPointcharttraceContract := by
  intro F _ _ _ V _ _ _ _ _ g
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let μ := riemannianVolumeMeasure 𝓘(ℝ, F) V g
  have bound (x : V) (K : Set V) (hK : IsCompact K) (hs : K ⊆ (chartAt F x).source) :
      let c := extChartAt 𝓘(ℝ, F) x
      ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f : V → ℝ≥0∞, Measurable f →
        (∫⁻ y in K, f y ∂μ) ≤ B * ∫⁻ z in c '' K, f (c.symm z) ∂(modelHaar (E := F)) := by
    let c := extChartAt 𝓘(ℝ, F) x
    have hsrc : K ⊆ c.source := by
      unfold c
      rwa [extChartAt_source_eq_chartAt_source]
    have hi : MeasurableSet (c '' K) :=
      (hK.image_of_continuousOn ((continuousOn_extChartAt x).mono hsrc)).measurableSet
    obtain ⟨C, hC⟩ := (hK.image_of_continuousOn
      ((chartDensity_continuousOn g x).mono hs)).bddAbove
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
    intro f hf
    unfold μ
    rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g x hK hs,
      ← lintegral_indicator hK.measurableSet,
      chartLocalMeasure_lintegral g x (hf.indicator hK.measurableSet),
      ← lintegral_indicator hi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := c.target)) le_rfl)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target (I := 𝓘(ℝ, F)) x)]
      with z hz
    change ENNReal.ofReal (chartDensity g x (c.symm z)) * K.indicator f (c.symm z) ≤
      ENNReal.ofReal C * (c '' K).indicator (fun z => f (c.symm z)) z
    by_cases h : c.symm z ∈ K
    · have hz' : z ∈ c '' K := ⟨c.symm z, h, c.right_inv hz⟩
      rw [indicator_of_mem h, indicator_of_mem hz']
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ h))) _
    · rw [indicator_of_notMem h, mul_zero]
      exact zero_le
  refine ⟨riemannianVolumeMeasure_isOpenPosMeasure g,
    riemannianVolumeMeasure_isLocallyFiniteMeasure g, bound, ?_⟩
  intro Φ u K₀ hc hu hl ht
  refine ⟨ae_of_all _ hl, ?_⟩
  intro K hK
  let f := fun t x => ‖Φ t x - u x‖ₑ
  have hlim : Tendsto (fun t => ∫⁻ x in K, f t x ∂μ) (𝓝[>] 0) (𝓝 0) := by
    refine hK.induction_on (p := fun A =>
      Tendsto (fun t => ∫⁻ x in A, f t x ∂μ) (𝓝[>] 0) (𝓝 0)) ?_ ?_ ?_ ?_
    · simp
    · intro A B h hB
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
        (fun _ => bot_le) (fun _ => lintegral_mono' (Measure.restrict_mono h le_rfl) le_rfl)
    · intro A B hA hB
      have hab := hA.add hB
      rw [add_zero] at hab
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hab
        (fun _ => bot_le) (fun t => lintegral_union_le (f t) A B)
    · intro x _
      obtain ⟨A, hA, ha, hs, hlim⟩ := ht x
      refine ⟨A, mem_nhdsWithin_of_mem_nhds hA, ?_⟩
      obtain ⟨B, hb, hB⟩ := bound x A ha hs
      have hp := ENNReal.Tendsto.const_mul hlim (Or.inr hb)
      rw [mul_zero] at hp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [hc] with t h
      exact hB (f t) (h.measurable.sub hu).enorm
  apply hlim.congr'
  filter_upwards [hc] with t h
  exact (eLpNorm_one_eq_lintegral_enorm (h.measurable.sub hu).aestronglyMeasurable).symm

end DifferentialGeometry.PDE.RicciFlow
end
