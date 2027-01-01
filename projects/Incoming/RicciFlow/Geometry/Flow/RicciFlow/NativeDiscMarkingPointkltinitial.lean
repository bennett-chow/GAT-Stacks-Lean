/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltprimitives
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcharttrace
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointminors
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointchartsplit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalkjets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Initial local convergence in one smooth volume -/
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

open CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open scoped ENNReal

private local instance {F : Type*} [NormedAddCommGroup F] : MeasurableSpace F := borel F
private local instance {F : Type*} [NormedAddCommGroup F] : BorelSpace F := ⟨rfl⟩

/-- The bounded upper semicontinuous representative and the supplied
potential in the original gauge. One smooth volume tests local convergence. -/
def nativeDiscPointKltInitial (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [TopologicalSpace V] [T2Space V]
    [SigmaCompactSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V]
    (φ : ℝ → V → ℝ) (u : V → ℝ) : Prop :=
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  UpperSemicontinuous u ∧ (∃ K : ℝ, ∀ x, |u x| ≤ K) ∧
    ∃ q : SmoothRiemannianMetric 𝓘(ℝ, F) V, ∀ C : Set V, IsCompact C →
      Tendsto (fun t => eLpNorm (φ t - u) 1
        ((riemannianVolumeMeasure 𝓘(ℝ, F) V q).restrict C)) (𝓝[>] 0) (𝓝 0)

/-- Recover the chart test by the strictly positive density on a compact
neighborhood. Then every smooth volume gives the same initial convergence. -/
def nativeDiscMarkingPointkltinitialContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type*} [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V]
    [ChartedSpace F V] [IsManifold 𝓘(ℝ, F) ∞ V],
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    (∀ g : SmoothRiemannianMetric 𝓘(ℝ, F) V, ∀ x : V,
      ∃ K ∈ 𝓝 x, IsCompact K ∧ K ⊆ (chartAt F x).source ∧
        let c := extChartAt 𝓘(ℝ, F) x
        ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f : V → ℝ≥0∞, Measurable f →
          (∫⁻ z in c '' K, f (c.symm z) ∂(modelHaar (E := F))) ≤
            B * ∫⁻ y in K, f y ∂(riemannianVolumeMeasure 𝓘(ℝ, F) V g)) ∧
    ∀ (φ : ℝ → V → ℝ) (u : V → ℝ), (∀ᶠ t in 𝓝[>] 0, Continuous (φ t)) →
      nativeDiscPointKltInitial F φ u →
      Measurable u ∧ nativeDiscPointChartTrace F φ u ∧ ∃ K : ℝ, (∀ x, -K ≤ u x) ∧
        ∀ g : SmoothRiemannianMetric 𝓘(ℝ, F) V,
          nativeDiscPointLocalTrace (riemannianVolumeMeasure 𝓘(ℝ, F) V g) φ u K

/-- On a compact piece of a chart the continuous density has a strictly
positive minimum. Its reciprocal controls every nonnegative test, with
no dependence on the time of the test or a bound for its size. -/
theorem native_disc_marking_pointkltinitial :
    nativeDiscMarkingPointkltinitialContract := by
  intro F _ _ _ V _ _ _ _ _
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  have bound (g : SmoothRiemannianMetric 𝓘(ℝ, F) V) (x : V) :
      ∃ K ∈ 𝓝 x, IsCompact K ∧ K ⊆ (chartAt F x).source ∧
        let c := extChartAt 𝓘(ℝ, F) x
        ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f : V → ℝ≥0∞, Measurable f →
          (∫⁻ z in c '' K, f (c.symm z) ∂(modelHaar (E := F))) ≤
            B * ∫⁻ y in K, f y ∂(riemannianVolumeMeasure 𝓘(ℝ, F) V g) := by
    obtain ⟨K, hK, hk, hs⟩ :=
      exists_compact_subset (chartAt F x).open_source (mem_chart_source F x)
    let c := extChartAt 𝓘(ℝ, F) x
    have hsrc : K ⊆ c.source := by
      unfold c
      rwa [extChartAt_source_eq_chartAt_source]
    have hi : MeasurableSet (c '' K) :=
      (hK.image_of_continuousOn ((continuousOn_extChartAt x).mono hsrc)).measurableSet
    obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨x, interior_subset hk⟩
      ((chartDensity_continuousOn g x).mono hs)
    have hp := chartDensity_pos g x (hs hy)
    refine ⟨K, mem_interior_iff_mem_nhds.mp hk, hK, hs, ENNReal.ofReal (chartDensity g x y)⁻¹,
      ENNReal.ofReal_ne_top, ?_⟩
    intro f hf
    rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g x hK hs,
      ← lintegral_indicator hK.measurableSet,
      chartLocalMeasure_lintegral g x (hf.indicator hK.measurableSet),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsub : c '' K ⊆ c.target := image_subset_iff.mpr fun _ ht => c.map_source (hsrc ht)
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hi] with z hz
    have hz' : c.symm z ∈ K := by
      obtain ⟨a, ha, rfl⟩ := hz
      rwa [c.left_inv (hsrc ha)]
    change f (c.symm z) ≤ ENNReal.ofReal (chartDensity g x y)⁻¹ *
      (ENNReal.ofReal (chartDensity g x (c.symm z)) * K.indicator f (c.symm z))
    rw [indicator_of_mem hz', ← mul_assoc]
    apply le_mul_of_one_le_left'
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
    exact ENNReal.one_le_ofReal.mpr ((one_le_inv_mul₀ hp).mpr (hmin hz'))
  refine ⟨bound, ?_⟩
  intro φ u hc h
  obtain ⟨hu, ⟨C, hC⟩, q, hq⟩ := h
  have hm := hu.measurable
  have hl (x : V) : -C ≤ u x := (abs_le.mp (hC x)).1
  have ht : nativeDiscPointChartTrace F φ u := by
    intro x
    obtain ⟨K, hk, hK, hs, B, hb, hB⟩ := bound q x
    refine ⟨K, hk, hK, hs, ?_⟩
    have hp := ENNReal.Tendsto.const_mul (hq K hK) (Or.inr hb)
    rw [mul_zero] at hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hc] with t h
    rw [eLpNorm_one_eq_lintegral_enorm (h.measurable.sub hm).aestronglyMeasurable]
    exact hB _ (h.measurable.sub hm).enorm
  exact ⟨hm, ht, C, hl, fun g =>
    (native_disc_marking_pointcharttrace g).2.2.2 φ u C hc hm hl ht⟩

end DifferentialGeometry.PDE.RicciFlow
end
