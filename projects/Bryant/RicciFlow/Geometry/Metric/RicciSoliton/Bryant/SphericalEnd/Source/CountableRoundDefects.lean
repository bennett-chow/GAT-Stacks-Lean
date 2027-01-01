/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MeasuredRoundSeed
import DifferentialGeometry.Geometry.Measure.ChartVolume
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-! # Countable exceptional sets in a measured round seed -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry MeasureTheory Bamler
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure modelHaar)
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint
namespace SphericalEnd

/-- Removing countably many points from the round cylinder leaves a connected set.
Use polar coordinates on punctured four-space with the logarithm of the radius. -/
theorem isPreconnected_round_of_countable_compl {U : Set RoundCylinder} (hU : Uᶜ.Countable) :
    IsPreconnected U := by
  let e : ({0}ᶜ : Set (Euc 4)) ≃ₜ RoundCylinder := (homeomorphUnitSphereProd (Euc 4)).trans
    ((Homeomorph.refl RoundLink).prodCongr Real.expOrderIso.toHomeomorph.symm)
  let A := e ⁻¹' Uᶜ
  let B := insert (0 : Euc 4) (Subtype.val '' A)
  have hB : B.Countable := ((hU.preimage e.injective).image Subtype.val).insert 0
  have hrank : 1 < Module.rank ℝ (Euc 4) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp : 1 < Module.finrank ℝ (Euc 4))
  have hconn := (hB.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  have himg : Subtype.val '' Aᶜ = Bᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ h
      rcases h with heq | ⟨z,hz,hz'⟩
      · exact y.property heq
      · exact hy (Subtype.ext hz' ▸ hz)
    · intro hx
      have hx₀ : x ≠ 0 := fun h => hx (Or.inl h)
      exact ⟨⟨x,hx₀⟩,fun hy => hx (Or.inr ⟨⟨x,hx₀⟩,hy,rfl⟩),rfl⟩
  rw [← himg] at hconn
  have h := (IsInducing.subtypeVal.isPreconnected_image.mp hconn).image e e.continuous.continuousOn
  simpa [A, ← preimage_compl, e.surjective.image_preimage] using h

/-- A countable set in a positive-dimensional manifold has zero Riemannian volume. -/
theorem countable_riemannianVolumeMeasure_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M)
    {Z : Set M} (hZ : Z.Countable) : riemannianVolumeMeasure I M g Z = 0 := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  apply Geometry.Measure.riemannianVolumeMeasure_eq_zero_of_chart_preimages g hZ.measurableSet
  intro p
  apply measure_mono_null _ ((hZ.image (extChartAt I p)).measure_zero (modelHaar (E := E)))
  rintro x ⟨hx,hxt⟩
  exact ⟨_,hx,(extChartAt I p).right_inv hxt⟩

end SphericalEnd
open SphericalEnd PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- A countable complement of the physical chart union suffices to recover the
whole distinguished slice law in the round coordinates, up to an axial translation. -/
theorem EntropyFlatTangent.ae_round_gaussian_of_countable_defects
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {p : (P).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
    (hfull : D.HasFullKernelMeasure) :
    ∀ᵐ t : ℝ, ∀ (ht : t < 0) (θ : (P).flow.Slice ⟨t, ht.le⟩ ≃ RoundCylinder),
      (∀ x y, edist x y = cylinderSliceEDist ⟨t, ht⟩ (θ x) (θ y)) →
      (⋃ j, D.roundChartImage ht θ j)ᶜ.Countable → ∃ a : ℝ,
        @Measure.map _ RoundCylinder _ (borel RoundCylinder) θ
          ((P).conjugate.probability ⟨t,ht.le⟩).toMeasure =
        (riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t,ht⟩)).withDensity
          (fun y => ENNReal.ofReal (roundDensityCeiling E.entropy t *
            Real.exp (-((y.2-a)^2/(4*(-t)))))) := by
  filter_upwards [E.ae_round_gaussian_of_connected_full_volume B D hfull] with t h
  intro ht θ hθ hc
  apply h ht θ hθ (isPreconnected_round_of_countable_compl hc)
  simpa using measure_eq_zero_iff_ae_notMem.mp
    (countable_riemannianVolumeMeasure_eq_zero (cylinderSliceMetric ⟨t,ht⟩) hc)

end BryantBlueprint
