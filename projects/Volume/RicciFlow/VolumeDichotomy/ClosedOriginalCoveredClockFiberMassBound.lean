/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCoveredDistinguishedDensityHeight
import RicciFlow.VolumeDichotomy.ClosedOriginalProbabilityOnCoveredClockFiber
import RicciFlow.VolumeDichotomy.ClosedNativeNonterminalDensityMeasure
/-! # Distinguished mass controlled by ordinary spatial volume on the actual clock fiber -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal
open Topology MeasureTheory DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- The kernel mass on the original embedded clock fiber is bounded by the ordinary
native slice volume with the explicit age-floor constant. The comparison applies to all
subsets of the covered spacetime and requires no full-mass atlas assumption. -/
theorem original_covered_clock_fiber_mass_le_native_volume
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) {d : ℝ} (hd : 0 < d)
    (t : (P.originalOpenPairs none).times) (age : d ≤ 0 - (t : ℝ)) :
    let R := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let A := range fun i => (K i).lim
    let ord := (P.original_strict_past_setting full (hdim.symm ▸ conc)).ordConnected_times none
    letI := SliceManifold.sigmaCompactSpace (F := R.flow) (t := (t : ℝ)) (n := n)
      ord (P.originalOpenPairs_nontrivial full none)
    let V := P.originalAtlasSliceDomain σ K t n
    let j := (Subtype.val : V → SliceManifold R.flow t n)
    let native (x : V) := SliceManifold.toSlice (F := R.flow) t.2 x.val
    let μ : Measure _ := R.conjugate.probability t
    let vol := riemannianVolumeMeasure (𝓡 n) _ (SliceManifold.metric R.flow t n)
    let C := ENNReal.ofReal (Real.exp (-W) * (4 * Real.pi * d) ^ (-(n : ℝ)/2))
    ∀ (e : V → CoveredRegularSpacetime R.flow A n), IsClosedEmbedding e →
      (∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : R.flow.regularPart)) →
      ∀ B, (μ.comap native).map e B ≤ C * vol (j '' (e ⁻¹' B)) := by
  intro R n A ord V j native μ vol C e closed point
  let : SigmaCompactSpace (SliceManifold R.flow t n) :=
    SliceManifold.sigmaCompactSpace ord (P.originalOpenPairs_nontrivial full none)
  let : BorelSpace (SliceManifold R.flow t n) := borelSpace_borelOf _
  let : BorelSpace (CoveredRegularSpacetime R.flow A n) := borelSpace_borelOf _
  let k (x : SliceManifold R.flow t n) := nonterminalDensity ord R.conjugate
    ((x : R.flow.regularPart) : R.flow.SpaceTime)
  let i := SliceManifold.toSlice (F := R.flow) (n := n) t.2
  have ei : MeasurableEmbedding i := SliceManifold.measurableEmbedding_toSlice ord
    (P.originalOpenPairs_nontrivial full none) t.2
  have ej : MeasurableEmbedding j := V.isOpenEmbedding'.measurableEmbedding
  have before : ¬ IsGreatest R.times (t : ℝ) := by
    intro last
    have eq := P.originalOpenPairs_times full none
    have later : (t : ℝ)/2 ∈ R.times := eq.ge (show (t : ℝ)/2 < 0 by linarith)
    have upper := last.2 later
    linarith
  have weighted := comap_toSlice_nonterminal_density ord (P.originalOpenPairs_nontrivial full none)
    R.conjugate t.2 before n
  change μ.comap i = vol.withDensity (fun x => ENNReal.ofReal (k x)) at weighted
  have cap (x : V) : ENNReal.ofReal (k (j x)) ≤ C := by
    have idTime : CoveredSpacetime.clock (e x) = (t : ℝ) :=
      (congrArg (fun z : R.flow.regularPart => (z.val.time : ℝ)) (point x)).trans x.val.property.1
    have bd := P.original_covered_density_le_age_floor hdim full pole conc h17 hthree
      hε good W anchor σ hσ K hd (e x) (idTime.symm ▸ age)
    rw [point] at bd
    exact ENNReal.ofReal_le_ofReal bd
  have dom : μ.comap native ≤ C • vol.comap j := by
    apply Measure.le_iff.mpr
    intro B hB
    change μ.comap (i ∘ j) B ≤ _
    rw [← Measure.comap_comap ej.measurableSet_image' ei.injective ei.measurableSet_image',
      ej.comap_apply,weighted,withDensity_apply _ (ej.measurableSet_image' hB)]
    calc
      _ ≤ ∫⁻ _ in j '' B, C ∂vol :=
        setLIntegral_mono' (ej.measurableSet_image' hB) (fun _ ⟨x,_,eq⟩ => eq ▸ cap x)
      _ = _ := by
        rw [setLIntegral_const,Measure.smul_apply,smul_eq_mul,ej.comap_apply]
  intro B
  rw [closed.measurableEmbedding.map_apply]
  exact (Measure.le_iff'.mp dom _).trans_eq (by rw [Measure.smul_apply,smul_eq_mul,ej.comap_apply])

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
