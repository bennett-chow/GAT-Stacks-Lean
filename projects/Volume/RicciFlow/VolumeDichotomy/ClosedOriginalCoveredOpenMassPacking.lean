/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCoveredClockFiberMassBound
import RicciFlow.VolumeDichotomy.ClosedRegularVolumeFromSlicePacking
/-! # Open physical shell mass controlled by the original slice packing -/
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
/-- Every open spacetime set is an admissible volume-packing test on the original
clock fiber. This compares the embedded kernel law to precisely the native regular
points of that set at the stated time, using the same ambient point map. -/
theorem original_covered_open_mass_le_slice_packing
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
    let data := P.original_strict_past_setting full (hdim.symm ▸ conc)
    let reg := regularSpacetime (P := P.originalOpenPairs) data.ordConnected_times
      (P.originalOpenPairs_nontrivial full) data.regularPartsCompatible' none
    let V := P.originalAtlasSliceDomain σ K t n
    let X := CoveredRegularSpacetime R.flow A n
    let native (x : V) := SliceManifold.toSlice (F := R.flow) t.2 x.val
    let μ : Measure _ := R.conjugate.probability t
    let C := ENNReal.ofReal (Real.exp (-W) * (4 * Real.pi * d) ^ (-(n : ℝ)/2))
    ∀ (e : V → X), IsClosedEmbedding e →
      (∀ x, CoveredRegularSpacetime.nativePoint (e x) = (x.val : R.flow.regularPart)) →
      ∀ U : Set X, IsOpen U →
        (μ.comap native).map e U ≤ C * reg.sliceVolume t
          (CoveredRegularSpacetime.nativePoint '' (U ∩ {x | CoveredSpacetime.clock x = t})) := by
  intro R n A data reg V X native μ C e closed point U op
  let ord := data.ordConnected_times none
  let : SigmaCompactSpace (SliceManifold R.flow t n) :=
    SliceManifold.sigmaCompactSpace ord (P.originalOpenPairs_nontrivial full none)
  let j := (Subtype.val : V → SliceManifold R.flow t n)
  have openImage : IsOpen (j '' (e ⁻¹' U)) :=
    V.isOpen.isOpenMap_subtype_val _ (op.preimage closed.continuous)
  have mass := P.original_covered_clock_fiber_mass_le_native_volume hdim full pole conc
    h17 hthree hε good W anchor σ hσ K hd t age e closed point U
  apply mass.trans
  apply mul_le_mul_right _ _
  have comparison := closedRegularSlice_metricVolume_le_packing (F := R.flow)
    ord (P.originalOpenPairs_nontrivial full none) (data.regularPartsCompatible' none) openImage
  apply comparison.trans (reg.sliceVolume_mono ?_)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have same := point x
  have time : CoveredSpacetime.clock (e x) = (t : ℝ) :=
    (congrArg (fun z : R.flow.regularPart => (z.val.time : ℝ)) same).trans x.val.property.1
  exact ⟨e x,⟨hx,time⟩,same⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
