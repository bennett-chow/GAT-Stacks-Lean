/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.IntervalNeighborhood
import RicciFlow.Bamler.Volume.TransportSliceVolume
import RicciFlow.Geometry.Flow.RicciFlow.Interval

/-!
# Transport-slice volume on an arbitrary Ricci flow time interval

Every queried slice is compared on one admitted closed restriction. The
same actual kernel, Riemannian volume, slice metric and original entropy
reference are retained, as is the closed-scale value zero at zero past
duration. No common closed slab for the whole neighborhood is required.

These are general-interval versions of the approved actual-Ricci corrected
edition of Bamler I, arXiv:2008.07093v3, `Thm_parab_time_slice_vol`. They do
not assert the literal printed super-Ricci statement. Its discrepancy and
the remaining ambient conventions are recorded separately.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem interval_slice_bounds
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    (p : TimePoint M J) {r A Tminus Tplus α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hα : 0 < α)
    (hpast : p.2.1 - (Tminus + α) * r ^ 2 ∈ J)
    (hn : 0 < Module.finrank ℝ E) (t : J) (A' : ℝ) :
    (sliceVolume g t.1).real
        {y : M | (y, t) ∈ transportNeighborhoodOn g K hK hJ p
          (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)} ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
        Real.exp ((Function.update
          (fun τ => pointedNashEntropy g K (p.2.1 - τ) p.2.1 p.1) 0 0)
          (Tminus * r ^ 2)) * r ^ Module.finrank ℝ E ∧
    (letI : PseudoMetricSpace M := (g t.1).toPseudoMetricSpace
     (sliceVolume g t.1).real
        (Metric.thickening (A' * r)
          {y : M | (y, t) ∈ transportNeighborhoodOn g K hK hJ p
            (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)}) ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) (A + max 0 A') Tminus Tplus α *
        Real.exp ((Function.update
          (fun τ => pointedNashEntropy g K (p.2.1 - τ) p.2.1 p.1) 0 0)
          (Tminus * r ^ 2)) * r ^ Module.finrank ℝ E) := by
  let L := p.2.1 - (Tminus + α) * r ^ 2
  let a := min L t.1
  let b := max p.2.1 t.1
  have hLp : L < p.2.1 := by
    dsimp only [L]
    exact sub_lt_self _ (mul_pos (add_pos_of_nonneg_of_pos hTm hα) (sq_pos_of_pos hr))
  have haL : a ≤ L := min_le_left _ _
  have hat : a ≤ t.1 := min_le_right _ _
  have hpb : p.2.1 ≤ b := le_max_left _ _
  have htb : t.1 ≤ b := le_max_right _ _
  have hab : a < b := (haL.trans_lt hLp).trans_le hpb
  have haJ : a ∈ J := by
    rcases le_total L t.1 with h | h
    · simpa only [a, min_eq_left h] using hpast
    · simpa only [a, min_eq_right h] using t.2
  have hbJ : b ∈ J := by
    rcases le_total p.2.1 t.1 with h | h
    · simpa only [b, max_eq_right h] using t.2
    · simpa only [b, max_eq_left h] using p.2.2
  have hsub : Icc a b ⊆ J := hJ.out haJ hbJ
  let D := RealTimeInterval.closed a b hab.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S :=
    (hflow.mono hsub).isSolutionOn (D := D) (uniqueDiffOn_Icc hab)
  have hg : MetricFamilyLocallySmoothOn g a b :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hsub
  have hKclosed : IsEvolvingHeatKernel g a b K := hK a b hab hsub
  let p' : SlabPoint M a b := ⟨p.1, ⟨p.2.1, (haL.trans_lt hLp).le, hpb⟩⟩
  let t' : Icc a b := ⟨t.1, hat, htb⟩
  have hsource : a ≤ p'.2.1 - Tminus * r ^ 2 := by
    change a ≤ p.2.1 - Tminus * r ^ 2
    have hLsource : L ≤ p.2.1 - Tminus * r ^ 2 := by
      dsimp only [L]
      nlinarith only [mul_nonneg hα.le (sq_nonneg r)]
    exact haL.trans hLsource
  have hslice :
      {y : M | (y, t) ∈ transportNeighborhoodOn g K hK hJ p
        (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)} =
      {y : M | (y, t') ∈ transportNeighborhood g K hKclosed p'
        (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)} := by
    ext y
    exact Iff.of_eq (congrArg (fun U : Set (SlabPoint M a b) => (y, t') ∈ U)
      (transportNeighborhoodOn_preimage g K hK hJ hsub hKclosed p'
        (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2) hsource))
  constructor
  · rw [hslice]
    exact volume_transportNeighborhood_slice_le_entropy S hS hKclosed hg
      (fun _ ht => ht) (fun _ ht => ht) p' hr hA hTm hα haL hn t'
  · let : PseudoMetricSpace M := (g t.1).toPseudoMetricSpace
    rw [hslice]
    exact volume_thickening_transportNeighborhood_slice_le_entropy S hS hKclosed hg
      (fun _ ht => ht) (fun _ ht => ht) p' hr hA hTm hα haL hn t' A'

/-- Every admitted slice has the same entropy-normalized volume bound on
an arbitrary time interval, including zero past duration and times outside
the numerical neighborhood window. The latter slices are empty. -/
theorem volume_transportNeighborhoodOn_slice_le_entropy
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    (p : TimePoint M J) {r A Tminus Tplus α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hα : 0 < α)
    (hpast : p.2.1 - (Tminus + α) * r ^ 2 ∈ J)
    (hn : 0 < Module.finrank ℝ E) (t : J) :
    (sliceVolume g t.1).real
        {y : M | (y, t) ∈ transportNeighborhoodOn g K hK hJ p
          (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)} ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
        Real.exp ((Function.update
          (fun τ => pointedNashEntropy g K (p.2.1 - τ) p.2.1 p.1) 0 0)
          (Tminus * r ^ 2)) * r ^ Module.finrank ℝ E :=
  (interval_slice_bounds hJ hflow hK p hr hA hTm hα hpast hn t 0).1

/-- Thickening uses the actual metric at the queried slice, the identical
kernel and the original entropy reference. The radius parameter may be any
real number; only its positive part enlarges the dimensional coefficient. -/
theorem volume_thickening_transportNeighborhoodOn_slice_le_entropy
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    (p : TimePoint M J) {r A Tminus Tplus α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 ≤ Tminus) (hα : 0 < α)
    (hpast : p.2.1 - (Tminus + α) * r ^ 2 ∈ J)
    (hn : 0 < Module.finrank ℝ E) (t : J) (A' : ℝ) :
    letI : PseudoMetricSpace M := (g t.1).toPseudoMetricSpace
    (sliceVolume g t.1).real
        (Metric.thickening (A' * r)
          {y : M | (y, t) ∈ transportNeighborhoodOn g K hK hJ p
            (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)}) ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) (A + max 0 A') Tminus Tplus α *
        Real.exp ((Function.update
          (fun τ => pointedNashEntropy g K (p.2.1 - τ) p.2.1 p.1) 0 0)
          (Tminus * r ^ 2)) * r ^ Module.finrank ℝ E :=
  (interval_slice_bounds hJ hflow hK p hr hA hTm hα hpast hn t A').2

/-- Positive past duration gives exactly the raw pointed Nash entropy at
the original source time, without a later-reference substitution. -/
theorem volume_transportNeighborhoodOn_slice_le_entropy_of_pos_past
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    (p : TimePoint M J) {r A Tminus Tplus α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 < Tminus) (hα : 0 < α)
    (hpast : p.2.1 - (Tminus + α) * r ^ 2 ∈ J)
    (hn : 0 < Module.finrank ℝ E) (t : J) :
    (sliceVolume g t.1).real
        {y : M | (y, t) ∈ transportNeighborhoodOn g K hK hJ p
          (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)} ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) A Tminus Tplus α *
        Real.exp (pointedNashEntropy g K (p.2.1 - Tminus * r ^ 2) p.2.1 p.1) *
          r ^ Module.finrank ℝ E := by
  have h := volume_transportNeighborhoodOn_slice_le_entropy hJ hflow hK p
    (Tplus := Tplus) hr hA hTm.le hα hpast hn t
  simpa only [Function.update_of_ne (mul_pos hTm (sq_pos_of_pos hr)).ne'] using h

/-- The positive-past thickening variant retains the same actual slice
metric and original entropy as the corresponding unthickened estimate. -/
theorem volume_thickening_transportNeighborhoodOn_slice_le_entropy_of_pos_past
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hJ : OrdConnected J) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    (p : TimePoint M J) {r A Tminus Tplus α : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hTm : 0 < Tminus) (hα : 0 < α)
    (hpast : p.2.1 - (Tminus + α) * r ^ 2 ∈ J)
    (hn : 0 < Module.finrank ℝ E) (t : J) (A' : ℝ) :
    letI : PseudoMetricSpace M := (g t.1).toPseudoMetricSpace
    (sliceVolume g t.1).real
        (Metric.thickening (A' * r)
          {y : M | (y, t) ∈ transportNeighborhoodOn g K hK hJ p
            (A * r) (Tminus * r ^ 2) (Tplus * r ^ 2)}) ≤
      transportSliceVolumeConstant (Module.finrank ℝ E) (A + max 0 A') Tminus Tplus α *
        Real.exp (pointedNashEntropy g K (p.2.1 - Tminus * r ^ 2) p.2.1 p.1) *
          r ^ Module.finrank ℝ E := by
  let : PseudoMetricSpace M := (g t.1).toPseudoMetricSpace
  have h := volume_thickening_transportNeighborhoodOn_slice_le_entropy hJ hflow hK p
    (Tplus := Tplus) hr hA hTm.le hα hpast hn t A'
  simpa only [Function.update_of_ne (mul_pos hTm (sq_pos_of_pos hr)).ne'] using h

end RicciFlow.Bamler.Volume
