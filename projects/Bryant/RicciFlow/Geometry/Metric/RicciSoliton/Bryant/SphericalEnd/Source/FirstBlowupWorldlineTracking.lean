/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSmoothConvergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupChartMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupTrackedLabels
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupCanonicalWorldline
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSliceCoordinates

/-! # Propagation of fixed physical spatial labels across the entire steady first limit -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff ENNReal NNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))} (hB : IsFiniteTimeBlowupPair S.flow P)
    (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates M (P.flow.restrict hdom))
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
variable {a b : ℝ} (hb : b ∈ P.times) (q : P.flow.Slice ⟨b, hb⟩)
  (hW : Ioc a b ⊆ P.times) (hT : IsGreatest (Ioc a b) b)
local notation "Q" => P.closedPointedPast (Subtype.mk b hb) q hW hT


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "ν" => P.closedPointedPastMeasure (Subtype.mk b hb) q hW hT

/-- The spacetime point with prescribed canonical steady spatial label at a
strictly interior time of the first blowup. -/
def strictPastCanonicalPoint (r : Ioo a b) (X : M) : (Q).flow.SpaceTime := by
  let := H.connected
  exact ⟨⟨r, Ioo_subset_Ioc_self r.2⟩, strictPastSliceEquiv hdom e hb q hW hT _ r.2.2
    (canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady r X)⟩

include H hB he in
/-- Once a first-limit chart worldline has the prescribed physical label, it
keeps that label throughout each of its buffered time intervals. -/
theorem eq_strictPastCanonicalPoint_on_chart (φ : (Q).flow.RegularChart)
    {c d : ℝ} (hw : Icc c d ⊆ interior φ.times) (hd : d < b)
    {X : M} (p₀ : φ.Carrier) (r s : Icc c d)
    (hr : φ.toSpaceTime (p₀, ⟨r, interior_subset (hw r.2)⟩) =
      H.strictPastCanonicalPoint hdom e hb q hW hT
        ⟨r, (φ.times_subset (interior_subset (hw r.2))).1, r.2.2.trans_lt hd⟩ X) :
    φ.toSpaceTime (p₀, ⟨s, interior_subset (hw s.2)⟩) = H.strictPastCanonicalPoint hdom e hb q hW hT
      ⟨s, (φ.times_subset (interior_subset (hw s.2))).1, s.2.2.trans_lt hd⟩ X := by
  let := H.connected
  let Φ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
  let τ (v : Icc c d) : Iio (0 : ℝ) :=
    ⟨v, P.subset (hW (φ.times_subset (interior_subset (hw v.2))))⟩
  let y (v : Icc c d) := (φ.slice ⟨v, interior_subset (hw v.2)⟩ p₀).val
  have hφ : Icc c d ⊆ φ.openTimes := fun z hz => ⟨interior_subset (hw hz),
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (isOpen_interior.mem_nhds (hw hz)) interior_subset)⟩
  have hsync := H.firstBlowup_canonical_worldline hB hdom e he hb q hW hT φ hφ hd p₀ s r
  change (Φ s).symm ((e (τ s)).symm (y s)) = (Φ r).symm ((e (τ r)).symm (y r)) at hsync
  have hr' : y r = e (τ r) (Φ r X) :=
    congrArg Subtype.val (eq_of_heq (SpaceTime.mk.inj hr).2)
  rw [hr', (e (τ r)).symm_apply_apply, (Φ r).symm_apply_apply] at hsync
  apply congrArg (SpaceTime.mk _)
  apply Subtype.ext
  exact ((e (τ s)).symm_apply_eq.mp ((Φ s).symm_apply_eq.mp hsync))

include H hB he in
/-- Along any further subsequence of the original closed flows, convergence of
fixed original spatial labels at one time propagates to every time of the
interior band. The target is the actual canonical steady worldline. -/
theorem firstBlowup_tracks_canonical_worldline
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {c d : ℝ} (hc : a + 1 < c) (hd : d < b) (X : M) (xs : ℕ → S.Space)
    (r s : Icc c d) :
    let v (w : Icc c d) : Ioo a b :=
      ⟨w, (lt_add_one a).trans (hc.trans_le w.2.1), w.2.2.trans_lt hd⟩
    let follows (w : Icc c d) := B.SpatialLabelsConverge
      (C := D.2.2.terminalCorrespondence) (J := {b}) κ xs (fun _ => v w)
      (H.strictPastCanonicalPoint hdom e hb q hW hT (v w) X)
    follows r ↔ follows s := by
  intro v follows
  have hloc : IsLocallyConstant follows := by
    apply (IsLocallyConstant.iff_eventually_eq follows).mpr
    intro w
    let z := H.strictPastCanonicalPoint hdom e hb q hW hT (v w) X
    have hzw : (z.time : ℝ) = (w : ℝ) := rfl
    obtain ⟨_, i, ⟨⟨y, τ⟩, hy⟩⟩ := H.firstBlowup_mem_chart_of_steady hB hdom e he hb q hW hT D z
      (hzw ▸ hc.trans_le w.2.1) (hzw ▸ w.2.2.trans_lt hd)
    let K := D.2.2.chart i
    have ht : (τ : ℝ) = (w : ℝ) :=
      (congrArg (fun z : (Q).flow.SpaceTime => (z.time : ℝ)) hy).trans hzw
    have hwi : (w : ℝ) ∈ interior K.lim.times :=
      ht ▸ K.mem_interior_times D.2.2.setting y τ.2 B.greatest.1 (ht ▸ w.2.2.trans_lt hd)
    have how := (isOpen_interior.inter isOpen_Iio).mem_nhds (x := (w : ℝ))
      ⟨hwi, w.2.2.trans_lt hd⟩
    obtain ⟨k, m, hwm, hnh, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds how
    have hK : Icc k m ⊆ interior K.lim.times := hsub.trans inter_subset_left
    have hmb : m < b := (hsub ⟨hwm.1.trans hwm.2, le_rfl⟩).2
    have hτ : τ = ⟨w, interior_subset (hK hwm)⟩ := Subtype.ext ht
    have hrep : K.lim.toSpaceTime (y, ⟨w, interior_subset (hK hwm)⟩) = z := hτ ▸ hy
    filter_upwards [(continuous_subtype_val.tendsto w).eventually hnh] with w' hw'
    let u : Icc k m := ⟨w, hwm⟩
    let u' : Icc k m := ⟨w', hw'⟩
    have hrep' := H.eq_strictPastCanonicalPoint_on_chart hB hdom e he hb q hW hT
      K.lim hK hmb y u u' hrep
    apply propext
    dsimp only [follows]
    rw [← hrep', show H.strictPastCanonicalPoint hdom e hb q hW hT (v w) X = _ from hrep.symm]
    constructor
    · apply B.spatialLabelsConverge_on_chart K hκ hK hmb y (r := u') (s := u)
      exacts [Eventually.of_forall fun _ => hw', Eventually.of_forall fun _ => hwm,
        tendsto_const_nhds]
    · apply B.spatialLabelsConverge_on_chart K hκ hK hmb y (r := u) (s := u')
      exacts [Eventually.of_forall fun _ => hwm, Eventually.of_forall fun _ => hw',
        tendsto_const_nhds]
  let : PreconnectedSpace (Icc c d) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact (hloc.apply_eq_of_preconnectedSpace r s).to_iff

end BryantBlueprint.SmoothCylindricalModel
