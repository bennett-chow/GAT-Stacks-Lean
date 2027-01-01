/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupMovingWorldline
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupMarkedLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRetainedTracking
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessTools

/-! # Global first spatial comparisons aligned with the actual canonical flow -/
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

open Bamler.MetricFlowPair DifferentialGeometry.PDE.RicciFlow
attribute [local instance] PointedRiemannianManifold.topology
include H hB he in
/-- A global pointed smooth comparison furnished by the retained slice can be
chosen in the measured first-flow marking. Its original closed spatial labels,
including labels moving in the limit manifold, track the corresponding true
canonical steady points at arbitrary buffered evaluation times. -/
theorem firstBlowup_exists_parabolic_spatial_marking
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {q₀ : (Q).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q₀)
    {ns : ℕ → ℕ} (hns : StrictMono ns) (s : Ioc a b) (hs : (s : ℝ) < b) (hsa : a + 1 < (s : ℝ))
    (ht : ∀ n, (s : ℝ) ∈ D.2.2.terminalCorrespondence.commonTimes (some (ns n)) none)
    (htw : ConvergesWithinOnCompacts (fun o => B.nativePairs B.rescaled ν D.1 (o.map ns))
      (D.2.2.terminalCorrespondence.reindex (Option.map ns)) ({b} ∪ {(s : ℝ)}))
    (x₀ : M) (m : ∀ n, (ofConjugateHeatFlowSupport
      (B.measure B.rescaled (D.1 (ns n)))).flow.Slice s) :
    let C := D.2.2.terminalCorrespondence
    let E := strictPastSliceEquiv hdom e hb q hW hT s hs
    let j (n : ℕ) := C.embedding (some (ns n)) ⟨s, (ht n).1⟩
    let j₀ := C.embedding none ⟨s, (ht 0).2⟩
    Tendsto (fun n => j n (m n)) atTop (𝓝 (j₀ (E x₀))) →
    (∀ R : ℝ, 0 ≤ R →
      (∃ r > 0, ∀ᶠ n in atTop, ∀ ξ ∈ Metric.closedBall (m n) R,
        ENNReal.ofReal r < curvatureRadius (B.solution (D.1 (ns n))) ξ.val s) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ ξ ∈ Metric.closedBall (m n) R,
        ∃ z ∈ Metric.closedBall (E x₀) (R + 2), dist (j n ξ) (j₀ z) < ε) →
    ∃ L : B.MarkedSpatialLimit (D.1 ∘ ns) s (fun n => (m n).val) g x₀,
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
        ∀ (x : L.limit.limit.M) (xs : ℕ → L.limit.limit.M), Tendsto xs atTop (𝓝 x) →
        ∀ (v : Ioo a b), a + 1 < (v : ℝ) → ∀ ss : ℕ → Ioo a b,
          Tendsto (fun n => (ss n : ℝ)) atTop (𝓝 (v : ℝ)) →
          letI := H.connected
          let X := (canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady s).symm
            (L.identification x)
          B.SpatialLabelsConverge (C := C) (J := {b})
            (ns ∘ L.limit.subseq ∘ θ ∘ κ) (fun n => L.limit.maps.map (θ (κ n)) (xs n)) ss
            (H.strictPastCanonicalPoint hdom e hb q hW hT v X) := by
  let := H.connected
  intro C E j j₀ hm hball
  obtain ⟨L, θ, hθ, hseq⟩ := H.exists_markedSpatialLimit_with_sequential_alignment
    hdom e he hb q hW hT (D.1 ∘ ns) s hs x₀ j₀ (C.isometry_embedding _ _) j
    (fun n => C.isometry_embedding _ _) m hm hball
  refine ⟨L, θ, hθ, fun κ hκ x xs hx v hv ss hss => ?_⟩
  let subseq := L.limit.subseq ∘ θ ∘ κ
  let k := ns ∘ subseq
  let X := (canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady s).symm (L.identification x)
  let labels (n : ℕ) := L.limit.maps.map (θ (κ n)) (xs n)
  let src : Ioo a b := ⟨s, s.2.1, hs⟩
  let z := H.strictPastCanonicalPoint hdom e hb q hW hT src X
  have hsub : StrictMono subseq := L.limit.strictMono.comp (hθ.comp hκ)
  have hk : StrictMono k := hns.comp hsub
  have hze : z.point = E (L.identification x) :=
    congrArg E ((canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady s).apply_symm_apply _)
  obtain ⟨i, y, left, right, hK, _, hwin, _, hrep⟩ :=
    H.firstBlowup_exists_canonical_chart_window hB hdom e he hb q hW hT D src hsa X
  let K := D.2.2.chart i
  have hsp : K.lim.slice ⟨s, interior_subset (hK hwin)⟩ y = E (L.identification x) :=
    (eq_of_heq (SpaceTime.mk.inj (hrep ⟨s, hwin⟩)).2).trans hze
  have ha := B.spatialLabelsConverge_of_ambient_slice K (D.2.2.timewise i) hk src
    (interior_subset (hK hwin)) y (htw.comp_tendsto hsub.tendsto_atTop) (fun n => ht (subseq n))
    labels (by rw [hsp]; exact hseq κ hκ x xs hx)
  rw [hrep ⟨s, hwin⟩] at ha
  let c := min (s : ℝ) (v : ℝ)
  let d := max (s : ℝ) (v : ℝ)
  have hs₀ : (s : ℝ) ∈ Icc c d := ⟨min_le_left .., le_max_left ..⟩
  have hv₀ : (v : ℝ) ∈ Icc c d := ⟨min_le_right .., le_max_right ..⟩
  exact H.firstBlowup_tracks_at_moving_times hB hdom e he hb q hW hT D hk (lt_min hsa hv)
    (max_lt hs v.2.2) X labels ⟨s, hs₀⟩ ⟨v, hv₀⟩ hss ha

end BryantBlueprint.SmoothCylindricalModel
