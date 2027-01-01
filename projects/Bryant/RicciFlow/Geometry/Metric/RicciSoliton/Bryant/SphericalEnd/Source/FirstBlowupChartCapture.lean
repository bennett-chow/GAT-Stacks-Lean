/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupBufferedInverse
import RicciFlow.Geometry.Metric.CompactCapture

/-! # Chartwise capture in the ambient metric slice of a first blowup -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric
open RicciFlow.Geometry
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

include H hB he in
/-- On a retained time slice, a fixed ambient neighborhood of a steady chart point
captures all original closed-manifold points in the image of one compact chart set.
The embedded lifts approximate those points uniformly to arbitrary accuracy. -/
theorem firstBlowup_chart_capture
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {B : FirstBlowupSlab S t p l a b}
    {ρ : ℕ → ℕ} {U J : Set ℝ}
    {C : Correspondence (fun o => (B.nativePairs B.rescaled ν ρ o).flow) U}
    (K : ConvergenceChart (B.nativePairs B.rescaled ν ρ) C J)
    (htime : TimewiseTendsto K) {ns : ℕ → ℕ} (hns : StrictMono ns)
    (s : K.lim.times) (hs : (s : ℝ) < b)
    (htw : MetricFlowPair.ConvergesWithinOnCompacts
      (fun o => B.nativePairs B.rescaled ν ρ (o.map ns)) (C.reindex (Option.map ns))
      (J ∪ {(s : ℝ)}))
    (hc : ∀ n, (s : ℝ) ∈ C.commonTimes (some (ns n)) none) (y : K.lim.Carrier) :
    let ι := C.embedding none ⟨s, (hc 0).2⟩
    ∃ δ > 0, ∃ L : Set K.lim.Carrier, IsCompact L ∧ ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ ξ, dist (C.embedding (some (ns n)) ⟨s,(hc n).1⟩ ξ) (ι (K.lim.slice s y)) < δ →
        ∃ z ∈ L, ∃ hn : (s : ℝ) ∈ (K.chart (ns n)).times,
          (K.chart (ns n)).slice ⟨s,hn⟩ (K.toCarrier (ns n) z) = ξ ∧
          dist (C.embedding (some (ns n)) ⟨s,(hc n).1⟩ ξ) (ι (K.lim.slice s z)) < ε := by
  intro ι
  obtain ⟨R,hR,hL,_⟩ :=
    exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (K.lim.metric s) y (univ_mem : (univ : Set K.lim.Carrier) ∈ 𝓝 y)
  let L := riemannianClosedBallOf (K.lim.metric s) y R
  have hy : y ∈ L := by simp [L, riemannianClosedBallOf, riemannianEDistOf_self]
  refine ⟨R/8, by positivity, L,hL,?_⟩
  intro ε hε
  have hsmall : 0 < min ε (R/8) := lt_min hε (by positivity)
  have hU := htime ns hns s s.2 htw (fun tm h => by
    have h' : tm = b := h.unique hT
    simpa only [h'] using hs) L hL (min ε (R/8)) hsmall
  have hcap := hns.tendsto_atTop.eventually
    (H.firstBlowup_buffered_inverse hB hdom e he hb q hW hT K s hs y hR hL)
  filter_upwards [hU,hcap] with n hn hcapt
  obtain ⟨ht,Ψ,_,_,_,_,_,himage⟩ := hcapt
  let σ := fun z : K.lim.Carrier => (K.chart (ns n)).slice ⟨s,ht⟩ (K.toCarrier (ns n) z)
  let j := C.embedding (some (ns n)) ⟨s,(hc n).1⟩
  have hdist (z : K.lim.Carrier) (hz : z ∈ L) :
      dist (j (σ z)) (ι (K.lim.slice s z)) < min ε (R/8) := by
    obtain ⟨_,_,hz'⟩ := hn z hz
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp (by
      simpa only [← edist_dist] using hz')
  intro ξ hξ
  have hξ' : dist (j (σ y)) (j ξ) ≤ R/3 := by
    have htri := dist_triangle (j (σ y)) (ι (K.lim.slice s y)) (j ξ)
    have hy' := (hdist y hy).trans_le (min_le_right ..)
    rw [dist_comm (ι _) (j ξ)] at htri
    change dist (j ξ) (ι _) < R/8 at hξ
    linarith
  have hsξ : ξ.val ∈ riemannianClosedBallOf (B.metric (ρ (ns n)) s) (σ y).val (R/3) := by
    change edist (σ y) ξ ≤ ENNReal.ofReal (R/3)
    rw [← (C.isometry_embedding (some (ns n)) ⟨s,(hc n).1⟩).edist_eq, edist_dist]
    exact ENNReal.ofReal_le_ofReal hξ'
  obtain ⟨z,hz,heq⟩ := himage hsξ
  have hx : σ z = ξ := Subtype.ext heq
  refine ⟨z,hz,ht,hx,?_⟩
  change dist (j ξ) (ι _) < ε
  rw [← hx]
  exact (hdist z hz).trans_le (min_le_left ..)

end BryantBlueprint.SmoothCylindricalModel
