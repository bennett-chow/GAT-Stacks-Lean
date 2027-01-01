/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundWindowMarkedSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalHeatBallMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MovingPoleBallCapture
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalMovingChart
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTimewise

/-! # Earlier round coordinates and heat concentration for moving physical poles -/
noncomputable section
open Set Filter MeasureTheory Real Bamler DifferentialGeometry Manifold Metric
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
local notation "P" => ofConjugateHeatFlowSupport μ

/-- All converging charts and the physical mark belong to the same atlas. -/
structure RadiusAtlas.MarkedRoundWindowSlice (D : B.RadiusAtlas p) (s : Iio (0 : ℝ))
    (q : RoundLink) where
  equiv : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨s,show (s : ℝ) ≤ 0 from s.2.le⟩ ≃ RoundCylinder
  dist_eq : ∀ x y, edist x y = cylinderSliceEDist s (equiv x) (equiv y)
  Index : Type
  index : Index → D.chartIndex
  nonempty : ∀ j, Nonempty (D.chart (index j)).lim.Carrier
  interior : ∀ j, (s : ℝ) ∈ interior (D.chart (index j)).lim.times
  covers : ∀ y, ∃ j m, equiv ((D.chart (index j)).lim.slice ⟨s,interior_subset (interior j)⟩ m) = y
  markedIndex : Index
  label : (D.chart (index markedIndex)).lim.Carrier
  centered : equiv ((D.chart (index markedIndex)).lim.slice
    ⟨s,interior_subset (interior markedIndex)⟩ label) = (q,0)

variable (D : B.RadiusAtlas p)

/-- Along a refinement of any prescribed subsequence there is a single earlier round slice
at which an actual physical chart label captures a specified fraction of each moving row. -/
theorem RadiusAtlas.exists_captured_round_window_slice
    {a b u v : ℝ} (hb : b < 0) (huv : u < v) (hband : Icc u v ⊆ Ioo a b)
    (hround : ∀ᵐ t : ℝ, ∀ (ht : t ∈ Ioo a b),
      ∃ θ : (P).flow.Slice ⟨t, (ht.2.trans hb).le⟩ ≃ RoundCylinder,
        ∀ y z, edist y z = cylinderSliceEDist ⟨t, ht.2.trans hb⟩ (θ y) (θ z))
    (z : (P).flow.SpaceTime) (hv : v < z.time)
    (xs : ∀ j, (B.subsequencePairs D.index (some j)).flow.SpaceTime)
    (hx : D.terminalCorrespondence.PointConvergesWithin (fun o => (extend z xs o).time)
      (fun o => (extend z xs o).point) {0})
    (q : RoundLink) {D₀ η : ℝ} (hD : 1 ≤ D₀) (hη : 0 < η) {ns : ℕ → ℕ} (hns : StrictMono ns) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ s : Iio (0 : ℝ), (s : ℝ) ∈ Icc u v ∧
      ∃ A : D.MarkedRoundWindowSlice s q, ∀ᶠ k in atTop,
        let n := ns (κ k)
        let i := D.index n
        let t := (xs n).time
        let K := D.chart (A.index A.markedIndex)
        ∃ hs : (s : ℝ) ∈ physicalWindow i, ∃ hst : (⟨s,hs⟩ : physicalWindow i) < t,
          let g := (B.originalSolution i).base.metric
          let τ := (t : ℝ) - s
          let G := scaleMetric τ⁻¹ (inv_pos.mpr (sub_pos.mpr hst)) (g s)
          let y := B.chartPointAt K n s A.label
          1 - D₀⁻¹ - η ≤ (conjugateKernelMeasure g (B.normalizedKernel i) t (xs n).point.val s).real
            (riemannianBallOf G y (3 * sqrt (D₀ * ((bamlerHn 4 : ℝ) * ((z.time : ℝ)-s))) /
              sqrt τ)) := by
  classical
  let T := fun o => (extend z xs o).time
  let x := fun o => (extend z xs o).point
  have hd : 0 < bamlerHn 4 := by change 0 < ((4-1:ℕ):ℝ)*Real.pi^2/2+4; positivity
  let C := D.terminalCorrespondence
  let S' := D.setting.comp_strictMono hns
  obtain ⟨σ,hσ,E,_,_,_,hnull,_,_,hwise⟩ :=
    S'.converges.exists_subsequence_timewise (S'.ordConnected none)
  let ψ := ns ∘ σ
  have hψ := hns.comp hσ
  have htimes (t : ℝ) (ht : t ∈ Icc u v) : t ∈ Iic (0 : ℝ) :=
    ((hband ht).2.trans hb).le
  obtain ⟨k,hk,hcap⟩ := exists_ae_earlier_physical_ball_capture C T x hx
    (D.setting.hConcentrated none) hd (fun t ht => ⟨htimes t ht,ht.2.trans_lt hv⟩)
    (fun t ht => htimes t ht) (ns := ψ) hψ
  have hgood := (D.ae_exists_covered_marked_slice_of_round_window hb hround).and
    (hcap.and (measure_eq_zero_iff_ae_notMem.mp hnull))
  obtain ⟨s,hs,hrnd,hcap',hout⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Icc u v) ≠ 0 by simp [Real.volume_Icc,huv])
    (ae_restrict_of_ae hgood)
  have hs₀ : s < 0 := (hband hs).2.trans hb
  obtain ⟨m,_,hsm,Hm⟩ := hcap' hs
  obtain ⟨e,he,hdist,ι,i,hne,hi,hcover⟩ := hrnd (hband hs) m q
  obtain ⟨j,l,hl⟩ := hcover (q,0)
  let A : D.MarkedRoundWindowSlice ⟨s,hs₀⟩ q :=
    ⟨e,hdist,ι,i,hne,hi,hcover,j,l,hl⟩
  let K := D.chart (i j)
  have heqm : K.lim.slice ⟨s,interior_subset (hi j)⟩ l = m := e.injective (hl.trans he.symm)
  let r := sqrt (D₀ * ((bamlerHn 4 : ℝ) * ((z.time : ℝ) - s)))
  have hr : 0 < r := sqrt_pos.mpr (mul_pos (zero_lt_one.trans_le hD)
    (mul_pos (by exact_mod_cast hd) (sub_pos.mpr (hs.2.trans_lt hv))))
  have hclose := (K.comp hns).timewise_tendsto S' σ hσ s (interior_subset (hi j))
    (hwise s ⟨hs₀.le,hout⟩) (fun _ ht => (ht.unique isGreatest_Iic).symm ▸ hs₀)
    {l} isCompact_singleton r hr
  refine ⟨σ ∘ k,hσ.comp hk,⟨s,hs₀⟩,hs,A,?_⟩
  filter_upwards [hsm,Hm D₀ hD η hη,hk.tendsto_atTop.eventually hclose] with c hc hmass hnear
  obtain ⟨hn,htC,hdist'⟩ := hnear l (mem_singleton _)
  let n := ψ (k c)
  let y := (K.chart n).slice ⟨s,hn⟩ (K.toCarrier n l)
  have hclose' : dist (C.embedding none ⟨s,htC.2⟩ m)
      (C.embedding (some n) ⟨s,htC.1⟩ y) ≤ r := by
    rw [dist_comm,← heqm]
    exact (edist_lt_ofReal.mp hdist').le
  have hmass' := hmass hc.1 hc.2 y hclose'
  refine ⟨hc.1.1,hc.1.2,?_⟩
  have htransfer := B.supported_ball_mass_at_heat_scale (D.index n)
    ⟨s,hc.1.1⟩ (xs n).time hc.1.2 (xs n).point y (3*r)
  let g := (B.originalSolution (D.index n)).base.metric
  let τ := ((xs n).time : ℝ)-s
  let G := scaleMetric τ⁻¹ (inv_pos.mpr (sub_pos.mpr hc.1.2)) (g s)
  let ν := conjugateKernelMeasure g (B.normalizedKernel (D.index n)) (xs n).time (xs n).point.val s
  change 1-D₀⁻¹-η ≤ ν.real (riemannianBallOf G (B.chartPointAt K n s l) (3*r / sqrt τ))
  rw [B.chartPointAt_of_mem K n hn l]
  exact hmass'.trans_eq htransfer
end BryantBlueprint.PhysicalSourceSlabs
