/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupAnchoredApproximation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalTangentSequence

/-! # A geometric and measured stage of the physical second blowdown -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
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


attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩


/-- One original closed stage simultaneously approximates the measured past of the
steady pole and embeds a majority ball, with a prescribed additional buffer, into
the second dilation of the physical steady metric. -/
structure AnchoredBlowdownStage
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (x₀ : M) (b : P.times) (q : P.flow.Slice b)
    (d : ℝ≥0) (hd : 0 < (d : ℝ)) (u T ε : ℝ) (order : ℕ) where
  lower : ℝ
  slab : FirstBlowupSlab S t p l lower b
  window : lower < (b : ℝ) - T / (d : ℝ)^2
  stage : ℕ
  product_large : T ≤ (d : ℝ) * (l (slab.index stage) : ℝ)
  slice : Ioc lower (b : ℝ)
  slice_time : (d : ℝ)^2 * ((slice : ℝ) - (b : ℝ)) ∈ Ioo (u - ε) u
  mark : S.Space
  comparison : PartialDiffeomorph I₄ I₄ S.Space M ∞
  comparison_mark : comparison mark = x₀
  radius : ℝ
  radius_pos : 0 < radius
  concentration : ENNReal.ofReal (1-ε/2) <
    ((slab.measure slab.rescaled stage).probability slice).toMeasure
      (riemannianClosedBallOf (M := S.Space) (scaleMetric ((d : ℝ)^2) (sq_pos_of_pos hd)
        (slab.metric stage slice)) mark radius)
  control :
    let G := scaleMetric ((d : ℝ)^2) (sq_pos_of_pos hd) (slab.metric stage slice)
    let A := riemannianClosedBallOf G mark (radius + T)
    A ⊆ comparison.source ∧ Nonempty (MapMetricApproximationOn A ε order comparison G
      (scaleMetric ((d : ℝ)^2) (sq_pos_of_pos hd) g))
  distance :
    let hW : Ioc lower (b : ℝ) ⊆ P.times := fun _ hr => hdom (hr.2.trans_lt (P.subset b.2))
    (d : ℝ≥0∞) * fDistance (slab.pair stage) (P.closedPointedPast b q hW slab.greatest) ∅ <
      ENNReal.ofReal ε

set_option maxHeartbeats 750000 in
-- The terminal row and metric restrictions use the same selected original slab and index.
include H hB he in
/-- Select the original index after fixing the second scale, time, order, radius
buffer, and tolerance. The entire selection comes from the measured singularity model. -/
theorem nonempty_anchoredBlowdownStage
    (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
    [∀ n, NeZero (l n)] (hl : Tendsto (fun n => (l n : ℝ)) atTop atTop)
    (hc : FConvergesOnCompactIntervals (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (x₀ : M) (b : P.times) (q : P.flow.Slice b) (d : ℝ≥0) (hd : 0 < (d : ℝ))
    (u T ε : ℝ) (hu : u < 0) (hT : 0 < T) (hε : ε ∈ Ioo (0 : ℝ) 1) (order : ℕ) :
    Nonempty (AnchoredBlowdownStage (g := g) hdom t p l x₀ b q d hd u T ε order) := by
  let c := (d : ℝ)^2
  have hpos : 0 < c := sq_pos_of_pos hd
  let lo := (b : ℝ) + (u-ε)/c
  let hi := (b : ℝ) + u/c
  let a := min (lo-2) ((b : ℝ) - T/c - 1)
  have hlo : a+1 ≤ lo := by dsimp only [a]; linarith [min_le_left (lo-2) ((b : ℝ)-T/c-1)]
  have hh : lo < hi := add_lt_add_right (div_lt_div_of_pos_right (sub_lt_self u hε.1) hpos) _
  have hhi : hi ≤ b := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hu.le hpos.le)
  obtain ⟨B,κ,hκ,s,hs,x,F,hmark,hF,hmass₀,hjet⟩ :=
    H.exists_firstBlowup_anchored_spatial_approximation hB hdom e he t p l hc b q hlo hh hhi x₀
  have hfraction : ENNReal.ofReal (1-ε/2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [hε.2]) |>.mpr (by linarith [hε.1])
  obtain ⟨r,hr,hm⟩ := hmass₀ _ hfraction
  let R := (d : ℝ)*r
  have hR : 0 < R := mul_pos hd hr
  have hlarge := ((hl.comp (B.increasing.comp hκ).tendsto_atTop).eventually_ge_atTop
    (T / (d : ℝ)))
  have hdist := ENNReal.Tendsto.const_mul hF (Or.inr (ENNReal.coe_ne_top (r := d)))
  rw [mul_zero] at hdist
  obtain ⟨n,hn,hmass,hbig,hjets⟩ := ((hdist.eventually_lt_const (ENNReal.ofReal_pos.mpr hε.1)).and
    (hm.and (hlarge.and (hjet c hpos (R+T) (add_pos hR hT).le order ε hε)))).exists
  have ht₁ : u-ε < c*((s : ℝ)-(b : ℝ)) := by
    have h' : (u-ε)/c < (s : ℝ)-(b : ℝ) := by linarith [hs.1]
    simpa only [mul_comm] using (div_lt_iff₀ hpos).mp h'
  have ht₂ : c*((s : ℝ)-(b : ℝ)) < u := by
    have h' : (s : ℝ)-(b : ℝ) < u/c := by linarith [hs.2]
    simpa only [mul_comm] using (lt_div_iff₀ hpos).mp h'
  refine ⟨{
    lower := a
    slab := B
    window := by dsimp only [a]; linarith [min_le_right (lo-2) ((b : ℝ)-T/c-1)]
    stage := κ n
    product_large := by
      change T/(d : ℝ) ≤ (l (B.index (κ n)) : ℝ) at hbig
      exact (div_le_iff₀ hd).mp hbig |>.trans_eq (mul_comm _ _)
    slice := s
    slice_time := ⟨ht₁,ht₂⟩
    mark := x n
    comparison := F n
    comparison_mark := hmark n
    radius := R
    radius_pos := hR
    concentration := ?_
    control := hjets
    distance := hn }⟩
  have hrad := riemannianClosedBallOf_scaleMetric c hpos (B.metric (κ n) s) (x n) r
  dsimp only [c] at hrad
  rw [Real.sqrt_sq hd.le] at hrad
  rwa [hrad]

end BryantBlueprint.SmoothCylindricalModel
