/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime
import RicciFlow.Bamler.Volume.NoncollapseInterval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius

/-! # Uniform curvature jets throughout a short first-stage time cylinder -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Regularity
open Metric DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Integral.Measure RicciFlow.Bamler.Volume
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

/-- A fixed backward buffer in the first slab gives curvature derivative bounds
whose constants are independent of the retained time, finite stage, and base point. -/
theorem exists_uniform_curvatureJet_bound_of_radius {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (hτr : τ ≤ r ^ 2) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Ioc a b), a < (s : ℝ) - τ → ∀ n (x : S.Space),
      ENNReal.ofReal r < curvatureRadius (B.solution n) x s →
        curvDerivNorm m (B.metric n s) x ≤ C := by
  let K := r⁻¹ ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  let bound := shiLocalUniformBound (Module.finrank ℝ (Euc 4)) m (K * (τ / 4))
    (((r/2)/(4 * Real.exp ((Module.finrank ℝ (Euc 4) : ℝ)^2*K*τ))) *
      Real.sqrt K / (4 * Real.exp ((Module.finrank ℝ (Euc 4) : ℝ)^2*K*(τ/4))))
    * K / Real.sqrt (τ/4)^m
  refine ⟨max 0 bound,le_max_left ..,?_⟩
  intro s hs n x hx
  let c := (s : ℝ)-τ
  have hc : a < c := hs
  have hcs : c < (s : ℝ) := sub_lt_self _ hτ
  have hsub : Icc c (s : ℝ) ⊆ B.interval.carrier := fun _ h => ⟨hc.trans_le h.1,h.2.trans s.2.2⟩
  have hreg : Ioo c (s : ℝ) ⊆ B.interval.regular := fun _ h => ⟨hc.trans h.1,h.2.trans_le s.2.2⟩
  have h := isCurvatureRadius_of_lt (B.solution n) hr hx
  have hcurv (t : ℝ) (ht : t ∈ Icc c (s : ℝ)) (y : S.Space)
      (hy : y ∈ riemannianClosedBallOf (B.metric n s) x (r/2)) :
      curvDerivNormSq 0 (B.metric n t) y ≤ K^2 := by
    have habs : |t-(s : ℝ)| ≤ r^2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [ht.1,show c = (s : ℝ)-τ from rfl]
    have hd : riemannianEDistOf (B.metric n s) x y < ENNReal.ofReal r :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hr).le).mpr
        (half_lt_self hr))
    exact Real.sqrt_le_iff.mp (show curvDerivNorm 0 (B.metric n t) y ≤ K from
      h.2 t (hsub ht) habs y hd) |>.2
  have hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn (B.solution n).base.metric
      B.interval.carrier := B.ricci n
  have hS : IsSolutionOn (B.solution n) :=
    hflow.isSolutionOn_of_ordConnected ordConnected_Ioc hcs hsub
  have hcomp := (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
    (B.metric n s) x (r/2)).isCompact
  have hshi := shi_curvDerivNorm_on_terminal_ball (B.solution n) hS hcs hK (half_pos hr)
    hsub hreg x hcomp hcurv m s ⟨by linarith,le_rfl⟩ x
    (show x ∈ riemannianClosedBallOf (B.metric n s) x _ by
      simp [riemannianClosedBallOf,riemannianEDistOf_self])
  have hdiff : (s : ℝ)-c = τ := by dsimp [c]; ring
  rw [hdiff] at hshi
  exact le_trans hshi (le_max_right 0 bound)


/-- A high radius at one retained time supplies all-order spatial curvature bounds over
a uniform short forward time interval, without any restriction on geometry elsewhere. -/
theorem exists_uniform_forward_jets_of_radius {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ C : ℕ → ℝ, ∀ (s : Ioc a b), a + 1 < (s : ℝ) →
      ∀ (v : Ioc a b), (v : ℝ) ∈ Icc (s : ℝ) (s + δ) → ∀ n (x : S.Space),
      ENNReal.ofReal r < curvatureRadius (B.solution n) x s →
        ∀ m, curvDerivNorm m (B.metric n v) x ≤ C m := by
  classical
  let δ := min (r^2/136) 1
  let τ := min ((r/2)^2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hτ : 0 < τ := lt_min (sq_pos_of_pos (half_pos hr)) (by norm_num)
  choose C _ hC using B.exists_uniform_curvatureJet_bound_of_radius
    (half_pos hr) hτ (min_le_left ..)
  refine ⟨δ,hδ,min_le_right ..,C,?_⟩
  intro s hs v hv n x hx m
  apply hC m v (by linarith [min_le_right ((r/2)^2) (1/2:ℝ),hv.1]) n x
  have hreg : interior B.interval.carrier ⊆ B.interval.regular := by
    change interior (Ioc a b) ⊆ Ioo a b
    rw [interior_Ioc]
  have ha : a < (s : ℝ)-1 := by linarith
  have hS : IsSolutionOn (B.solution n) :=
    (B.ricci n).isSolutionOn_of_ordConnected ordConnected_Ioc (sub_lt_self (s : ℝ) zero_lt_one)
      (fun _ hv => ⟨ha.trans_le hv.1,hv.2.trans s.2.2⟩)
  have h := curvatureRadius_le_add_sqrt_time (B.solution n) hS ordConnected_Ioc hreg
    v.2 s.2 x
  have hfg : Module.finrank ℝ (Euc 4) = 4 := by simp [Euc]
  rw [hfg] at h
  have he : Real.sqrt (2*((4:ℝ)^2+1)*|(v : ℝ)-s|) ≤ r/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(half_pos hr).le,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]
    linarith [min_le_left (r^2/136) 1, hv.2, sq_nonneg r]
  by_contra! hbad
  have h' := hx.trans_le (h.trans (add_le_add hbad (ENNReal.ofReal_le_ofReal he)))
  rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le,add_halves] at h'
  exact lt_irrefl _ h'

end BryantBlueprint.FirstBlowupSlab
