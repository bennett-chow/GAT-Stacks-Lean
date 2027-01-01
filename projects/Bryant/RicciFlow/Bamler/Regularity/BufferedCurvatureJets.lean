/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadiusTime
import RicciFlow.Bamler.Volume.NoncollapseInterval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall

/-! # Two-sided control of curvature jets from the radius at a marked clock -/

noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Bamler.Volume
open scoped Topology NNReal ENNReal ContDiff Manifold
namespace RicciFlow.Bamler.Regularity
universe u
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : NeZero (Module.finrank ℝ E₄) := ⟨by simp ⟩

/-- A fixed backward buffer in an open-left closed-flow slab gives curvature derivative bounds
whose constants are independent of the retained time, finite stage, and base point. -/
theorem exists_buffered_curvature_jet_bound {r τ : ℝ}
    (hr : 0 < r) (hτ : 0 < τ) (hτr : τ ≤ r ^ 2) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℝ) (hab : a < b)
      (S : SolutionOn (I := I₄) (M := M) (.openClosed a b b ⟨hab, le_rfl⟩)),
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric (Ioc a b) →
      ∀ (s : Ioc a b), a < (s : ℝ) - τ → ∀ (x : M),
      ENNReal.ofReal r < curvatureRadius S x s →
        curvDerivNorm m (S.base.metric s) x ≤ C := by
  let K := r⁻¹ ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  let bound := shiLocalUniformBound (Module.finrank ℝ E₄) m (K * (τ / 4))
    (((r/2)/(4 * Real.exp ((Module.finrank ℝ E₄ : ℝ)^2*K*τ))) *
      Real.sqrt K / (4 * Real.exp ((Module.finrank ℝ E₄ : ℝ)^2*K*(τ/4))))
    * K / Real.sqrt (τ/4)^m
  refine ⟨max 0 bound,le_max_left ..,?_⟩
  intro a b hab S hflow s hs x hx
  let c := (s : ℝ)-τ
  have hc : a < c := hs
  have hcs : c < (s : ℝ) := sub_lt_self _ hτ
  have hsub : Icc c (s : ℝ) ⊆ (RealTimeInterval.openClosed a b b ⟨hab, le_rfl⟩).carrier :=
    fun _ h =>
    ⟨hc.trans_le h.1,h.2.trans s.2.2⟩
  have hreg : Ioo c (s : ℝ) ⊆ (RealTimeInterval.openClosed a b b ⟨hab, le_rfl⟩).regular :=
    fun _ h =>
    ⟨hc.trans h.1,h.2.trans_le s.2.2⟩
  have h := isCurvatureRadius_of_lt S hr hx
  have hcurv (t : ℝ) (ht : t ∈ Icc c (s : ℝ)) (y : M)
      (hy : y ∈ riemannianClosedBallOf (S.base.metric s) x (r/2)) :
      curvDerivNormSq 0 (S.base.metric t) y ≤ K^2 := by
    have habs : |t-(s : ℝ)| ≤ r^2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [ht.1,show c = (s : ℝ)-τ from rfl]
    have hd : riemannianEDistOf (S.base.metric s) x y < ENNReal.ofReal r :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hr).le).mpr
        (half_lt_self hr))
    exact Real.sqrt_le_iff.mp (show curvDerivNorm 0 (S.base.metric t) y ≤ K from
      h.2 t (hsub ht) habs y hd) |>.2
  have hS : IsSolutionOn S :=
    hflow.isSolutionOn_of_ordConnected ordConnected_Ioc hcs hsub
  have hcomp := (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
    (S.base.metric s) x (r/2)).isCompact
  have hshi := shi_curvDerivNorm_on_terminal_ball S hS hcs hK (half_pos hr)
    hsub hreg x hcomp hcurv m s ⟨by linarith,le_rfl⟩ x
    (show x ∈ riemannianClosedBallOf (S.base.metric s) x _ by
      simp [riemannianClosedBallOf,riemannianEDistOf_self])
  have hdiff : (s : ℝ)-c = τ := by dsimp [c]; ring
  rw [hdiff] at hshi
  exact le_trans hshi (le_max_right 0 bound)


/-- Every fixed positive curvature radius gives one two-sided time interval and
a constant for each derivative order, uniformly for all closed original flows
and all points whose reference time stays a unit after the left boundary. -/
theorem exists_two_sided_curvature_jets_of_radius {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), δ ≤ 1/2 ∧ ∃ C : ℕ → ℝ, ∀ (a b : ℝ) (hab : a < b)
      (S : SolutionOn (I := I₄) (M := M) (.openClosed a b b ⟨hab, le_rfl⟩)),
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric (Ioc a b) →
      ∀ (s : Ioc a b), a + 1 < (s : ℝ) → ∀ (v : Ioc a b), |(v : ℝ)-s| ≤ δ →
      ∀ x, ENNReal.ofReal r < curvatureRadius S x s →
        ∀ m, curvDerivNorm m (S.base.metric v) x ≤ C m := by
  classical
  let δ := min (r^2/136) (1/2)
  let τ := min ((r/2)^2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hτ : 0 < τ := lt_min (sq_pos_of_pos (half_pos hr)) (by norm_num)
  choose C _ hC using exists_buffered_curvature_jet_bound (M := M)
    (half_pos hr) hτ (min_le_left ..)
  refine ⟨δ,hδ,min_le_right ..,C,?_⟩
  intro a b hab S hflow s hs v hv x hx m
  apply hC m a b hab S hflow v (by
    linarith [min_le_right ((r/2)^2) (1/2:ℝ), (abs_le.mp hv).1,
      min_le_right (r^2/136) (1/2:ℝ)]) x
  let J := RealTimeInterval.openClosed a b b ⟨hab, le_rfl⟩
  have hreg : interior J.carrier ⊆ J.regular := by
    change interior (Ioc a b) ⊆ Ioo a b
    rw [interior_Ioc]
  have ha : a < (s : ℝ)-1 := by linarith
  have hS : IsSolutionOn S :=
    hflow.isSolutionOn_of_ordConnected ordConnected_Ioc (sub_lt_self (s : ℝ) zero_lt_one)
      (fun _ hv => ⟨ha.trans_le hv.1,hv.2.trans s.2.2⟩)
  have h := curvatureRadius_le_add_sqrt_time S hS ordConnected_Ioc hreg v.2 s.2 x
  have hfg : Module.finrank ℝ E₄ = 4 := by simp
  rw [hfg] at h
  have he : Real.sqrt (2*((4:ℝ)^2+1)*|(v : ℝ)-s|) ≤ r/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(half_pos hr).le,?_⟩
    linarith [hv.trans (min_le_left (r^2/136) (1/2:ℝ))]
  by_contra! hbad
  have h' := hx.trans_le (h.trans (add_le_add hbad (ENNReal.ofReal_le_ofReal he)))
  rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le, add_halves] at h'
  exact lt_irrefl _ h'

end RicciFlow.Bamler.Regularity
