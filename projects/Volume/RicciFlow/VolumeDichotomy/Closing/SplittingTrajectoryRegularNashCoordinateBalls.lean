/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.ChartLipschitz
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Metric.Family.LocalEquivalence
import DifferentialGeometry.Geometry.Metric.LocalMetricBallContainment

/-! # Uniform local coordinate control of shrinking metric balls

The chart carrier need not be complete. A local quadratic comparison uses
first-exit control, then the fixed reference chart is Lipschitz.
-/
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal Bundle
namespace RicciFlow.VolumeDichotomy.Closing
open DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A continuous metric family has one coordinate-distance constant for all
small balls at all sufficiently nearby times, relative to the retained band. -/
theorem eventually_extChartAt_shrinking_ball_coordinate_bound
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} {T : ℝ} (hT : T ∈ J)
    (hg : Geometry.Curvature.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 J
      (fun s q => Tensor0SBundle.metricTensorField (I := I) (g s) q)) (p : M) :
    ∃ C : ℝ, 0 < C ∧ ∃ R : ℝ, 0 < R ∧
      ∀ᶠ s in 𝓝[J] T, ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
        ∀ q ∈ riemannianBallOf (g s) p ρ,
          q ∈ (extChartAt I p).source ∧
            dist (extChartAt I p q) (extChartAt I p p) ≤ C * ρ := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let : RegularSpace M := inferInstance
  let : _root_.Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g T).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨(g T).inner, (g T).contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  obtain ⟨L, V, hV, hLip⟩ := exists_lipschitzOnWith_extChartAt (I := I) p
  obtain ⟨r, hr, hcompact, hsub⟩ :=
    Geometry.Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
      (g T) p (inter_mem hV (extChartAt_source_mem_nhds (I := I) p))
  have hcomp := Geometry.Curvature.eventually_metric_comparison_on_compact g
    hg hT hcompact (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)
  let R : ℝ := r / (2 * Real.sqrt 2)
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨((L : ℝ) + 1) * (2 * Real.sqrt 2), by positivity, R, hR, ?_⟩
  filter_upwards [hcomp] with s hs
  intro ρ hρ hρR q hq
  let r' : ℝ := 2 * Real.sqrt 2 * ρ
  have hr' : 0 < r' := by dsimp only [r']; positivity
  have hr'r : r' ≤ r := by
    dsimp only [R] at hρR
    have hh := (le_div_iff₀ (show (0 : ℝ) < 2 * Real.sqrt 2 by positivity)).mp hρR
    dsimp only [r']
    nlinarith
  have hlocal : ∀ z : M, riemannianEDistOf (g T) p z < ENNReal.ofReal r' →
      ∀ v : TangentSpace I z, (g T).inner z v v ≤ 2 * (g s).inner z v v := by
    intro z hz v
    have hzK : z ∈ riemannianClosedBallOf (g T) p r :=
      hz.le.trans (ENNReal.ofReal_le_ofReal hr'r)
    have hh := (hs z hzK v).1
    linarith
  have hp0 : riemannianEDistOf (g T) p p < ENNReal.ofReal (r' / 2) := by
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (half_pos hr')
  have hqin : q ∈ {z : M | riemannianEDistOf (g s) p z <
      ENNReal.ofReal (r' / (2 * Real.sqrt 2))} := by
    have heq : r' / (2 * Real.sqrt 2) = ρ := by
      dsimp only [r']
      field_simp
    change riemannianEDistOf (g s) p q < _
    change riemannianEDistOf (g s) p q < ENNReal.ofReal ρ at hq
    simpa only [heq] using hq
  have hq' : riemannianEDistOf (g T) p q < ENNReal.ofReal r' :=
    (Geometry.Metric.riemannianEDistOf_ball_subset_of_local_quad
      (g T) (g s) p p hr' (by norm_num : (0 : ℝ) < 2) hp0 hlocal) hqin
  have hqK : q ∈ riemannianClosedBallOf (g T) p r :=
    hq'.le.trans (ENNReal.ofReal_le_ofReal hr'r)
  have hpK : p ∈ riemannianClosedBallOf (g T) p r := by
    change riemannianEDistOf (g T) p p ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  refine ⟨(hsub hqK).2, ?_⟩
  have he := hLip (hsub hqK).1 (hsub hpK).1
  have hdist : edist q p = riemannianEDistOf (g T) p q := by
    rw [IsRiemannianManifold.out (I := I), riemannianEDist_comm]
    rfl
  rw [hdist] at he
  have hqreal : (riemannianEDistOf (g T) p q).toReal ≤ r' :=
    (ENNReal.toReal_lt_of_lt_ofReal hq').le
  have he' : dist (extChartAt I p q) (extChartAt I p p) ≤
      (L : ℝ) * (riemannianEDistOf (g T) p q).toReal := by
    have hfin := ne_top_of_lt hq'
    have hh := ENNReal.toReal_le_toReal (edist_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) |>.mpr he
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul,
      ENNReal.coe_toReal] using hh
  calc
    dist (extChartAt I p q) (extChartAt I p p) ≤
        (L : ℝ) * (riemannianEDistOf (g T) p q).toReal := he'
    _ ≤ (L : ℝ) * r' := mul_le_mul_of_nonneg_left hqreal L.coe_nonneg
    _ ≤ ((L : ℝ) + 1) * (2 * Real.sqrt 2) * ρ := by
      dsimp only [r']
      nlinarith [show (0 : ℝ) ≤ 2 * Real.sqrt 2 * ρ by positivity]

end RicciFlow.VolumeDichotomy.Closing
