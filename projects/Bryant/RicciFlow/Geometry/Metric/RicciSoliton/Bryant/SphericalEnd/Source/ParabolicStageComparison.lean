/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicHeatCenterStage
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedParabolic
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalPhysicalFlows

/-! # Actual times, metrics and conjugate rows of the spatial comparison -/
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
    {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times)

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact


open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩




open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

namespace AnchoredBlowdownStage
variable {hdom} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n))
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (htan : P.IsTangentFlowAlong b q Q d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0))
  (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))

local notation "R" => physicalSequence A htan hT hε hzero

/-- The actual twice-rescaled closed metric at every physical clock value. -/
theorem physicalMetric_eq_stage (n : ℕ) (r : ℝ) :
    (R).physicalMetricFamily n r = scaleMetric ((d n : ℝ)^2) (sq_pos_of_pos (hd n))
      ((A n).slab.metric (A n).stage ((b : ℝ)+r/(d n : ℝ)^2)) := by
  let i := (A n).index
  have ht : ((R).physicalPoleTime n : ℝ) + r/(R).metricDilation n =
      (t i : ℝ) + ((b : ℝ)+r/(d n : ℝ)^2)/(l i : ℝ)^2 := by
    rw [(R).coe_physicalPoleTime]
    change (t i : ℝ) + (b : ℝ)/(l i : ℝ)^2 + r/((d n : ℝ)*(l i : ℝ))^2 = _
    have hl : (l i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne _)
    field_simp [(hd n).ne',hl]
    ring
  ext x v w
  change (scaleMetric _ _ (S.solution.family.metric
    (((R).physicalPoleTime n : ℝ) + r/(R).metricDilation n))).inner x v w = _
  simp only [ht,FirstBlowupSlab.metric,rescaledMetricFamily,scaleMetric_inner]
  rw [show (R).metricDilation n = ((d n : ℝ)*(l i : ℝ))^2 by rfl,mul_pow,mul_assoc]

variable [T3Space M] [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯} (H : SmoothCylindricalModel g f)

/-- At the same fixed physical labels, every retained curvature derivative differs
by less than the original dimensionless tolerance in twice-rescaled units. The steady
time is based at the selected moving slice, as is the spatial comparison. -/
theorem scaled_curvature_tracking (K : ℕ → Set M) (htrack : ∀ n,
      (A n).TracksPhysicalCurvature H hdom (K n)) (n : ℕ) (he : 0 < ε n) :
    letI := H.connected
    let G := canonicalMetricFamily g (-f) 0 H.complete H.steady
    let rad := ((A n).radius + T n)/(d n : ℝ)
    let good := fun z (y : M) => ∀ r ∈ Icc (-(T n)) (-(ε n)), ∀ j ≤ order n,
      |curvDerivNorm j ((R).physicalMetricFamily n r) z - curvDerivNorm j
        (scaleMetric ((d n : ℝ)^2) (sq_pos_of_pos (hd n))
          (G ((r-sliceTime A n)/(d n : ℝ)^2))) y| < ε n
    (∀ z ∈ riemannianClosedBallOf ((A n).slab.metric (A n).stage (A n).slice) (A n).mark rad,
      z ∈ (A n).comparison.source ∧ good z ((A n).comparison z)) ∧
      (∀ y ∈ K n ∪ riemannianClosedBallOf g (x₀ n) rad,
        y ∈ (A n).comparison.target ∧ good ((A n).comparison.symm y) y) := by
  let := H.connected
  let Ψ := canonicalFlowDiffeomorph g (-f) 0 H.complete H.steady
  let G := canonicalMetricFamily g (-f) 0 H.complete H.steady
  let s : ℝ := (A n).slice
  let c := (d n : ℝ)^2
  have hc : 0 < c := sq_pos_of_pos (hd n)
  have hr (z : S.Space) (y : M)
      (hh : ∀ v ∈ Icc ((b : ℝ)-T n/c) ((b : ℝ)-ε n/c), ∀ j ≤ order n,
        |curvDerivNorm j ((A n).slab.metric (A n).stage v) z -
          curvDerivNorm j g (Ψ v ((Ψ s).symm y))| < ε n * (min 1 (d n : ℝ))^(order n+2))
      (r : ℝ) (hr : r ∈ Icc (-(T n)) (-(ε n))) (j : ℕ) (hj : j ≤ order n) :
      |curvDerivNorm j ((R).physicalMetricFamily n r) z - curvDerivNorm j
        (scaleMetric c hc (G ((r-sliceTime A n)/c))) y| < ε n := by
    let v := (b : ℝ)+r/c
    have hv : v ∈ Icc ((b : ℝ)-T n/c) ((b : ℝ)-ε n/c) := by
      simpa only [mem_Icc,v,sub_eq_add_neg,← neg_div,add_le_add_iff_left] using
        And.intro (div_le_div_of_nonneg_right hr.1 hc.le) (div_le_div_of_nonneg_right hr.2 hc.le)
    have ht : (r-sliceTime A n)/c = v-s := by
      dsimp only [sliceTime,c,v,s]
      field_simp [(hd n).ne']
      ring
    have hact : Ψ (v-s) y = Ψ v ((Ψ s).symm y) := by
      have h := SteadyTranslation.action g (-f) H.complete H.steady s (v-s) ((Ψ s).symm y)
      change Ψ (v-s) (Ψ s ((Ψ s).symm y)) = Ψ (s + (v-s)) ((Ψ s).symm y) at h
      simpa only [Diffeomorph.apply_symm_apply,show s + (v-s) = v by ring] using h
    have hg : curvDerivNorm j (G (v-s)) y = curvDerivNorm j g (Ψ v ((Ψ s).symm y)) := by
      rw [show G (v-s) = _ from steady_canonical_metric_pullback g f H.complete H.steady (v-s),
        Diffeomorph.pullbackMetricCross_eq_localPullMetric,curvDerivNorm_localPullMetric,hact]
    rw [physicalMetric_eq_stage,ht,curvDerivNorm_scaleMetric,curvDerivNorm_scaleMetric,hg]
    change |curvDerivNorm j ((A n).slab.metric (A n).stage v) z /
      (c * Real.sqrt c ^ j) - curvDerivNorm j g (Ψ v ((Ψ s).symm y)) / (c * Real.sqrt c ^ j)| < _
    rw [← sub_div,abs_div,abs_of_pos (mul_pos hc (pow_pos (Real.sqrt_pos.mpr hc) _)),
      div_lt_iff₀ (mul_pos hc (pow_pos (Real.sqrt_pos.mpr hc) _))]
    have hmin : 0 ≤ min 1 (d n : ℝ) := le_min zero_le_one (hd n).le
    have hpow := (pow_le_pow_of_le_one hmin (min_le_left ..)
      (Nat.add_le_add_right hj 2)).trans (pow_le_pow_left₀ hmin (min_le_right ..) (j+2))
    apply (hh v hv j hj).trans_le (mul_le_mul_of_nonneg_left _ he.le)
    simpa only [c,Real.sqrt_sq (hd n).le,pow_add,mul_comm] using hpow
  have h := htrack n
  exact ⟨fun z hz => ⟨(h.1 z hz).1,hr _ _ (h.1 z hz).2⟩,
    fun y hy => ⟨(h.2 y hy).1,hr _ _ (h.2 y hy).2⟩⟩

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
