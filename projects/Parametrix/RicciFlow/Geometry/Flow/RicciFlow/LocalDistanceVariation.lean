/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.UpperSupport
import DifferentialGeometry.Geometry.Comparison.DistanceFamily
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Analysis.Calculus.DiniSupport
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm

/-!
# Distance variation from curvature near the two endpoints

The short and long estimates use only the two endpoint balls. Differentiable
upper supports handle cut-locus times. The integrated estimate uses regularity
only on the open time interval and actual distance continuity on its closure.
-/
set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Extinction.Families
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- Backward actual distance is continuous on a closed time interval. Completeness
and coefficient continuity suffice; there is no global curvature hypothesis. -/
theorem continuousOn_backward_distance {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T a b : ℝ} (hcarrier : Icc (T - b) (T - a) ⊆ D.carrier)
    (hcomplete : ∀ t ∈ Icc (T - b) (T - a), RiemannianMetricComplete (S.base.metric t))
    (x y : M) :
    ContinuousOn (fun s => (riemannianEDistOf (S.base.metric (T - s)) x y).toReal)
      (Icc a b) := by
  have hc := continuousOn_riemannianEDistOf S.base.metric ordConnected_Icc
    (hS.smoothMetric.metricTensor_cont.mono hcarrier) hcomplete x
  have hpair : ContinuousOn (fun s : ℝ => (T - s, y)) (Icc a b) :=
    ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn
  have he : ContinuousOn (fun s => riemannianEDistOf (S.base.metric (T - s)) x y)
      (Icc a b) := hc.comp hpair
        (fun s hs => ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, mem_univ y⟩)
  exact ENNReal.continuousOn_toReal.comp he (fun s _ => riemannianEDistOf_ne_top _ x y)

variable [NeZero (Module.finrank ℝ E)]

/-- One actual differentiable upper support with the exact short/long bound.
Equality at separation 2r uses the long branch. -/
theorem exists_upper_support_distance_endpoint_ricci {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T τ K r : ℝ} (ht : T - τ ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric (T - τ)))
    (hK : 0 ≤ K) (hr : 0 < r) (x y : M)
    (hRic : ∀ z : M, ∀ w : TangentSpace I z,
      (riemannianEDistOf (S.base.metric (T - τ)) x z < ENNReal.ofReal r ∨
       riemannianEDistOf (S.base.metric (T - τ)) y z < ENNReal.ofReal r) →
      ricciTensor (S.base.metric (T - τ)) z w w ≤
        ((Module.finrank ℝ E : ℝ) - 1) * K * (S.base.metric (T - τ)).inner z w w) :
    ∃ φ : ℝ → ℝ, ∃ d : ℝ,
      φ τ = (riemannianEDistOf (S.base.metric (T - τ)) x y).toReal ∧
      (fun s => (riemannianEDistOf (S.base.metric (T - s)) x y).toReal) ≤ᶠ[𝓝[>] τ] φ ∧
      HasDerivAt φ d τ ∧
      d ≤ if (riemannianEDistOf (S.base.metric (T - τ)) x y).toReal < 2 * r then
        2 * ((Module.finrank ℝ E : ℝ) - 1) * K * r else
        2 * ((Module.finrank ℝ E : ℝ) - 1) * ((2 / 3 : ℝ) * K * r + 1 / r) := by
  split_ifs with hs
  · exact exists_upper_support_riemannianEDistOf_of_lt_two_mul S hS ht hcomplete hK hr x y hs hRic
  · exact exists_upper_support_riemannianEDistOf_of_two_mul_le S hS ht hcomplete hr x y
      (le_of_not_gt hs) hRic

/-- A common bound for both endpoint-ball support estimates controls the actual
upper-right Dini derivative, without assuming differentiability of distance. -/
theorem upperRightDiniLE_distance_endpoint_ricci {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T τ K r C : ℝ} (ht : T - τ ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric (T - τ)))
    (hK : 0 ≤ K) (hr : 0 < r) (x y : M)
    (hRic : ∀ z : M, ∀ w : TangentSpace I z,
      (riemannianEDistOf (S.base.metric (T - τ)) x z < ENNReal.ofReal r ∨
       riemannianEDistOf (S.base.metric (T - τ)) y z < ENNReal.ofReal r) →
      ricciTensor (S.base.metric (T - τ)) z w w ≤
        ((Module.finrank ℝ E : ℝ) - 1) * K * (S.base.metric (T - τ)).inner z w w)
    (hshort : 2 * ((Module.finrank ℝ E : ℝ) - 1) * K * r ≤ C)
    (hlong : 2 * ((Module.finrank ℝ E : ℝ) - 1) * ((2 / 3 : ℝ) * K * r + 1 / r) ≤ C) :
    UpperRightDiniLE (fun s => (riemannianEDistOf (S.base.metric (T - s)) x y).toReal) τ C := by
  obtain ⟨φ, d, heq, hu, hd, hb⟩ :=
    exists_upper_support_distance_endpoint_ricci S hS ht hcomplete hK hr x y hRic
  apply RicciFlow.Analysis.upperRightDiniLE_of_upper_support heq hu hd
  apply hb.trans
  split_ifs
  · exact hshort
  · exact hlong

/-- The endpoint-ball Ricci estimates integrate through cut-locus times and up to
both interval endpoints. Curvature control along the whole minimizing path is
not assumed. -/
theorem backward_distance_sub_le_of_endpoint_ricci {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T a b K r C : ℝ} (hab : a ≤ b)
    (hcarrier : Icc (T - b) (T - a) ⊆ D.carrier)
    (hregular : Ioo (T - b) (T - a) ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc (T - b) (T - a), RiemannianMetricComplete (S.base.metric t))
    (hK : 0 ≤ K) (hr : 0 < r) (x y : M)
    (hRic : ∀ t ∈ Ioo (T - b) (T - a), ∀ z : M, ∀ w : TangentSpace I z,
      (riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal r ∨
       riemannianEDistOf (S.base.metric t) y z < ENNReal.ofReal r) →
      ricciTensor (S.base.metric t) z w w ≤
        ((Module.finrank ℝ E : ℝ) - 1) * K * (S.base.metric t).inner z w w)
    (hshort : 2 * ((Module.finrank ℝ E : ℝ) - 1) * K * r ≤ C)
    (hlong : 2 * ((Module.finrank ℝ E : ℝ) - 1) * ((2 / 3 : ℝ) * K * r + 1 / r) ≤ C) :
    (riemannianEDistOf (S.base.metric (T - b)) x y).toReal -
      (riemannianEDistOf (S.base.metric (T - a)) x y).toReal ≤ C * (b - a) := by
  apply RicciFlow.Analysis.sub_le_mul_sub_of_upperRightDiniLE hab
    (continuousOn_backward_distance S hS hcarrier hcomplete x y)
  intro τ hτ
  have ht : T - τ ∈ Ioo (T - b) (T - a) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  exact upperRightDiniLE_distance_endpoint_ricci S hS (hregular ht)
    (hcomplete _ ⟨ht.1.le, ht.2.le⟩) hK hr x y (hRic _ ht) hshort hlong

/-- A norm bound on the actual full tensor in the two endpoint balls supplies
all Ricci hypotheses of the integrated distance estimate. -/
theorem backward_distance_sub_le_of_endpoint_rmNorm {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T a b K r C : ℝ} (hab : a ≤ b)
    (hcarrier : Icc (T - b) (T - a) ⊆ D.carrier)
    (hregular : Ioo (T - b) (T - a) ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc (T - b) (T - a), RiemannianMetricComplete (S.base.metric t))
    (hK : 0 ≤ K) (hr : 0 < r) (x y : M)
    (hRm : ∀ t ∈ Ioo (T - b) (T - a), ∀ z : M,
      (riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal r ∨
       riemannianEDistOf (S.base.metric t) y z < ENNReal.ofReal r) →
      Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric t) z 4
        (metricRm04At (S.base.metric t) z)) ≤ K)
    (hshort : 2 * ((Module.finrank ℝ E : ℝ) - 1) * K * r ≤ C)
    (hlong : 2 * ((Module.finrank ℝ E : ℝ) - 1) * ((2 / 3 : ℝ) * K * r + 1 / r) ≤ C) :
    (riemannianEDistOf (S.base.metric (T - b)) x y).toReal -
      (riemannianEDistOf (S.base.metric (T - a)) x y).toReal ≤ C * (b - a) := by
  apply backward_distance_sub_le_of_endpoint_ricci S hS hab hcarrier hregular hcomplete
    hK hr x y _ hshort hlong
  intro t ht z w hz
  exact RicciFlow.Geometry.Curvature.ricciTensor_le_pred_mul_of_rmNorm_le
    (S.base.metric t) z w (hRm t ht z hz)

/-- The integrated distance estimate for the actual original-flow interface.
Only the two endpoint balls need curvature control, and only at interior times. -/
theorem IsRicciFlowOn.distance_sub_le_of_endpoint_rmNorm
    {g : ℝ → SmoothRiemannianMetric I M} {s t K r C : ℝ}
    (hg : IsRicciFlowOn g (Icc s t)) (hst : s ≤ t)
    (hcomplete : ∀ u ∈ Icc s t, RiemannianMetricComplete (g u))
    (hK : 0 ≤ K) (hr : 0 < r) (x y : M)
    (hRm : ∀ u ∈ Ioo s t, ∀ z : M,
      (riemannianEDistOf (g u) x z < ENNReal.ofReal r ∨
       riemannianEDistOf (g u) y z < ENNReal.ofReal r) →
      Real.sqrt (Tensor0SBundle.normSq0S (g u) z 4 (metricRm04At (g u) z)) ≤ K)
    (hshort : 2 * ((Module.finrank ℝ E : ℝ) - 1) * K * r ≤ C)
    (hlong : 2 * ((Module.finrank ℝ E : ℝ) - 1) * ((2 / 3 : ℝ) * K * r + 1 / r) ≤ C) :
    (riemannianEDistOf (g s) x y).toReal -
      (riemannianEDistOf (g t) x y).toReal ≤ C * (t - s) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S := hg.isSolutionOn (uniqueDiffOn_Icc hst)
  have hb := backward_distance_sub_le_of_endpoint_rmNorm S hS
    (T := 0) (a := -t) (b := -s) (neg_le_neg hst.le)
    (by simpa only [zero_sub, neg_neg, D, RealTimeInterval.closed] using
      (Subset.rfl : Icc s t ⊆ D.carrier))
    (by simpa only [zero_sub, neg_neg, D, RealTimeInterval.closed] using
      (Subset.rfl : Ioo s t ⊆ D.regular))
    (by simpa only [zero_sub, neg_neg] using hcomplete) hK hr x y
    (by simpa only [zero_sub, neg_neg] using hRm) hshort hlong
  simpa only [zero_sub, neg_neg, neg_sub_neg, S] using hb

private theorem containment_distance_constants {n Q : ℝ} (hn : 1 ≤ n) (hQ : 0 < Q) :
    2 * (n - 1) * (4 * Q) * (1 / Real.sqrt Q) ≤ 10 * (n - 1) * Real.sqrt Q ∧
    2 * (n - 1) * ((2 / 3 : ℝ) * (4 * Q) * (1 / Real.sqrt Q) + 1 / (1 / Real.sqrt Q)) ≤
      10 * (n - 1) * Real.sqrt Q := by
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hQr : Q * (1 / Real.sqrt Q) = Real.sqrt Q := by
    rw [mul_one_div, div_eq_iff hs.ne']
    exact (Real.mul_self_sqrt hQ.le).symm
  have hshort : 2 * (n - 1) * (4 * Q) * (1 / Real.sqrt Q) =
      8 * (n - 1) * Real.sqrt Q := by
    calc
      _ = 8 * (n - 1) * (Q * (1 / Real.sqrt Q)) := by ring
      _ = _ := by rw [hQr]
  have hlong : 2 * (n - 1) * ((2 / 3 : ℝ) * (4 * Q) * (1 / Real.sqrt Q) +
      1 / (1 / Real.sqrt Q)) = (22 / 3 : ℝ) * (n - 1) * Real.sqrt Q := by
    rw [one_div_one_div]
    calc
      _ = (16 / 3 : ℝ) * (n - 1) * (Q * (1 / Real.sqrt Q)) +
        2 * (n - 1) * Real.sqrt Q := by ring
      _ = _ := by rw [hQr]; ring
  rw [hshort, hlong]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hn) hs.le]

private theorem cylinder_distance_constants {n Q : ℝ} (hn : 1 ≤ n) (hQ : 0 < Q) :
    2 * (n - 1) * (4 * n * Q) * (1 / (10 * Real.sqrt n * Real.sqrt Q)) ≤
      (104 / 5 : ℝ) * (n - 1) * Real.sqrt n * Real.sqrt Q ∧
    2 * (n - 1) * ((2 / 3 : ℝ) * (4 * n * Q) * (1 / (10 * Real.sqrt n * Real.sqrt Q)) +
      1 / (1 / (10 * Real.sqrt n * Real.sqrt Q))) ≤
      (104 / 5 : ℝ) * (n - 1) * Real.sqrt n * Real.sqrt Q := by
  have hn0 : 0 ≤ n := by linarith
  have hs : 0 < Real.sqrt n * Real.sqrt Q :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hQ)
  have heq : n * Q = (Real.sqrt n * Real.sqrt Q) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn0, Real.sq_sqrt hQ.le]
  have hr : n * Q * (1 / (10 * Real.sqrt n * Real.sqrt Q)) =
      (Real.sqrt n * Real.sqrt Q) / 10 := by
    rw [mul_one_div, mul_assoc, heq]
    field_simp
  have hshort : 2 * (n - 1) * (4 * n * Q) * (1 / (10 * Real.sqrt n * Real.sqrt Q)) =
      (4 / 5 : ℝ) * (n - 1) * (Real.sqrt n * Real.sqrt Q) := by
    calc
      _ = 8 * (n - 1) * (n * Q * (1 / (10 * Real.sqrt n * Real.sqrt Q))) := by ring
      _ = _ := by rw [hr]; ring
  have hlong : 2 * (n - 1) * ((2 / 3 : ℝ) * (4 * n * Q) *
      (1 / (10 * Real.sqrt n * Real.sqrt Q)) + 1 / (1 / (10 * Real.sqrt n * Real.sqrt Q))) =
      (308 / 15 : ℝ) * (n - 1) * (Real.sqrt n * Real.sqrt Q) := by
    rw [one_div_one_div]
    calc
      _ = (16 / 3 : ℝ) * (n - 1) * (n * Q * (1 / (10 * Real.sqrt n * Real.sqrt Q))) +
        20 * (n - 1) * (Real.sqrt n * Real.sqrt Q) := by ring
      _ = _ := by rw [hr]; ring
  rw [hshort, hlong]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hn) hs.le]

/-- The cylinder Dini bound at one regular time, with the smaller endpoint balls
and the original generous dimension-dependent coefficient. -/
theorem upperRightDiniLE_distance_cylinder {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T τ Q : ℝ} (ht : T - τ ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric (T - τ)))
    (hQ : 0 < Q) (x y : M)
    (hRm : ∀ z : M,
      (riemannianEDistOf (S.base.metric (T - τ)) x z <
        ENNReal.ofReal (1 / (10 * Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt Q)) ∨
       riemannianEDistOf (S.base.metric (T - τ)) y z <
        ENNReal.ofReal (1 / (10 * Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt Q))) →
      Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric (T - τ)) z 4
        (metricRm04At (S.base.metric (T - τ)) z)) ≤ 4 * Q) :
    UpperRightDiniLE (fun s => (riemannianEDistOf (S.base.metric (T - s)) x y).toReal) τ
      ((104 / 5 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) *
        Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt Q) := by
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hnpos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  obtain ⟨hs, hl⟩ := cylinder_distance_constants hn hQ
  apply upperRightDiniLE_distance_endpoint_ricci S hS ht hcomplete
    (K := 4 * (Module.finrank ℝ E : ℝ) * Q) (by positivity) (by positivity) x y _ hs hl
  intro z w hz
  apply RicciFlow.Geometry.Curvature.ricciTensor_le_pred_mul_of_rmNorm_le
  exact (hRm z hz).trans (by nlinarith)

/-- The containment Dini bound at one regular time, ready for a first-contact
argument with the actual endpoint-ball curvature hypothesis. -/
theorem upperRightDiniLE_distance_containment {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T τ Q : ℝ} (ht : T - τ ∈ D.regular)
    (hcomplete : RiemannianMetricComplete (S.base.metric (T - τ)))
    (hQ : 0 < Q) (x y : M)
    (hRm : ∀ z : M,
      (riemannianEDistOf (S.base.metric (T - τ)) x z < ENNReal.ofReal (1 / Real.sqrt Q) ∨
       riemannianEDistOf (S.base.metric (T - τ)) y z < ENNReal.ofReal (1 / Real.sqrt Q)) →
      Real.sqrt (Tensor0SBundle.normSq0S (S.base.metric (T - τ)) z 4
        (metricRm04At (S.base.metric (T - τ)) z)) ≤ 4 * Q) :
    UpperRightDiniLE (fun s => (riemannianEDistOf (S.base.metric (T - s)) x y).toReal) τ
      (10 * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt Q) := by
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  obtain ⟨hs, hl⟩ := containment_distance_constants hn hQ
  apply upperRightDiniLE_distance_endpoint_ricci S hS ht hcomplete
    (by positivity) (one_div_pos.mpr (Real.sqrt_pos.mpr hQ)) x y _ hs hl
  intro z w hz
  exact RicciFlow.Geometry.Curvature.ricciTensor_le_pred_mul_of_rmNorm_le
    (S.base.metric (T - τ)) z w (hRm z hz)

/-- The sharper tensor contraction gives the cutoff-containment distance budget:
10(n-1) sqrt Q times the time elapsed. -/
theorem IsRicciFlowOn.distance_sub_le_containment
    {g : ℝ → SmoothRiemannianMetric I M} {s t Q : ℝ}
    (hg : IsRicciFlowOn g (Icc s t)) (hst : s ≤ t)
    (hcomplete : ∀ u ∈ Icc s t, RiemannianMetricComplete (g u))
    (hQ : 0 < Q) (x y : M)
    (hRm : ∀ u ∈ Ioo s t, ∀ z : M,
      (riemannianEDistOf (g u) x z < ENNReal.ofReal (1 / Real.sqrt Q) ∨
       riemannianEDistOf (g u) y z < ENNReal.ofReal (1 / Real.sqrt Q)) →
      Real.sqrt (Tensor0SBundle.normSq0S (g u) z 4 (metricRm04At (g u) z)) ≤ 4 * Q) :
    (riemannianEDistOf (g s) x y).toReal - (riemannianEDistOf (g t) x y).toReal ≤
      (10 * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt Q) * (t - s) := by
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  obtain ⟨hs, hl⟩ := containment_distance_constants hn hQ
  exact hg.distance_sub_le_of_endpoint_rmNorm hst hcomplete (by positivity)
    (one_div_pos.mpr (Real.sqrt_pos.mpr hQ)) x y hRm hs hl

/-- The cylinder budget uses the larger K=4nQ and the smaller endpoint radius.
It retains the exact blueprint constant 104/5. -/
theorem IsRicciFlowOn.distance_sub_le_cylinder
    {g : ℝ → SmoothRiemannianMetric I M} {s t Q : ℝ}
    (hg : IsRicciFlowOn g (Icc s t)) (hst : s ≤ t)
    (hcomplete : ∀ u ∈ Icc s t, RiemannianMetricComplete (g u))
    (hQ : 0 < Q) (x y : M)
    (hRm : ∀ u ∈ Ioo s t, ∀ z : M,
      (riemannianEDistOf (g u) x z <
        ENNReal.ofReal (1 / (10 * Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt Q)) ∨
       riemannianEDistOf (g u) y z <
        ENNReal.ofReal (1 / (10 * Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt Q))) →
      Real.sqrt (Tensor0SBundle.normSq0S (g u) z 4 (metricRm04At (g u) z)) ≤ 4 * Q) :
    (riemannianEDistOf (g s) x y).toReal - (riemannianEDistOf (g t) x y).toReal ≤
      ((104 / 5 : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) *
        Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt Q) * (t - s) := by
  have hn : (1 : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hnpos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  obtain ⟨hs, hl⟩ := cylinder_distance_constants hn hQ
  apply hg.distance_sub_le_of_endpoint_rmNorm hst hcomplete
    (K := 4 * (Module.finrank ℝ E : ℝ) * Q) (by positivity)
    (by positivity) x y _ hs hl
  intro u hu z hz
  exact (hRm u hu z hz).trans (by nlinarith)

end RicciFlow.Geometry.Flow
