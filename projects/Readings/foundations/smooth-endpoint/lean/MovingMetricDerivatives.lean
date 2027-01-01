/-
Ricci Flow Stacks Project. Standalone reader source for the calculation of a
smooth metric limit from moving derivative bounds. The five source sections
retain their original notices. The general two-tensor comparison adapts code
from qinz1yang/differential-geometry and is licensed under Apache 2.0. Its
license text is reproduced at the end of this file.
-/
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Tensor.BilinearForm.Coordinates
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import DifferentialGeometry.Geometry.Connection.LeviCivita.Variation.MetricDerivative
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.TimeRegularity
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.ComponentSubsequence

/-! ## IntegrableMetricSpeed -/

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # Positive metric limits from integrable relative speed

Evaluate the metric velocity on fixed tangent vectors. Integrating its diagonal
estimate first compares every time with the initial metric. Integrating again,
now on arbitrary pairs in the initial units, controls the change after any time
by the remaining integral of the speed.
-/

noncomputable section

namespace RicciFlow.Geometry.Metric

open Bundle Set Filter MeasureTheory DifferentialGeometry
open scoped _root_.Topology Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A bound for the actual time derivative of the metric on two fixed vectors.
The norms on the right are those of the evolving metric. -/
def HasRelativeMetricSpeedBound (g : ℝ → SmoothRiemannianMetric I M) (a : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ (x : M) (v w : TangentSpace I x), ∃ d : ℝ,
    HasDerivWithinAt (fun r => (g r).inner x v w) d (Ici 0) t ∧
      |d| ≤ a t * Real.sqrt ((g t).inner x v v) * Real.sqrt ((g t).inner x w w)

private theorem norm_sub_le_speed_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {a : ℝ → ℝ} (ha : IntegrableOn a (Ioi 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hder : ∀ u ∈ Icc s t, ∃ d, HasDerivWithinAt f d (Ici 0) u ∧ ‖d‖ ≤ a u) :
    ‖f t - f s‖ ≤ ∫ u in s..t, a u := by
  apply norm_sub_le_integral_of_norm_deriv_le_of_le hst
  · intro u hu
    obtain ⟨d, hd, _⟩ := hder u hu
    exact hd.continuousWithinAt.mono (fun v hv => hs.trans hv.1)
  · intro u hu
    obtain ⟨d, hd, _⟩ := hder u ⟨hu.1.le, hu.2.le⟩
    exact hd.differentiableWithinAt.mono (fun v hv => hs.trans hv.1.le)
  · exact Filter.Eventually.of_forall (fun u hu => by
      obtain ⟨d, hd, h⟩ := hder u ⟨hu.1.le, hu.2.le⟩
      rw [(hd.hasDerivAt (Ici_mem_nhds (hs.trans_lt hu.1))).deriv]
      exact h)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      (ha.mono_set (fun u hu => hs.trans_lt hu.1))

private theorem abs_sub_le_speed_integral {f a : ℝ → ℝ} (ha : IntegrableOn a (Ioi 0))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hder : ∀ u ∈ Icc s t, ∃ d, HasDerivWithinAt f d (Ici 0) u ∧ |d| ≤ a u) :
    |f t - f s| ≤ ∫ u in s..t, a u :=
  norm_sub_le_speed_integral ha hs hst hder

/-- The zero-order speed integral bounds every squared length from below and above,
uniformly in time, point and vector. -/
theorem HasRelativeMetricSpeedBound.metric_equivalence
    {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ u ≥ 0, 0 ≤ a u) {t : ℝ} (ht : 0 ≤ t) (x : M) (v : TangentSpace I x) :
    Real.exp (-(∫ u in Ioi 0, a u)) * (g 0).inner x v v ≤ (g t).inner x v v ∧
      (g t).inner x v v ≤ Real.exp (∫ u in Ioi 0, a u) * (g 0).inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  let f (r : ℝ) := (g r).inner x v v
  have hp (r) : 0 < f r := (g r).pos x v hv
  have hlog := abs_sub_le_speed_integral (f := fun r => Real.log (f r)) hi le_rfl ht (by
    intro r hr
    obtain ⟨d, hd, hb⟩ := h r hr.1 x v v
    refine ⟨d / f r, hd.log (hp r).ne', ?_⟩
    rw [abs_div, abs_of_pos (hp r), div_le_iff₀ (hp r)]
    simpa only [mul_assoc, Real.mul_self_sqrt (hp r).le, f] using hb)
  have htail := intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ht))
  have hnonneg : 0 ≤ ∫ u in Ioi t, a u :=
    setIntegral_nonneg measurableSet_Ioi (fun u hu => ha u (ht.trans hu.le))
  have hcmp : |Real.log (f t) - Real.log (f 0)| ≤ ∫ u in Ioi 0, a u :=
    hlog.trans (by linarith)
  rw [abs_le] at hcmp
  constructor
  · calc
      Real.exp (-(∫ u in Ioi 0, a u)) * (f 0) =
          Real.exp (-(∫ u in Ioi 0, a u) + Real.log (f 0)) := by
            rw [Real.exp_add, Real.exp_log (hp 0)]
      _ ≤ Real.exp (Real.log (f t)) := Real.exp_le_exp.mpr (by linarith [hcmp.1])
      _ = f t := Real.exp_log (hp t)
  · calc
      f t = Real.exp (Real.log (f t)) := (Real.exp_log (hp t)).symm
      _ ≤ Real.exp ((∫ u in Ioi 0, a u) + Real.log (f 0)) :=
        Real.exp_le_exp.mpr (by linarith [hcmp.2])
      _ = _ := by rw [Real.exp_add, Real.exp_log (hp 0)]
-- End of HasRelativeMetricSpeedBound.metric_equivalence

end RicciFlow.Geometry.Metric

end

/-! ## MetricSpeedConnection -/

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # Integrating the variation of the Levi–Civita connection

A uniform bound on the first covariant derivative of the metric velocity bounds
the velocity of the connection. Integrating against fixed tangent vectors gives
control of the difference from the initial connection.
-/

noncomputable section

namespace RicciFlow.Geometry.Metric

open Bundle Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped _root_.Topology Manifold ContDiff Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Length of a tangent vector in a specified metric. -/
abbrev metricVectorLength (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) : ℝ :=
  Real.sqrt (g.inner x v v)

/-- The operator norm of a vector can be recovered by testing all its metric pairings. -/
private theorem length_le_of_pairings (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w, |g.inner x v w| ≤ C * metricVectorLength g x w) : metricVectorLength g x v ≤ C := by
  by_cases hv : v = 0
  · simpa [hv, metricVectorLength] using hC
  have hp := g.pos x v hv
  have hs := Real.sqrt_pos.mpr hp
  have hh := h v
  rw [abs_of_pos hp, ← Real.mul_self_sqrt hp.le] at hh
  exact le_of_mul_le_mul_right hh hs

variable [FiniteDimensional ℝ E]

/-- The time derivative of this actual metric family is the given field on every
fixed pair of tangent vectors. -/
def IsMetricVelocity (g : ℝ → SmoothRiemannianMetric I M)
    (v : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) : Prop :=
  ∀ t ≥ 0, ∀ (x : M) (u w : TangentSpace I x),
    HasDerivAt (fun r => (g r).inner x u w) ((v t) x (vec2 u w)) t

/-- A bound for the covariant derivative of the metric velocity in moving lengths. -/
def HasCovariantVelocityBound (g : ℝ → SmoothRiemannianMetric I M)
    (v : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2) (a : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ (x : M) (u w z : TangentSpace I x),
    |totalNabla0SFun 2 (LeviCivita (g t)) (v t) x (Fin.cons u (vec2 w z))| ≤
      a t * metricVectorLength (g t) x u * metricVectorLength (g t) x w *
        metricVectorLength (g t) x z

omit [FiniteDimensional ℝ E] in
private theorem length_comparison_of_speed {g : ℝ → SmoothRiemannianMetric I M} {a : ℝ → ℝ}
    (h : HasRelativeMetricSpeedBound g a) (hi : IntegrableOn a (Ioi 0))
    (ha : ∀ t ≥ 0, 0 ≤ a t) {t : ℝ} (ht : 0 ≤ t) (x : M) (v : TangentSpace I x) :
    let C := Real.sqrt (Real.exp (∫ r in Ioi 0, a r))
    metricVectorLength (g t) x v ≤ C * metricVectorLength (g 0) x v ∧
      metricVectorLength (g 0) x v ≤ C * metricVectorLength (g t) x v := by
  obtain ⟨hl, hu⟩ := h.metric_equivalence hi ha ht x v
  let A := ∫ r in Ioi 0, a r
  have hl' : (g 0).inner x v v ≤ Real.exp A * (g t).inner x v v := by
    calc
      _ = Real.exp A * (Real.exp (-A) * (g 0).inner x v v) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
  constructor
  · simpa only [Real.sqrt_mul (Real.exp_pos _).le] using Real.sqrt_le_sqrt hu
  · simpa only [Real.sqrt_mul (Real.exp_pos _).le] using Real.sqrt_le_sqrt hl'

variable [T2Space M] [BoundarylessManifold I M]

/-- The three terms in the connection variation bound its length by three halves
times the bound for the first covariant derivative of the metric velocity. -/
theorem HasCovariantVelocityBound.connection_variation_le
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {a : ℝ → ℝ}
    (h : HasCovariantVelocityBound g v a) (ha : ∀ t ≥ 0, 0 ≤ a t)
    (hg : MetricFamilySmoothOn (I := I) D g) (hv : IsMetricVelocity g v)
    {t : ℝ} (ht : 0 ≤ t) (hreg : D.regular ∈ 𝓝 t) (x : M) (u w : TangentSpace I x) :
    metricVectorLength (g t) x (leviCivitaVariation g t x w u) ≤
      (3 / 2 : ℝ) * a t * metricVectorLength (g t) x u * metricVectorLength (g t) x w := by
  apply length_le_of_pairings _ _ _ (by
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    apply mul_nonneg _ (Real.sqrt_nonneg _)
    exact mul_nonneg (by norm_num) (ha t ht))
  intro z
  have hK := leviCivita_variation_koszul_of_metricFamilySmoothOn hg hreg (v t)
    (hv t ht) x u w z
  let P (u w z : TangentSpace I x) :=
    totalNabla0SFun 2 (LeviCivita (g t)) (v t) x (Fin.cons u (vec2 w z))
  have hu := h t ht x u w z
  have hw := h t ht x w u z
  have hz := h t ht x z u w
  have hsum : |2 * (g t).inner x (leviCivitaVariation g t x w u) z| ≤
      |P u w z| + |P w u z| + |P z u w| := by
    rw [hK]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hsum
  dsimp only [P] at hsum
  linarith only [hsum, hu, hw, hz]

/-- A pointwise bound on the first moving covariant derivative controls the
actual change of the connection from time s to time t, in initial metric units. -/
theorem HasCovariantVelocityBound.connection_difference_le
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {a b : ℝ → ℝ}
    (h : HasCovariantVelocityBound g v b) (hb : ∀ t ≥ 0, 0 ≤ b t)
    (hbInt : IntegrableOn b (Ioi 0)) (hg : MetricFamilySmoothOn (I := I) D g)
    (hv : IsMetricVelocity g v) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hspeed : HasRelativeMetricSpeedBound g a) (haInt : IntegrableOn a (Ioi 0))
    (ha : ∀ t ≥ 0, 0 ≤ a t) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : M) (u w : TangentSpace I x) :
    let C := Real.sqrt (Real.exp (∫ r in Ioi 0, a r))
    metricVectorLength (g 0) x
      (CovariantDerivative.difference (LeviCivita (g t)) (LeviCivita (g s)) x w u) ≤
      (3 / 2 : ℝ) * C ^ 3 * (∫ r in s..t, b r) *
        metricVectorLength (g 0) x u * metricVectorLength (g 0) x w := by
  let C := Real.sqrt (Real.exp (∫ r in Ioi 0, a r))
  let W := metricVectorLength (g 0) x w
  let U := metricVectorLength (g 0) x u
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hB : IntervalIntegrable b volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
      (hbInt.mono_set (fun r hr => hs.trans_lt hr.1))
  have hbi : 0 ≤ ∫ r in s..t, b r := intervalIntegral.integral_nonneg hst
    (fun r hr => hb r (hs.trans hr.1))
  apply length_le_of_pairings _ _ _ (by positivity)
  intro z
  let Z := metricVectorLength (g 0) x z
  let K := (3 / 2 : ℝ) * C ^ 3 * U * W * Z
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x w
  let f (r : ℝ) := (g 0).inner x z ((LeviCivita (g r)) Y x u)
  let d (r : ℝ) := (g 0).inner x z (leviCivitaVariation g r x w u)
  have hf (r : ℝ) (hr : 0 ≤ r) : HasDerivAt f (d r) r := by
    have hd := leviCivita_hasDerivAt_of_metric_deriv g (v r) r (hv r hr)
      (fun A B y => by
        simpa using (hg.pairSmoothAt (x := y) (hreg r hr) ![A, B]).of_le
          (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
      Y.mdifferentiableAt u
    rw [hY] at hd
    exact ((g 0).inner x z).hasFDerivAt.comp_hasDerivAt r hd |>.congr_deriv (by simp [d])
  have hd (r : ℝ) (hr : 0 ≤ r) : |d r| ≤ K * b r := by
    let A := leviCivitaVariation g r x w u
    have hA := (length_comparison_of_speed hspeed haInt ha hr x A).2
    have hu := (length_comparison_of_speed hspeed haInt ha hr x u).1
    have hw := (length_comparison_of_speed hspeed haInt ha hr x w).1
    have hvar := h.connection_variation_le hb hg hv hr (hreg r hr) x u w
    have hprod : metricVectorLength (g r) x u * metricVectorLength (g r) x w ≤ (C * U) * (C * W) :=
      mul_le_mul hu hw (Real.sqrt_nonneg _) (mul_nonneg hC hU)
    have hvar' : metricVectorLength (g r) x A ≤ (3 / 2 * b r) *
        (metricVectorLength (g r) x u * metricVectorLength (g r) x w) := by
      simpa only [mul_assoc] using hvar
    have hA' : metricVectorLength (g 0) x A ≤ C * ((3 / 2 * b r) * ((C * U) * (C * W))) :=
      hA.trans (mul_le_mul_of_nonneg_left (hvar'.trans
        (mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num) (hb r hr)))) hC)
    calc
      |d r| ≤ Z * metricVectorLength (g 0) x A :=
        SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic _ x z A
      _ ≤ Z * (C * ((3 / 2 * b r) * ((C * U) * (C * W)))) :=
        mul_le_mul_of_nonneg_left hA' hZ
      _ = K * b r := by dsimp only [K]; ring
  have hinc : |f t - f s| ≤ ∫ r in s..t, K * b r := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le hst
      (fun r hr => (hf r (hs.trans hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => (hf r (hs.trans hr.1.le)).differentiableAt.differentiableWithinAt)
      (Filter.Eventually.of_forall (fun r hr => ?_)) (hB.const_mul K)
    rw [(hf r (hs.trans hr.1.le)).deriv, Real.norm_eq_abs]
    exact hd r (hs.trans hr.1.le)
  have hdiff := IsCovariantDerivativeOn.difference_apply
    (LeviCivita (g t)).isCovariantDerivativeOnUniv
    (LeviCivita (g s)).isCovariantDerivativeOnUniv (mem_univ x) Y.mdifferentiableAt
  rw [(g 0).symm x _ z, ← hY]
  change |(g 0).inner x z (((LeviCivita (g t)).isCovariantDerivativeOnUniv.difference
    (LeviCivita (g s)).isCovariantDerivativeOnUniv x (Y x)) u)| ≤ _
  rw [hdiff, sub_apply, map_sub]
  rw [intervalIntegral.integral_const_mul] at hinc
  exact hinc.trans_eq (by dsimp only [K, C, U, W, Z]; rw [hY]; ring)

-- End of HasCovariantVelocityBound.connection_difference_le

omit [BoundarylessManifold I M] in
private theorem totalNabla_difference_two
    (D D₀ : CovariantDerivative I E (TangentSpace I : M → Type _))
    (v : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2)
    (x : M) (u w z : TangentSpace I x) :
    totalNabla0SFun 2 D₀ v x (Fin.cons u (vec2 w z)) =
      totalNabla0SFun 2 D v x (Fin.cons u (vec2 w z)) +
      v x (vec2 (CovariantDerivative.difference D D₀ x w u) z) +
      v x (vec2 w (CovariantDerivative.difference D D₀ x z u)) := by
  obtain ⟨X, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x u
  obtain ⟨Y, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x w
  obtain ⟨Z, rfl⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := TangentSpace I) x z
  simp only [totalNabla0SFun_apply_section]
  have H := nabla0SFun_sub_cov_two D D₀ X Y Z v x
  change nabla0SFun 2 D X v x (vec2 (Y x) (Z x)) - nabla0SFun 2 D₀ X v x (vec2 (Y x) (Z x)) =
    -(v x (vec2 (CovariantDerivative.difference D D₀ x (Y x) (X x)) (Z x)) +
      v x (vec2 (Y x) (CovariantDerivative.difference D D₀ x (Z x) (X x)))) at H
  linarith only [H]

/-- A uniform moving-norm bound on the metric velocity and its first covariant
derivative yields an integrable bound for the first derivative taken with the
single fixed initial connection. All vectors and all norms in the conclusion
use the initial metric. -/
theorem HasCovariantVelocityBound.fixed_first_velocity_bound
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {a b : ℝ → ℝ}
    (h : HasCovariantVelocityBound g v b) (hb : ∀ t ≥ 0, 0 ≤ b t)
    (hbInt : IntegrableOn b (Ioi 0)) (hg : MetricFamilySmoothOn (I := I) D g)
    (hv : IsMetricVelocity g v) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (haInt : IntegrableOn a (Ioi 0)) (ha : ∀ t ≥ 0, 0 ≤ a t)
    (hzero : ∀ t ≥ 0, ∀ (x : M) (u w : TangentSpace I x),
      |(v t) x (vec2 u w)| ≤ a t * metricVectorLength (g t) x u * metricVectorLength (g t) x w) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧ (∀ t ≥ 0, 0 ≤ B t) ∧
      ∀ t ≥ 0, ∀ (x : M) (u w z : TangentSpace I x),
        |totalNabla0SFun 2 (LeviCivita (g 0)) (v t) x (Fin.cons u (vec2 w z))| ≤
          B t * metricVectorLength (g 0) x u * metricVectorLength (g 0) x w *
            metricVectorLength (g 0) x z := by
  let C := Real.sqrt (Real.exp (∫ r in Ioi 0, a r))
  let K := (3 / 2 : ℝ) * C ^ 3 * (∫ r in Ioi 0, b r)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hbi : 0 ≤ ∫ r in Ioi 0, b r := setIntegral_nonneg measurableSet_Ioi
    (fun r hr => hb r hr.le)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hs : HasRelativeMetricSpeedBound g a :=
    fun t ht x u w => ⟨_, (hv t ht x u w).hasDerivWithinAt, hzero t ht x u w⟩
  let B (t : ℝ) := C ^ 3 * b t + (2 * C ^ 2 * K) * a t
  refine ⟨B, (hbInt.const_mul _).add (haInt.const_mul _), fun t ht => ?_, fun t ht x u w z => ?_⟩
  · dsimp only [B]
    exact add_nonneg (mul_nonneg (pow_nonneg hC _) (hb t ht))
      (mul_nonneg (by positivity) (ha t ht))
  · let L := metricVectorLength (g 0) x
    let N := metricVectorLength (g t) x
    let A := CovariantDerivative.difference (LeviCivita (g t)) (LeviCivita (g 0)) x
    have hL (y : TangentSpace I x) : 0 ≤ L y := Real.sqrt_nonneg _
    have hN (y : TangentSpace I x) : 0 ≤ N y := Real.sqrt_nonneg _
    have hcmp (y : TangentSpace I x) : N y ≤ C * L y := (length_comparison_of_speed
      hs haInt ha ht x y).1
    have htail := intervalIntegral.integral_interval_add_Ioi hbInt
      (hbInt.mono_set (Ioi_subset_Ioi ht))
    have hnonneg : 0 ≤ ∫ r in Ioi t, b r := setIntegral_nonneg measurableSet_Ioi
      (fun r hr => hb r (ht.trans hr.le))
    have hA (w' u' : TangentSpace I x) : L (A w' u') ≤ K * L u' * L w' := by
      apply (h.connection_difference_le hb hbInt hg hv hreg hs haInt ha (s := 0) le_rfl ht
        x u' w').trans
      apply mul_le_mul_of_nonneg_right _ (hL w')
      apply mul_le_mul_of_nonneg_right _ (hL u')
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 3 / 2 * C ^ 3 by positivity)
      linarith
    have hpair (y y' : TangentSpace I x) :
        |(v t) x (vec2 y y')| ≤ (C ^ 2 * a t) * L y * L y' := by
      calc
        _ ≤ a t * N y * N y' := hzero t ht x y y'
        _ ≤ a t * (C * L y) * (C * L y') := mul_le_mul
          (mul_le_mul_of_nonneg_left (hcmp y) (ha t ht)) (hcmp y') (hN y')
          (mul_nonneg (ha t ht) (mul_nonneg hC (hL y)))
        _ = _ := by ring
    have hmove : |totalNabla0SFun 2 (LeviCivita (g t)) (v t) x (Fin.cons u (vec2 w z))| ≤
        (C ^ 3 * b t) * L u * L w * L z := by
      calc
        _ ≤ b t * N u * N w * N z := h t ht x u w z
        _ ≤ b t * (C * L u) * (C * L w) * (C * L z) := by
          apply mul_le_mul _ (hcmp z) (hN z) (by positivity [hb t ht, hL u, hL w])
          apply mul_le_mul _ (hcmp w) (hN w) (by positivity [hb t ht, hL u])
          exact mul_le_mul_of_nonneg_left (hcmp u) (hb t ht)
        _ = _ := by ring
    have h₁ : |(v t) x (vec2 (A w u) z)| ≤ (C ^ 2 * a t) * (K * L u * L w) * L z := by
      apply (hpair (A w u) z).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA w u) (by
        positivity [ha t ht])) (hL z)
    have h₂ : |(v t) x (vec2 w (A z u))| ≤ (C ^ 2 * a t) * L w * (K * L u * L z) := by
      apply (hpair w (A z u)).trans
      exact mul_le_mul_of_nonneg_left (hA z u) (by positivity [ha t ht, hL w])
    rw [totalNabla_difference_two (LeviCivita (g t)) (LeviCivita (g 0))]
    apply (abs_add_le _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add hmove h₁)) h₂).trans_eq
    dsimp only [B, L]
    ring


end RicciFlow.Geometry.Metric

end

/-! ## TensorDerivativeSpeedEstimate -/

/-
This file adapts the frame estimates of qinz1yang/differential-geometry,
Geometry/Flow/RicciFlow/Compactness/Bounds/Ricci/Tower.lean, from Ricci curvature to a
general smooth covariant two-tensor. The original and this adaptation are licensed
under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Modifications by the Ricci Flow Stacks Project contributors, 2026.
-/

/-! # A two-tensor's highest derivative under a change of metric

The comparison for fixed and moving connections used in Hamilton compactness
is linear in the moving tensor bounds and affine in the highest derivative of
the moving metric. We isolate the version for a general covariant two-tensor.
This allows the tensor to be the actual metric velocity.
-/

open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

universe u uE uH

namespace RicciFlow.Geometry.Metric

open scoped Manifold ContDiff Topology
open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates


variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
private theorem normSquare_nonneg
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) (x : M) (s : Nat)
    (A : Tensor0SBundle.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    0 ≤ Tensor0SBundle.normSq0S (I := I) g x s A := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g x
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) g x basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h := metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro i j
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h i j
  rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := I) g x s basis hinv A]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Module.Finite ℝ E] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    [IsManifold I 1 M] [I.Boundaryless] [IsManifold I 2 M]
    [SigmaCompactSpace M] in
/-- The fixed derivative norm is the tensor Hilbert norm of the same derivative. -/
theorem metricDerivativeNorm_eq
    [Module.Finite ℝ E]
    (h gRef : SmoothRiemannianMetric I M) (N : Nat) (x : M) :
    metricCovDerivNorm (I := I) N h gRef x =
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
        (iterCov (I := I) gRef 2
          (Tensor0SBundle.metricTensorField (I := I) h) N x)) := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) gRef x
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) gRef x basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := metricInverseInBasis_of_orthonormal (I := I) gRef basis hON
    intro i j
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h' i j
  exact metricCovDerivNorm_eq_iterCov (I := I) h gRef N basis hinv

private noncomputable def lowerMetricJetBound (N : Nat) (Cg : Nat → Real) : Real :=
  ∑ j ∈ Finset.range N, 2 ^ (2 + j) * max (Cg j) 0

private noncomputable def inverseComponentBound (d : Nat) (Bmax : Real) : Real :=
  Real.sqrt d * (2 * Bmax)

private noncomputable def tensorComponentBound (N : Nat) (Bmax tensorBound : Real) : Real :=
  2 ^ (2 + N) * Bmax ^ (2 + N) * tensorBound

private noncomputable def connectionCoefficient
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) : Real :=
  inverseContractionAffineRecurrenceConstant (inverseComponentBound d Bmax) (3 / 2)
    (lowerMetricJetBound N Cg) c

private noncomputable def connectionDerivativeBound
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) : Real :=
  connectionCoefficient d N Bmax Cg c * (1 + lowerMetricJetBound N Cg)

private noncomputable def comparisonCoefficients
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (tensorBound : Real) : Real × Real :=
  aNConst 2 N (connectionDerivativeBound d N Bmax Cg)
    (connectionCoefficient d N Bmax Cg (N - 1)) (tensorComponentBound N Bmax tensorBound)

private noncomputable def frameConstant (d : Nat) : Real :=
  (3 / 2) * ((d : Real) + 1)

private theorem lowerMetricJetBound_nonneg (N : Nat) (Cg : Nat → Real) :
    0 ≤ lowerMetricJetBound N Cg := by
  exact Finset.sum_nonneg fun j _ => by positivity

private theorem tensorComponentBound_nonneg
    {N : Nat} {Bmax tensorBound : Real} (hBmax1 : 1 ≤ Bmax) (htensorBound0 : 0 ≤ tensorBound) :
    0 ≤ tensorComponentBound N Bmax tensorBound := by
  unfold tensorComponentBound
  positivity

private theorem connectionCoefficient_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) :
    0 ≤ connectionCoefficient d N Bmax Cg c :=
  inverse_contraction_affine_recurrence_constant_nonneg _ _ _ _

private theorem connectionDerivativeBound_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (c : Nat) :
    0 ≤ connectionDerivativeBound d N Bmax Cg c := by
  exact mul_nonneg (connectionCoefficient_nonneg d N Bmax Cg c)
    (by linarith [lowerMetricJetBound_nonneg N Cg])

private theorem comparisonCoefficients_fst_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (tensorBound : Real)
    (hBmax1 : 1 ≤ Bmax) (htensorBound0 : 0 ≤ tensorBound) :
    0 ≤ (comparisonCoefficients d N Bmax Cg tensorBound).1 :=
  aNConst_fst_nonneg (fun c => connectionDerivativeBound_nonneg d N Bmax Cg c)
    (connectionCoefficient_nonneg d N Bmax Cg (N - 1))
    (tensorComponentBound_nonneg hBmax1 htensorBound0)

private theorem comparisonCoefficients_snd_nonneg
    (d N : Nat) (Bmax : Real) (Cg : Nat → Real) (tensorBound : Real)
    (hBmax1 : 1 ≤ Bmax) (htensorBound0 : 0 ≤ tensorBound) :
    0 ≤ (comparisonCoefficients d N Bmax Cg tensorBound).2 :=
  aNConst_snd_nonneg (fun c => connectionDerivativeBound_nonneg d N Bmax Cg c)
    (connectionCoefficient_nonneg d N Bmax Cg (N - 1))
    (tensorComponentBound_nonneg hBmax1 htensorBound0)

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem localFixedDerivativeBound
    [Module.Finite ℝ E]
    (T : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) ∞ 2)
    (gRef : SmoothRiemannianMetric I M)
    (e₀ : Trivialization E (TotalSpace.proj : TotalSpace E (TangentSpace I : M → Type _) → M))
    [MemTrivializationAtlas e₀]
    (basisE : Module.Basis (Fin (Module.finrank Real E)) Real E)
    {w : Set M} (hwopen : IsOpen w) (hwsub : w ⊆ e₀.baseSet)
    (eps : Real) (heps0 : 0 ≤ eps)
    (hepsSm : (Fintype.card (Fin (Module.finrank Real E)) : Real) * eps ≤ 1 / 2)
    (hGnear : ∀ z ∈ w, ∀ i j : Fin (Module.finrank Real E),
      |gramE (I := I) e₀ gRef basisE z i j - (if i = j then 1 else 0)| ≤ eps)
    (hFwd : ∀ z, ∀ hz : z ∈ e₀.baseSet, z ∈ w →
      ∀ (s : ℕ) (A : Tensor0SBundle.Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) s z),
        (∑ I0 : Fin s → Fin (Module.finrank Real E),
          Tensor0SBundle.component0S (I := I)
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).toBasisAt hz) A I0 ^ 2) ≤
          2 ^ s * Tensor0SBundle.normSq0S (I := I) gRef z s A)
    (N : ℕ) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : ℕ → Real)
    (tensorBound : Real) (htensorBound0 : 0 ≤ tensorBound) :
      ∀ g : SmoothRiemannianMetric I M,
        (∀ z ∈ w, ∀ v : TangentSpace I z,
          Bmax⁻¹ * gRef.inner z v v ≤ g.inner z v v ∧
          Bmax⁻¹ * g.inner z v v ≤ gRef.inner z v v ∧
          gRef.inner z v v ≤ Bmax * g.inner z v v) →
        (∀ z ∈ w, ∀ j : ℕ, 1 ≤ j → j < N →
          metricCovDerivNorm (I := I) j g gRef z ≤ Cg j) →
        (∀ z ∈ w, ∀ s : ℕ, s ≤ N →
          Real.sqrt (Tensor0SBundle.normSq0S (I := I) g z (2 + s)
            (iterCov (I := I) g 2
              T s z)) ≤ tensorBound) →
        ∀ x ∈ w,
          compL2 (iterCovComp (I := I)
              (fun a y' => e₀.localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnectionOfMetric (I := I) gRef)
                (fun a y'' => e₀.localFrame basisE a y'')
                ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I)
                T
                (fun a y' => e₀.localFrame basisE a y')) N x) ≤
            (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 *
              compL2 (iterCovComp (I := I)
              (fun a y' => e₀.localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnectionOfMetric (I := I) gRef)
                (fun a y'' => e₀.localFrame basisE a y'')
                ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I) (metricTensorField (I := I) g)
                (fun a y' => e₀.localFrame basisE a y')) N x) +
              (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).2 := by
  classical
  have hBmax0 : (0 : Real) < Bmax := lt_of_lt_of_le one_pos hBmax1
  have hKg0 : 0 ≤ lowerMetricJetBound N Cg := lowerMetricJetBound_nonneg N Cg
  have htensorBoundC0 : 0 ≤ tensorComponentBound N Bmax tensorBound :=
    tensorComponentBound_nonneg hBmax1 htensorBound0
  have hCLb := fun c : ℕ => connection_difference_component_bound_in_frame (I := I) hwopen gRef
    (fun a y' => e₀.localFrame basisE a y')
    ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub)
    (fun d => (frame_e_mdiffOn e₀ basisE d).mono hwsub)
    (fun d i j => ((lcChrist_e_mdiffOn e₀ gRef basisE d i j).mono hwsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j))
    (inverseComponentBound (Module.finrank Real E) Bmax) (lowerMetricJetBound N Cg) c
  have hCL0 := fun c : ℕ =>
    connectionCoefficient_nonneg (Module.finrank Real E) N Bmax Cg c
  have haN := aN_component_bound (r₀ := 2) (rg := 2) (I := I) hwopen
    (fun a y' => e₀.localFrame basisE a y')
    (fun y' => christoffelSymbolInFrame
      (leviCivitaConnectionOfMetric (I := I) gRef)
      (fun a y'' => e₀.localFrame basisE a y'')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
    (fun d => (frame_e_mdiffOn e₀ basisE d).mono hwsub)
    (fun d i j => ((lcChrist_e_mdiffOn e₀ gRef basisE d i j).mono hwsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric (I := I) gRef)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j))
    N hN (connectionDerivativeBound (Module.finrank Real E) N Bmax Cg)
    (fun c => connectionDerivativeBound_nonneg (Module.finrank Real E) N Bmax Cg c)
    (connectionCoefficient (Module.finrank Real E) N Bmax Cg (N - 1))
    (tensorComponentBound N Bmax tensorBound) htensorBoundC0
  intro g hequivW hmcd hTensorPt x hx
  have hchrGw : ∀ d i j : Fin (Module.finrank Real E), ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => christoffelSymbolInFrame
        (leviCivitaConnectionOfMetric (I := I) g)
        (fun a y'' => e₀.localFrame basisE a y'')
        ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y d i j) w :=
    fun d i j => ((lcChrist_e_mdiffOn e₀ g basisE d i j).mono hwsub).congr
      (fun z hz => chrInFrame_mono (I := I) (leviCivitaConnectionOfMetric (I := I) g)
        (fun a y' => e₀.localFrame basisE a y')
        (e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE) hwsub hz d i j)
  have hgsmW := fun k => (gCompField_mdiffOn e₀ g basisE k).mono hwsub
  have hTensorSmooth := fun k => (tensorComp_mdiffOn e₀ T basisE k).mono hwsub
  have hGinvW : ∀ z ∈ w, compL2 (ginvCompField (I := I) e₀ g basisE z) ≤
      inverseComponentBound (Module.finrank Real E) Bmax := by
    intro z hz
    simpa only [inverseComponentBound, Fintype.card_fin] using
      movingGinv_le (I := I) e₀ g gRef basisE Bmax hBmax0
        (fun v => (hequivW z hz v).1) eps heps0 hepsSm (fun i j => hGnear z hz i j)
  have hinvW : ∀ z ∈ w, ∀ c e : Fin (Module.finrank Real E),
      (∑ l, frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y') z
          (Fin.snoc (fun _ : Fin 1 => l) c) *
        ginvCompField (I := I) e₀ g basisE z (Fin.snoc (fun _ : Fin 1 => e) l)) =
      if c = e then 1 else 0 :=
    fun z hz c e => ginv_hinv (I := I) e₀ g basisE (hwsub hz) c e
  have hgB : ∀ z ∈ w, ∀ j : ℕ, 1 ≤ j → j ≤ N - 1 →
      compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) j z) ≤ lowerMetricJetBound N Cg := by
    intro z hz j h1 hjN
    have htow := compL2_tower_le (I := I) gRef gRef
      (Tensor0SBundle.metricTensorField (I := I) g)
      (fun a y' => e₀.localFrame basisE a y')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) hwopen hz
      (fun s A => hFwd z (hwsub hz) hz s A) j
    have hmc := metricDerivativeNorm_eq (I := I) g gRef j z
    have hcg := hmcd z hz j h1 (by omega)
    have hKgterm : (2 : Real) ^ (2 + j) * max (Cg j) 0 ≤ lowerMetricJetBound N Cg := by
      rw [lowerMetricJetBound]
      exact Finset.single_le_sum
        (f := fun j' => (2 : Real) ^ (2 + j') * max (Cg j') 0)
        (fun j' _ => by positivity) (Finset.mem_range.mpr (by omega))
    have h2p : (0 : Real) ≤ 2 ^ (2 + j) := by positivity
    calc compL2 (iterCovComp (I := I)
          (fun a y' => e₀.localFrame basisE a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (frameComp0S (I := I) (metricTensorField (I := I) g)
            (fun a y' => e₀.localFrame basisE a y')) j z)
        ≤ 2 ^ (2 + j) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + j)
            (iterCov (I := I) gRef 2
              (Tensor0SBundle.metricTensorField (I := I) g) j z)) := htow
      _ = 2 ^ (2 + j) * metricCovDerivNorm (I := I) j g gRef z := by rw [hmc]
      _ ≤ 2 ^ (2 + j) * max (Cg j) 0 :=
          mul_le_mul_of_nonneg_left (le_trans hcg (le_max_left _ _)) h2p
      _ ≤ lowerMetricJetBound N Cg := hKgterm
  have hDlow : ∀ c : ℕ, c < N - 1 → ∀ z ∈ w,
      compL2 (iterCovCompU (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (christoffelDifferenceField
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')) c z) ≤
      connectionDerivativeBound (Module.finrank Real E) N Bmax Cg c := by
    intro c hc z hz
    have h := hCLb c g hchrGw hgsmW (ginvCompField (I := I) e₀ g basisE)
      hinvW hGinvW (fun z' hz' j h1 h2 => hgB z' hz' j h1 (by omega)) z hz
    have hg := hgB z hz (c + 1) (by omega) (by omega)
    have hnn : (0 : Real) ≤ compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) (c + 1) z) := compL2_nonneg _
    rw [connectionDerivativeBound, connectionCoefficient]
    exact h.trans
      (mul_le_mul_of_nonneg_left (by nlinarith [hg]) (hCL0 c))
  have hDtop : ∀ z ∈ w,
      compL2 (iterCovCompU (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (christoffelDifferenceField
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) gRef)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')) (N - 1) z) ≤
      connectionCoefficient (Module.finrank Real E) N Bmax Cg (N - 1) *
        (1 + compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) gRef)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I) (metricTensorField (I := I) g)
          (fun a y' => e₀.localFrame basisE a y')) N z)) := by
    intro z hz
    have h := hCLb (N - 1) g hchrGw hgsmW (ginvCompField (I := I) e₀ g basisE)
      hinvW hGinvW (fun z' hz' j h1 h2 => hgB z' hz' j h1 h2) z hz
    rw [show N - 1 + 1 = N from by omega] at h
    simpa only [connectionCoefficient] using h
  have hTensorComp : ∀ z ∈ w, ∀ s : ℕ, s ≤ N →
      compL2 (iterCovComp (I := I)
        (fun a y' => e₀.localFrame basisE a y')
        (fun y' => christoffelSymbolInFrame
          (leviCivitaConnectionOfMetric (I := I) g)
          (fun a y'' => e₀.localFrame basisE a y'')
          ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
        (frameComp0S (I := I)
          T
          (fun a y' => e₀.localFrame basisE a y')) s z) ≤
        tensorComponentBound N Bmax tensorBound := by
    intro z hz s hsN
    have htow := compL2_tower_le (I := I) g gRef
      T
      (fun a y' => e₀.localFrame basisE a y')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) hwopen hz
      (fun s' A => hFwd z (hwsub hz) hz s' A) s
    have hswap := (Tensor0SBundle.normSq0S_le_of_metric_equiv (I := I) g gRef z (2 + s)
      hBmax1 (fun v => ⟨(hequivW z hz v).2.1, (hequivW z hz v).2.2⟩)
      (iterCov (I := I) g 2
        T s z)).2
    rw [zpow_natCast] at hswap
    have hnn := normSquare_nonneg (I := I) g z (2 + s)
      (iterCov (I := I) g 2
        T s z)
    have hsqv := hTensorPt z hz s hsN
    have hval : Tensor0SBundle.normSq0S (I := I) g z (2 + s)
        (iterCov (I := I) g 2
          T s z) ≤ tensorBound ^ 2 := by
      calc Tensor0SBundle.normSq0S (I := I) g z (2 + s)
            (iterCov (I := I) g 2
              T s z)
          = Real.sqrt (Tensor0SBundle.normSq0S (I := I) g z (2 + s)
              (iterCov (I := I) g 2
                T s z)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ tensorBound ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqv 2
    have hBp : (0 : Real) ≤ Bmax ^ (2 + s) := by positivity
    have hgRefBound : Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
        (iterCov (I := I) g 2
          T s z) ≤ Bmax ^ (2 + s) * tensorBound ^ 2 :=
      le_trans hswap (mul_le_mul_of_nonneg_left hval hBp)
    have hsqrtBound : Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
        (iterCov (I := I) g 2
          T s z)) ≤ Bmax ^ (2 + s) * tensorBound := by
      calc Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
            (iterCov (I := I) g 2
              T s z))
          ≤ Real.sqrt (Bmax ^ (2 + s) * tensorBound ^ 2) := Real.sqrt_le_sqrt hgRefBound
        _ = Real.sqrt (Bmax ^ (2 + s)) * Real.sqrt (tensorBound ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (Bmax ^ (2 + s)) * tensorBound := by
            rw [Real.sqrt_sq htensorBound0]
        _ ≤ Bmax ^ (2 + s) * tensorBound := by
            refine mul_le_mul_of_nonneg_right ?_ htensorBound0
            have h2 : (Bmax ^ (2 + s)) ≤ (Bmax ^ (2 + s)) ^ 2 := by
              have h1 : (1 : Real) ≤ Bmax ^ (2 + s) := one_le_pow₀ hBmax1
              nlinarith
            calc Real.sqrt (Bmax ^ (2 + s))
                ≤ Real.sqrt ((Bmax ^ (2 + s)) ^ 2) := Real.sqrt_le_sqrt h2
              _ = Bmax ^ (2 + s) := Real.sqrt_sq (by positivity)
    have h2mono : (2 : Real) ^ (2 + s) ≤ 2 ^ (2 + N) :=
      pow_le_pow_right₀ one_le_two (by omega)
    have hBmono : Bmax ^ (2 + s) ≤ Bmax ^ (2 + N) :=
      pow_le_pow_right₀ hBmax1 (by omega)
    calc compL2 (iterCovComp (I := I)
          (fun a y' => e₀.localFrame basisE a y')
          (fun y' => christoffelSymbolInFrame
            (leviCivitaConnectionOfMetric (I := I) g)
            (fun a y'' => e₀.localFrame basisE a y'')
            ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
          (frameComp0S (I := I)
            T
            (fun a y' => e₀.localFrame basisE a y')) s z)
        ≤ 2 ^ (2 + s) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef z (2 + s)
            (iterCov (I := I) g 2
              T s z)) := htow
      _ ≤ 2 ^ (2 + s) * (Bmax ^ (2 + s) * tensorBound) :=
          mul_le_mul_of_nonneg_left hsqrtBound (by positivity)
      _ ≤ 2 ^ (2 + N) * (Bmax ^ (2 + N) * tensorBound) := by
          have hb : Bmax ^ (2 + s) * tensorBound ≤ Bmax ^ (2 + N) * tensorBound :=
            mul_le_mul_of_nonneg_right hBmono htensorBound0
          have hnn2 : (0 : Real) ≤ Bmax ^ (2 + s) * tensorBound := by positivity
          calc (2 : Real) ^ (2 + s) * (Bmax ^ (2 + s) * tensorBound)
              ≤ 2 ^ (2 + N) * (Bmax ^ (2 + s) * tensorBound) :=
                mul_le_mul_of_nonneg_right h2mono hnn2
            _ ≤ 2 ^ (2 + N) * (Bmax ^ (2 + N) * tensorBound) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
      _ = tensorComponentBound N Bmax tensorBound := by rw [tensorComponentBound]; ring
  exact haN
    (fun y' => christoffelSymbolInFrame
      (leviCivitaConnectionOfMetric (I := I) g)
      (fun a y'' => e₀.localFrame basisE a y'')
      ((e₀.isLocalFrameOn_localFrame_baseSet I 1 basisE).mono hwsub) y')
    hchrGw
    (frameComp0S (I := I)
      T
      (fun a y' => e₀.localFrame basisE a y'))
    hTensorSmooth hDlow
    (frameComp0S (I := I) (metricTensorField (I := I) g)
      (fun a y' => e₀.localFrame basisE a y'))
    hDtop hTensorComp x hx

omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem fixedDerivativeEstimate
    [Module.Finite ℝ E]
    (T : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) ∞ 2)
    {U : Set M} (hU : IsOpen U)
    (gRef g : SmoothRiemannianMetric I M)
    (N : Nat) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : Nat → Real)
    (tensorBound : Real) (htensorBound0 : 0 ≤ tensorBound)
    (hequiv : MetricUniformEquivalentOn (I := I) U gRef g Bmax)
    (hBprev : ∀ r : Nat, 1 ≤ r → r < N → ∀ x ∈ U,
      metricCovDerivNorm (I := I) r g gRef x ≤ Cg r)
    (hTensor : ∀ s : Nat, s ≤ N → ∀ x ∈ U,
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) g x (2 + s)
          (iterCov (I := I) g 2 T s x)) ≤ tensorBound) :
    ∀ x ∈ U,
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
          (iterCov (I := I) gRef 2 T N x)) ≤
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg tensorBound).slope *
            metricCovDerivNorm (I := I) N g gRef x +
          (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg tensorBound).offset := by
  classical
  intro x hxU
  obtain ⟨basisE, u', eps, hopen, hxu, hsubB, heps0, hepsSm, hGnear,
      _hON, hFwd, hRev⟩ := exists_goodFrame_compBound (I := I) gRef x
  have hwopen : IsOpen (u' ∩ U) := hopen.inter hU
  have hxw : x ∈ u' ∩ U := ⟨hxu, hxU⟩
  have hwsub : u' ∩ U ⊆
      (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    Set.inter_subset_left.trans hsubB
  have hequivSymm := metricUniformEquivalentOn_symm (I := I) hequiv
  have hpack : ∀ z ∈ u' ∩ U, ∀ v : TangentSpace I z,
      Bmax⁻¹ * gRef.inner z v v ≤ g.inner z v v ∧
      Bmax⁻¹ * g.inner z v v ≤ gRef.inner z v v ∧
      gRef.inner z v v ≤ Bmax * g.inner z v v := by
    intro z hz v
    exact ⟨(hequiv.2 z hz.2 v).1, (hequivSymm.2 z hz.2 v).1,
      (hequivSymm.2 z hz.2 v).2⟩
  have hmcdW : ∀ z ∈ u' ∩ U, ∀ j : Nat, 1 ≤ j → j < N →
      metricCovDerivNorm (I := I) j g gRef z ≤ Cg j :=
    fun z hz j h1 hj => hBprev j h1 hj z hz.2
  have hTensorW : ∀ z ∈ u' ∩ U, ∀ s : Nat, s ≤ N →
      Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) g z (2 + s)
          (iterCov (I := I) g 2
            T s z)) ≤ tensorBound := by
    intro z hz s hs
    exact hTensor s hs z hz.2
  have hAN := localFixedDerivativeBound (I := I) T gRef
    (trivializationAt E (TangentSpace I : M → Type _) x) basisE
    hwopen hwsub eps heps0 hepsSm
    (fun z hz i j => hGnear z hz.1 i j)
    (fun z hz hzw s A => hFwd z hz hzw.1 s A)
    N hN Bmax hBmax1 Cg tensorBound htensorBound0 g hpack hmcdW hTensorW x hxw
  have hxbase : x ∈
      (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    hsubB hxu
  have hCu1 : (1 : Real) ≤ frameConstant (Module.finrank Real E) := by
    unfold frameConstant
    have hd0 : (0 : Real) ≤ Module.finrank Real E := Nat.cast_nonneg _
    nlinarith
  have hCuP0 : (0 : Real) ≤ frameConstant (Module.finrank Real E) ^ (2 + N) := by
    positivity
  have hframeBase :=
    (trivializationAt E (TangentSpace I : M → Type _) x)
      |>.isLocalFrameOn_localFrame_baseSet I 1 basisE
  have hframeW := hframeBase.mono hwsub
  have hLHS := sqrt_tower_le_compL2 (I := I) gRef
    T
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x).localFrame
      basisE a y')
    hframeW
    hwopen hxw (frameConstant (Module.finrank Real E)) hCu1
    (fun s A => by
      have hsum :
          (∑ I0, Tensor0SBundle.component0S (I := I)
            (hframeW.toBasisAt hxw) A I0 ^ 2) =
            ∑ I0, Tensor0SBundle.component0S (I := I)
              (hframeBase.toBasisAt hxbase) A I0 ^ 2 := by
        apply Finset.sum_congr rfl
        intro I0 _
        congr 1
      rw [frameConstant, hsum]
      simpa only [Fintype.card_fin] using hRev x hxbase hxu s A) N
  have hRHS := compL2_tower_le (I := I) gRef gRef
    (Tensor0SBundle.metricTensorField (I := I) g)
    (fun a y' => (trivializationAt E (TangentSpace I : M → Type _) x).localFrame
      basisE a y')
    (((trivializationAt E (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
      I 1 basisE).mono hwsub)
    hwopen hxw (fun s A => hFwd x hxbase hxu s A) N
  have hmc := metricDerivativeNorm_eq (I := I) g gRef N x
  have hComp0 :
      0 ≤ (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 :=
    comparisonCoefficients_fst_nonneg (Module.finrank Real E) N Bmax Cg tensorBound
      hBmax1 htensorBound0
  calc
    Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
          (iterCov (I := I) gRef 2 T N x))
        ≤ frameConstant (Module.finrank Real E) ^ (2 + N) *
            compL2 (iterCovComp (I := I)
              (fun a y' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y')
              (fun y' => christoffelSymbolInFrame
                (leviCivitaConnectionOfMetric (I := I) gRef)
                (fun a y'' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y'')
                (((trivializationAt E
                  (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                    I 1 basisE).mono hwsub) y')
              (frameComp0S (I := I)
                T
                (fun a y' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x) := hLHS
    _ ≤ frameConstant (Module.finrank Real E) ^ (2 + N) *
          ((comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 *
              compL2 (iterCovComp (I := I)
                (fun a y' => (trivializationAt E
                  (TangentSpace I : M → Type _) x).localFrame basisE a y')
                (fun y' => christoffelSymbolInFrame
                  (leviCivitaConnectionOfMetric (I := I) gRef)
                  (fun a y'' => (trivializationAt E
                    (TangentSpace I : M → Type _) x).localFrame basisE a y'')
                  (((trivializationAt E
                    (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                      I 1 basisE).mono hwsub) y')
                (frameComp0S (I := I) (metricTensorField (I := I) g)
                  (fun a y' => (trivializationAt E
                    (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x) +
            (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).2) :=
      mul_le_mul_of_nonneg_left hAN hCuP0
    _ ≤ frameConstant (Module.finrank Real E) ^ (2 + N) *
          ((comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 *
              (2 ^ (2 + N) * metricCovDerivNorm (I := I) N g gRef x) +
            (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).2) := by
      refine mul_le_mul_of_nonneg_left ?_ hCuP0
      refine add_le_add ?_ le_rfl
      refine mul_le_mul_of_nonneg_left ?_ hComp0
      calc
        compL2 (iterCovComp (I := I)
            (fun a y' => (trivializationAt E
              (TangentSpace I : M → Type _) x).localFrame basisE a y')
            (fun y' => christoffelSymbolInFrame
              (leviCivitaConnectionOfMetric (I := I) gRef)
              (fun a y'' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y'')
              (((trivializationAt E
                (TangentSpace I : M → Type _) x).isLocalFrameOn_localFrame_baseSet
                  I 1 basisE).mono hwsub) y')
            (frameComp0S (I := I) (metricTensorField (I := I) g)
              (fun a y' => (trivializationAt E
                (TangentSpace I : M → Type _) x).localFrame basisE a y')) N x)
            ≤ 2 ^ (2 + N) *
                Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x (2 + N)
                  (iterCov (I := I) gRef 2
                    (Tensor0SBundle.metricTensorField (I := I) g) N x)) := hRHS
        _ = 2 ^ (2 + N) * metricCovDerivNorm (I := I) N g gRef x := by
          rw [hmc]
    _ = (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg tensorBound).slope *
          metricCovDerivNorm (I := I) N g gRef x +
        (ricTowerCoeffs (Module.finrank Real E) N Bmax Cg tensorBound).offset := by
      change
        frameConstant (Module.finrank Real E) ^ (2 + N) *
            ((comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 *
                (2 ^ (2 + N) * metricCovDerivNorm (I := I) N g gRef x) +
              (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).2) =
          (frameConstant (Module.finrank Real E) ^ (2 + N) *
              (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).1 *
                2 ^ (2 + N)) *
              metricCovDerivNorm (I := I) N g gRef x +
            frameConstant (Module.finrank Real E) ^ (2 + N) *
              (comparisonCoefficients (Module.finrank Real E) N Bmax Cg tensorBound).2
      ring


omit [Module.Finite ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
/-- Suppose two metrics are uniformly equivalent and all fixed derivatives of
the moving metric strictly below order N are bounded. A bound Q for the tensor
and its first N moving covariant derivatives then gives a bound proportional to
Q times one plus the highest fixed derivative of the moving metric. The constant
is independent of the tensor, the moving metric, the point, and Q. -/
theorem exists_fixed_derivative_affine_bound [Module.Finite ℝ E]
    (ref : SmoothRiemannianMetric I M) (N : ℕ) (hN : 1 ≤ N)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (lower : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : SmoothRiemannianMetric I M)
      (T : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) ∞ 2) (Q : ℝ), 0 < Q →
      MetricUniformEquivalentOn (I := I) Set.univ ref g Λ →
      (∀ j, 1 ≤ j → j < N → ∀ y, metricCovDerivNorm (I := I) j g ref y ≤ lower j) →
      (∀ j ≤ N, ∀ y, Real.sqrt (normSq0S g y (2 + j) (iterCov g 2 T j y)) ≤ Q) →
      ∀ x, Real.sqrt (normSq0S ref x (2 + N) (iterCov ref 2 T N x)) ≤
        (C * Q) * (1 + metricCovDerivNorm (I := I) N g ref x) := by
  let c := ricTowerCoeffs (Module.finrank ℝ E) N Λ lower 1
  obtain ⟨hs, ho⟩ := ricCoeffs_nonneg (Module.finrank ℝ E) N Λ lower 1 hΛ zero_le_one
  refine ⟨c.slope + c.offset, add_nonneg hs ho, ?_⟩
  intro g T Q hQ heq hl hT x
  have hnorm (g' : SmoothRiemannianMetric I M) (j : ℕ) (y : M) :
      Real.sqrt (normSq0S g' y (2 + j) (iterCov g' 2 (Q⁻¹ • T) j y)) =
        Q⁻¹ * Real.sqrt (normSq0S g' y (2 + j) (iterCov g' 2 T j y)) := by
    rw [DifferentialGeometry.Geometry.Tensor.iterCov_smul]
    change Real.sqrt (normSq0S g' y (2 + j) (Q⁻¹ • (iterCov g' 2 T j y))) = _
    rw [sqrt_normSq0S_smul]
    simp only [abs_of_pos (inv_pos.mpr hQ)]
  have h := fixedDerivativeEstimate (Q⁻¹ • T) isOpen_univ ref g N hN Λ hΛ lower 1 zero_le_one
    heq (fun j hj hlt y _ => hl j hj hlt y)
    (fun j hj y _ => by
      rw [hnorm]
      exact (mul_le_mul_of_nonneg_left (hT j hj y) (inv_pos.mpr hQ).le).trans_eq
        (inv_mul_cancel₀ hQ.ne')) x (Set.mem_univ x)
  rw [hnorm] at h
  let A := Real.sqrt (normSq0S ref x (2 + N) (iterCov ref 2 T N x))
  let X := metricCovDerivNorm (I := I) N g ref x
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  change Q⁻¹ * A ≤ c.slope * X + c.offset at h
  have h' := mul_le_mul_of_nonneg_left h hQ.le
  rw [← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul] at h'
  calc A ≤ Q * (c.slope * X + c.offset) := h'
       _ ≤ (c.slope + c.offset) * Q * (1 + X) := by
          have hs' : 0 ≤ c.slope := hs
          have ho' : 0 ≤ c.offset := ho
          nlinarith only [mul_nonneg hQ.le hs', mul_nonneg (mul_nonneg hQ.le ho') hX]


end RicciFlow.Geometry.Metric

end

/-! ## MetricSpeedCovariantDerivatives -/

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # Integrable bounds for every fixed derivative of a moving metric

The derivative of the metric in time commutes with a fixed spatial connection.
The connection comparison bounds this derivative linearly in the highest fixed
metric derivative and the speed in the moving metric. Integrating the logarithm
of its squared norm plus one closes the induction.
-/

noncomputable section

namespace RicciFlow.Geometry.Metric

open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped _root_.Topology Manifold ContDiff Interval BigOperators RealInnerProductSpace

/-- An integrable coefficient in a linear growth estimate controls a trajectory
starting at zero, with no differentiability assumption on the coefficient. -/
private theorem norm_bound_of_integrable_growth {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f d : ℝ → F) (q : ℝ → ℝ) (hq : IntegrableOn q (Ioi 0))
    (hn : ∀ t ≥ 0, 0 ≤ q t) (hd : ∀ t ≥ 0, HasDerivAt f (d t) t)
    (hb : ∀ t ≥ 0, ‖d t‖ ≤ q t * (1 + ‖f t‖)) (h0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ Real.exp (4 * (∫ r in Ioi 0, q r)) := by
  let W (s : ℝ) := 1 + ‖f s‖ ^ 2
  let D (s : ℝ) := 2 * ⟪f s, d s⟫ / W s
  have hW (s : ℝ) : 0 < W s := by dsimp only [W]; positivity
  have hD (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun r => Real.log (W r)) (D s) s := by
    exact ((hd s hs).norm_sq.const_add 1).log (hW s).ne'
  have hDb (s : ℝ) (hs : 0 ≤ s) : |D s| ≤ 4 * q s := by
    have habs : |D s| = 2 * |⟪f s, d s⟫| / W s := by
      simp [D, abs_div, abs_mul, abs_of_pos (hW s)]
    rw [habs]
    apply (div_le_iff₀ (hW s)).mpr
    have h := (abs_real_inner_le_norm (f s) (d s)).trans
      (mul_le_mul_of_nonneg_left (hb s hs) (norm_nonneg _))
    have hf : ‖f s‖ ≤ 1 + ‖f s‖ ^ 2 := by nlinarith only [sq_nonneg (‖f s‖ - 1)]
    dsimp only [W]
    nlinarith only [h, mul_le_mul_of_nonneg_left hf (hn s hs), hn s hs]
  have hI : IntervalIntegrable q volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hq.mono_set Ioc_subset_Ioi_self)
  have hlog : |Real.log (W t) - Real.log (W 0)| ≤ ∫ r in 0..t, 4 * q r := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le ht
      (fun s hs => (hD s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hD s hs.1.le).differentiableAt.differentiableWithinAt)
      (Filter.Eventually.of_forall (fun s hs => ?_)) (hI.const_mul _)
    rw [(hD s hs.1.le).deriv, Real.norm_eq_abs]
    exact hDb s hs.1.le
  have hsum := intervalIntegral.integral_interval_add_Ioi hq (hq.mono_set (Ioi_subset_Ioi ht))
  have htail : 0 ≤ ∫ r in Ioi t, q r := setIntegral_nonneg measurableSet_Ioi
    (fun s hs => hn s (ht.trans hs.le))
  rw [intervalIntegral.integral_const_mul, show W 0 = 1 by simp [W, h0], Real.log_one,
    sub_zero, abs_le] at hlog
  have hlog' : Real.log (W t) ≤ 4 * (∫ r in Ioi 0, q r) := by linarith only [hlog.2, hsum, htail]
  calc ‖f t‖ ≤ W t := by dsimp only [W]; nlinarith only [sq_nonneg (‖f t‖ - 1)]
       _ = Real.exp (Real.log (W t)) := (Real.exp_log (hW t)).symm
       _ ≤ _ := Real.exp_le_exp.mpr hlog'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- On a fixed reference connection, actual time differentiation commutes with
each iterated covariant derivative of the metric tensor. -/
theorem IsMetricVelocity.fixed_jet_hasDerivAt
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (ref : SmoothRiemannianMetric I M) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : M)
    (slots : Fin (2 + m) → TangentSpace I x) :
    HasDerivAt (fun r => iterCov ref 2 (metricTensorField (g r)) m x slots)
      (iterCov ref 2 (v t) m x slots) t := by
  let G (s : ℝ) := metricTensorField (g s)
  have hbase (s : ℝ) (hs : s ∈ Ici 0) (y : M) (w : Fin 2 → TangentSpace I y) :
      HasDerivWithinAt (fun r => G r y w) (v s y w) univ s := by
    have heq : vec2 (I := I) (w 0) (w 1) = w := by funext i; fin_cases i <;> simp [vec2]
    simpa only [G, metricTensorField_apply, heq] using (hv s hs y (w 0) (w 1)).hasDerivWithinAt
  have hS (s : ℝ) (hs : s ∈ Ici 0) (y : M) {k : ℕ}
      (Y : Fin (k + 2) → ContMDiffSection I E ∞ (TangentSpace I)) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => covDerivOfField ref (G p.1) k p.2 (fun j => Y j p.2)) (s, y) := by
    apply (covDerivOfField_eval_contMDiffAt (I := I) ref G (t := s) (x := y) ?_ k Y).of_le
      (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    intro Z
    simpa only [G, metricTensorField_apply] using hg.pairSmoothAt (x := y) (hreg s hs) Z
  have hspace (T : Tensor0SField (I := I) (M := M) ∞ 2) (k : ℕ)
      (Y : Fin (k + 2) → ContMDiffSection I E ∞ (TangentSpace I)) (y : M) :
      MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun z => covDerivOfField ref T k z (fun j => Y j z)) y :=
    (covDerivOfField_eval_smoothAt (I := I) ref T
      (fun Z => tensor0SField_eval_smooth_slots_contMDiffAt T Z y) k Y).mdifferentiableAt (by simp)
  have hswap := covDerivOfField_swapRegularity (I := I) ref G v univ (Ici 0) (subset_univ _)
    (fun _ => univ_mem) m hbase (fun k _ Y s hs y => hS s hs y Y)
    (fun k _ Y s _ y => hspace (G s) k Y y) (fun k _ Y s _ y => hspace (v s) k Y y)
  have h := covDerivOfField_eval_hasDerivWithinAt (I := I) ref G v univ (Ici 0) m hbase hswap
    m le_rfl t ht x (slots ∘ (acEquiv m).symm)
  simp only [covDerivOfField_eq_iterCov, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply, Function.comp_def, Equiv.symm_apply_apply,
    hasDerivWithinAt_univ] at h
  exact h


/-- A bound on each intrinsic Hilbert norm of the actual velocity, including
order zero, uniform in space. Each order may use its own function of time. -/
def HasMovingVelocityBounds (g : ℝ → SmoothRiemannianMetric I M)
    (v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2) (a : ℕ → ℝ → ℝ) : Prop :=
  ∀ m t, 0 ≤ t → ∀ x,
    Real.sqrt (normSq0S (g t) x (2 + m) (iterCov (g t) 2 (v t) m x)) ≤ a m t

omit [I.Boundaryless] in
/-- The tensor Hilbert norm in order zero controls the relative speed on a
pair of arbitrary vectors. -/
theorem HasMovingVelocityBounds.relative
    {g : ℝ → SmoothRiemannianMetric I M} {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2}
    {a : ℕ → ℝ → ℝ} (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v) :
    HasRelativeMetricSpeedBound g (a 0) := by
  intro t ht x u w
  refine ⟨_, (hv t ht x u w).hasDerivWithinAt, ?_⟩
  have he := abs_apply_le_norm0S (g t) x 2 (v t x) (vec2 u w)
  have h0 := h 0 t ht x
  change Real.sqrt (normSq0S (g t) x 2 (v t x)) ≤ a 0 t at h0
  simp only [Fin.prod_univ_two, vec2] at he
  exact he.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private theorem exists_order_envelope (a : ℕ → ℝ → ℝ)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) (m : ℕ) :
    ∃ q : ℝ → ℝ, IntegrableOn q (Ioi 0) ∧ (∀ t ≥ 0, 0 < q t) ∧
      ∀ j ≤ m, ∀ t ≥ 0, a j t ≤ q t := by
  let S (t : ℝ) := ∑ j ∈ Finset.range (m + 1), a j t
  refine ⟨fun t => Real.exp (-t) + S t,
    (integrableOn_exp_neg_Ioi 0).add (integrable_finsetSum _ fun j _ => hi j), ?_, ?_⟩
  · intro t ht
    exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (Finset.sum_nonneg fun j _ => hn j t ht)
  · intro j hj t ht
    have hs : a j t ≤ S t := Finset.single_le_sum (fun k _ => hn k t ht)
      (Finset.mem_range.mpr (by omega : j < m + 1))
    linarith only [hs, Real.exp_pos (-t)]

private noncomputable def fixedComponents (ref : SmoothRiemannianMetric I M)
    (x : M) (m : ℕ) (basis : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x)))
      ℝ (TangentSpace I x)) (T : Tensor0SField (I := I) (M := M) ∞ 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (2 + m) → Fin (Module.finrank ℝ (TangentSpace I x)) => ℝ)).symm
    (fun i => (iterCov ref 2 T m x) (fun j => basis (i j)))

omit [I.Boundaryless] in
private theorem fixedComponents_norm (ref : SmoothRiemannianMetric I M)
    (x : M) (m : ℕ) (basis : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x)))
      ℝ (TangentSpace I x)) (hinv : MetricInverseInBasis ref x basis identityInvMetric)
    (T : Tensor0SField (I := I) (M := M) ∞ 2) :
    ‖fixedComponents ref x m basis T‖ =
      Real.sqrt (normSq0S ref x (2 + m) (iterCov ref 2 T m x)) := by
  classical
  rw [EuclideanSpace.norm_eq, normSq0S_identity_eq_sum_sq ref x (2 + m) basis hinv]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [fixedComponents, PiLp.continuousLinearEquiv_symm_apply, Real.norm_eq_abs, sq_abs,
    component0S_apply]

private theorem fixedComponents_hasDerivAt
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (ref : SmoothRiemannianMetric I M) (x : M) (m : ℕ)
    (basis : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun r => fixedComponents ref x m basis (metricTensorField (g r)))
      (fixedComponents ref x m basis (v s)) s := by
  let e := PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (2 + m) → Fin (Module.finrank ℝ (TangentSpace I x)) => ℝ)
  apply e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  exact hv.fixed_jet_hasDerivAt hg hreg ref m hs x (fun j => basis (i j))

private theorem fixed_metric_derivative_bound
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (m : ℕ) (hm : 0 < m) (q : ℝ → ℝ) (hi : IntegrableOn q (Ioi 0))
    (hn : ∀ t ≥ 0, 0 ≤ q t)
    (hb : ∀ t ≥ 0, ∀ x, Real.sqrt (normSq0S (g 0) x (2 + m)
      (iterCov (g 0) 2 (v t) m x)) ≤ q t * (1 + metricCovDerivNorm m (g t) (g 0) x)) :
    ∀ t ≥ 0, ∀ x, metricCovDerivNorm m (g t) (g 0) x ≤ Real.exp (4 * ∫ r in Ioi 0, q r) := by
  classical
  intro t ht x
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (g 0) x
  have hinv : MetricInverseInBasis (g 0) x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h := metricInverseInBasis_of_orthonormal (g 0) basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  let F (s : ℝ) := fixedComponents (g 0) x m basis (metricTensorField (g s))
  let V (s : ℝ) := fixedComponents (g 0) x m basis (v s)
  have hF (s : ℝ) : ‖F s‖ = metricCovDerivNorm m (g s) (g 0) x :=
    (fixedComponents_norm (g 0) x m basis hinv _).trans (metricDerivativeNorm_eq _ _ m x).symm
  have hF0 : F 0 = 0 := by
    apply norm_eq_zero.mp
    rw [hF, show m = (m - 1) + 1 by omega, covNorm_self_succ]
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivAt F (V s) s :=
    fixedComponents_hasDerivAt hv hg hreg (g 0) x m basis hs
  rw [← hF]
  apply norm_bound_of_integrable_growth F V q hi hn hd _ hF0 ht
  intro s hs
  simpa only [V, fixedComponents_norm (g 0) x m basis hinv, hF] using hb s hs x

omit [I.Boundaryless] in
private theorem HasMovingVelocityBounds.equivalence
    {g : ℝ → SmoothRiemannianMetric I M} {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2}
    {a : ℕ → ℝ → ℝ} (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hi : IntegrableOn (a 0) (Ioi 0)) (hn : ∀ t ≥ 0, 0 ≤ a 0 t) :
    let C := Real.exp (∫ r in Ioi 0, a 0 r)
    1 ≤ C ∧ ∀ t ≥ 0, MetricUniformEquivalentOn univ (g 0) (g t) C ∧
      MetricUniformEquivalentOn univ (g t) (g 0) C := by
  let C := Real.exp (∫ r in Ioi 0, a 0 r)
  have hC : 1 ≤ C := Real.one_le_exp (setIntegral_nonneg measurableSet_Ioi fun t ht => hn t ht.le)
  refine ⟨hC, fun t ht => ?_⟩
  have he : MetricUniformEquivalentOn univ (g 0) (g t) C := by
    refine ⟨hC, fun x _ u => ?_⟩
    simpa only [C, ← Real.exp_neg] using (h.relative hv).metric_equivalence hi hn ht x u
  refine ⟨he, hC, fun x _ u => ?_⟩
  obtain ⟨hL, hU⟩ := he.2 x (mem_univ x) u
  have hp : 0 < C := zero_lt_one.trans_le hC
  exact ⟨(inv_mul_le_iff₀ hp).mpr hU, (inv_mul_le_iff₀ hp).mp hL⟩

/-- All fixed covariant derivatives of the evolving metric are uniformly
bounded in space and time. The bounds follow from the integrable moving
velocity derivatives and their actual time evolution. -/
theorem HasMovingVelocityBounds.exists_fixed_metric_bounds
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∀ m, ∃ L : ℝ, 0 ≤ L ∧ (1 ≤ m → ∀ t ≥ 0, ∀ x, metricCovDerivNorm m (g t) (g 0) x ≤ L) := by
  classical
  obtain ⟨hΛ, heq⟩ := h.equivalence hv (hi 0) (hn 0)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : 1 ≤ m
    · have hlow (j : ℕ) : ∃ L : ℝ, 0 ≤ L ∧
          (1 ≤ j → j < m → ∀ t ≥ 0, ∀ x, metricCovDerivNorm j (g t) (g 0) x ≤ L) := by
        by_cases hj : j < m
        · obtain ⟨L, hL, hB⟩ := ih j hj
          exact ⟨L, hL, fun hpos _ => hB hpos⟩
        · exact ⟨0, le_rfl, fun _ hlt => (hj hlt).elim⟩
      choose lower _ hlow using hlow
      obtain ⟨C, hC, hcomp⟩ := exists_fixed_derivative_affine_bound (g 0) m hm hΛ lower
      obtain ⟨q, hqi, hqn, hqa⟩ := exists_order_envelope a hi hn m
      refine ⟨_, (Real.exp_pos _).le, fun _ =>
        fixed_metric_derivative_bound hv hg hreg m hm (fun s => C * q s) (hqi.const_mul C)
          (fun s hs => mul_nonneg hC (hqn s hs).le) ?_⟩
      intro t ht
      exact hcomp (g t) (v t) (q t) (hqn t ht) (heq t ht).1
        (fun j hj hlt x => hlow j hj hlt t ht x)
        (fun j hj x => (h j t ht x).trans (hqa j hj t ht))
    · exact ⟨0, le_rfl, fun hpos => (hm hpos).elim⟩


/-- At each time a *single* bound Q for the first m moving derivatives of
the velocity controls its m-th fixed derivative, with a time-independent
factor. This preserves a common decay rate for orders up to m. -/
theorem HasMovingVelocityBounds.exists_fixed_velocity_factor
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ Q : ℝ, 0 < Q → (∀ j ≤ m, a j t ≤ Q) → ∀ x,
      Real.sqrt (normSq0S (g 0) x (2 + m) (iterCov (g 0) 2 (v t) m x)) ≤ B * Q := by
  classical
  choose L hL hmetric using h.exists_fixed_metric_bounds hv hg hreg hi hn
  let C := Real.exp (∫ r in Ioi 0, a 0 r)
  obtain ⟨hC, heq⟩ := h.equivalence hv (hi 0) (hn 0)
  intro m
  by_cases hm : 1 ≤ m
  · obtain ⟨B, hB, hcomp⟩ := exists_fixed_derivative_affine_bound (g 0) m hm hC L
    refine ⟨B * (1 + L m), mul_nonneg hB (by linarith only [hL m]), fun t ht Q hQ hqa x => ?_⟩
    have hb := hcomp (g t) (v t) Q hQ (heq t ht).1
      (fun j hj _ y => hmetric j hj t ht y) (fun j hj y => (h j t ht y).trans (hqa j hj)) x
    calc _ ≤ (B * Q) * (1 + metricCovDerivNorm m (g t) (g 0) x) := hb
         _ ≤ (B * Q) * (1 + L m) := mul_le_mul_of_nonneg_left
              (add_le_add_right (hmetric m hm t ht x) 1) (mul_nonneg hB hQ.le)
         _ = _ := by ring
  · have hm0 : m = 0 := by omega
    subst m
    refine ⟨C, (Real.exp_pos _).le, fun t ht Q _ hqa x => ?_⟩
    have hs := sqrt_normSq0S_le_of_metric_equiv (g t) (g 0) x 2 hC
      ((heq t ht).2.2 x (mem_univ x)) (v t x)
    have ha := h 0 t ht x
    change Real.sqrt (normSq0S (g t) x 2 (v t x)) ≤ a 0 t at ha
    change Real.sqrt (normSq0S (g 0) x 2 (v t x)) ≤ C * Q
    rw [Real.sqrt_sq (zero_le_one.trans hC)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (ha.trans (hqa 0 le_rfl)) (Real.exp_pos _).le)

-- End of HasMovingVelocityBounds.exists_fixed_velocity_factor

/-- The actual velocity has integrable uniform bounds in all covariant
derivatives for the single connection of the initial metric. -/
theorem HasMovingVelocityBounds.exists_fixed_velocity_bounds
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∀ m, ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧ (∀ t ≥ 0, 0 ≤ b t) ∧
      ∀ t ≥ 0, ∀ x, Real.sqrt (normSq0S (g 0) x (2 + m) (iterCov (g 0) 2 (v t) m x)) ≤ b t := by
  intro m
  obtain ⟨B, hB, hF⟩ := h.exists_fixed_velocity_factor hv hg hreg hi hn m
  obtain ⟨q, hqi, hqp, hqa⟩ := exists_order_envelope a hi hn m
  exact ⟨fun t => B * q t, hqi.const_mul B, fun t ht => mul_nonneg hB (hqp t ht).le,
    fun t ht => hF t ht (q t) (hqp t ht) (fun j hj => hqa j hj t ht)⟩

/-- Integrating the fixed covariant derivative of the actual velocity controls
the difference of metric jets at any two times, in the initial metric units. -/
theorem IsMetricVelocity.metric_derivative_tail
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (m : ℕ) (b : ℝ → ℝ) (hi : IntegrableOn b (Ioi 0)) (hn : ∀ t ≥ 0, 0 ≤ b t)
    (hb : ∀ t ≥ 0, ∀ x,
      Real.sqrt (normSq0S (g 0) x (2 + m) (iterCov (g 0) 2 (v t) m x)) ≤ b t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : M) :
    metricDerivNorm m (g s) (g t) (g 0) x ≤ ∫ r in Ioi s, b r := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (g 0) x
  have hinv : MetricInverseInBasis (g 0) x basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h := metricInverseInBasis_of_orthonormal (g 0) basis hON
    intro i j
    simpa [identityInvMetric, diagonalInvMetric] using h i j
  let F (r : ℝ) := fixedComponents (g 0) x m basis (metricTensorField (g r))
  let V (r : ℝ) := fixedComponents (g 0) x m basis (v r)
  have hdiff : fixedComponents (g 0) x m basis (metricTensorField (g t) - metricTensorField (g s)) =
      F t - F s := by
    unfold F fixedComponents
    rw [← map_sub]
    congr 1
    funext i
    rw [DifferentialGeometry.CheegerGromovCompactness.iterCov_sub]
    rfl
  have hnorm : ‖F t - F s‖ = metricDerivNorm m (g s) (g t) (g 0) x := by
    rw [← hdiff, fixedComponents_norm _ _ _ basis hinv, metricDerivNorm_symm,
      metricDerivNorm_eq_iterCov _ _ _ _ basis hinv]
  have hd (r : ℝ) (hr : 0 ≤ r) : HasDerivAt F (V r) r :=
    fixedComponents_hasDerivAt hv hg hreg (g 0) x m basis hr
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    (hi.mono_set (fun r hr => hs.trans_lt hr.1))
  have hΔ : ‖F t - F s‖ ≤ ∫ r in s..t, b r := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le hst
      (fun r hr => (hd r (hs.trans hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (hs.trans hr.1.le)).differentiableAt.differentiableWithinAt)
      (Filter.Eventually.of_forall (fun r hr => ?_)) hI
    rw [(hd r (hs.trans hr.1.le)).deriv]
    exact (fixedComponents_norm _ _ _ basis hinv _).le.trans (hb r (hs.trans hr.1.le) x)
  have hsum := intervalIntegral.integral_interval_add_Ioi (hi.mono_set (Ioi_subset_Ioi hs))
    (hi.mono_set (Ioi_subset_Ioi (hs.trans hst)))
  have htail : 0 ≤ ∫ r in Ioi t, b r := setIntegral_nonneg measurableSet_Ioi
    (fun r hr => hn r ((hs.trans hst).trans hr.le))
  rw [← hnorm]
  linarith only [hΔ, hsum, htail]

/-- The zero-order bound follows by comparing the two inner products in a
moving orthonormal basis. Together with the positive-order induction it gives
fixed-gauge precompactness for every time sequence. -/
theorem HasMovingVelocityBounds.exists_all_fixed_metric_bounds
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∀ m, ∃ L : ℝ, ∀ t ≥ 0, ∀ x, metricCovDerivNorm m (g t) (g 0) x ≤ L := by
  intro m
  by_cases hm : 1 ≤ m
  · obtain ⟨L, _, hL⟩ := h.exists_fixed_metric_bounds hv hg hreg hi hn m
    exact ⟨L, hL hm⟩
  · have hm0 : m = 0 := by omega
    subst m
    obtain ⟨hC, heq⟩ := h.equivalence hv (hi 0) (hn 0)
    exact ⟨_, fun t ht x => covNorm0_le (g t) (g 0) x hC ((heq t ht).2.2 x (mem_univ x))⟩

end RicciFlow.Geometry.Metric

end

/-! ## MetricSpeedSmoothLimit -/

/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-! # Smooth convergence on the original manifold from the moving metric velocity

All time hypotheses concern the actual velocity and its derivatives in the
evolving metric. The moving-to-fixed estimate gives integrable speeds in one
connection. A fixed-gauge compactness argument on the integer times supplies a
smooth metric. Each fixed derivative moves by at most the integral of its speed,
so the same metric is approached at every real time. The final comparison
identifies these bounds with ordinary derivatives of metric coefficients in
fixed charts.
-/

noncomputable section

namespace RicciFlow.Geometry.Metric

open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Topology Manifold ContDiff Interval BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A single smooth metric on the original manifold, with a uniform error at
every order and every time. Any integrable speed bound in the fixed connection
gives its own quantitative tail. -/
theorem HasMovingVelocityBounds.exists_smooth_metric_limit_with_tails [Nonempty M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∃ G : SmoothRiemannianMetric I M, ∀ m (b : ℝ → ℝ), IntegrableOn b (Ioi 0) →
      (∀ t ≥ 0, 0 ≤ b t) → (∀ t ≥ 0, ∀ x, Real.sqrt (normSq0S (g 0) x (2 + m)
        (iterCov (g 0) 2 (v t) m x)) ≤ b t) →
      ∀ t ≥ 0, ∀ x, metricDerivNorm m (g t) G (g 0) x ≤ ∫ r in Ioi t, b r := by
  classical
  choose L hL using h.exists_all_fixed_metric_bounds hv hg hreg hi hn
  let seq (k : ℕ) := g (k : ℝ)
  obtain ⟨φ, hφ, G, hG⟩ := metricCInf_refs (I := I) (inferInstance : Nonempty M) (g 0)
    (fun _ => g 0) seq (fun _ q _ _ _ => ⟨L q, fun k x _ => hL q k k.cast_nonneg x⟩)
    ⟨Real.exp (-(∫ r in Ioi 0, a 0 r)), Real.exp_pos _,
      fun k x u => ((h.relative hv).metric_equivalence (hi 0) (hn 0) k.cast_nonneg x u).1⟩
  refine ⟨G, fun m b hbi hbn hbd t ht x => ?_⟩
  by_contra! hbad
  let ε := metricDerivNorm m (g t) G (g 0) x - ∫ r in Ioi t, b r
  have hε : 0 < ε := sub_pos.mpr hbad
  obtain ⟨k, hk⟩ := hG {x} (isCompact_singleton) m ε hε
  obtain ⟨n, hn'⟩ := exists_nat_gt t
  let j := max n k
  have hnj : n ≤ φ j := (le_max_left _ _).trans (hφ.id_le j)
  have htt : t ≤ (φ j : ℝ) := hn'.le.trans (by exact_mod_cast hnj)
  have hfirst := hv.metric_derivative_tail hg hreg m b hbi hbn hbd ht htt x
  have hsecond := (derivNorm_le_sup (I := I) isCompact_singleton le_rfl _ _ (g 0)
    (mem_singleton x)).trans_lt (hk j (le_max_right _ _))
  have htri := metricDerivNorm_triangle m (g t) (seq (φ j)) G (g 0) x
  dsimp only [seq] at htri hsecond
  linarith only [hfirst, hsecond, htri]

/-- Integrable uniform bounds on the moving derivatives of the actual velocity
give a smooth limit in every fixed covariant derivative, uniformly in space. -/
theorem HasMovingVelocityBounds.exists_smooth_metric_limit [Nonempty M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {a : ℕ → ℝ → ℝ}
    (h : HasMovingVelocityBounds g v a) (hv : IsMetricVelocity g v)
    (hg : MetricFamilySmoothOn (I := I) D g) (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t)
    (hi : ∀ j, IntegrableOn (a j) (Ioi 0)) (hn : ∀ j t, 0 ≤ t → 0 ≤ a j t) :
    ∃ G : SmoothRiemannianMetric I M, ∃ b : ℕ → ℝ → ℝ,
      (∀ m, IntegrableOn (b m) (Ioi 0)) ∧ (∀ m t, 0 ≤ t → 0 ≤ b m t) ∧
      ∀ m t, 0 ≤ t → ∀ x, metricDerivNorm m (g t) G (g 0) x ≤ ∫ r in Ioi t, b m r := by
  obtain ⟨G, hG⟩ := h.exists_smooth_metric_limit_with_tails hv hg hreg hi hn
  choose b hbi hbn hbd using h.exists_fixed_velocity_bounds hv hg hreg hi hn
  exact ⟨G, b, hbi, hbn, fun m => hG m (b m) (hbi m) (hbn m) (hbd m)⟩

-- End of HasMovingVelocityBounds.exists_smooth_metric_limit

/-- If the moving m-th derivative of the true metric velocity decays
exponentially with rate β(m), and these positive rates decrease with order,
the same rates hold for the fixed derivatives of the difference from a
single smooth limiting metric. -/
theorem HasMovingVelocityBounds.exists_smooth_metric_limit_of_exponential [Nonempty M]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    {v : ℝ → Tensor0SField (I := I) (M := M) ∞ 2} {A β : ℕ → ℝ}
    (h : HasMovingVelocityBounds g v (fun j t => A j * Real.exp (-β j * t)))
    (hv : IsMetricVelocity g v) (hg : MetricFamilySmoothOn (I := I) D g)
    (hreg : ∀ t ≥ 0, D.regular ∈ 𝓝 t) (hA : ∀ j, 0 ≤ A j)
    (hβ : ∀ j, 0 < β j) (hmono : Antitone β) :
    ∃ G : SmoothRiemannianMetric I M, ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ x,
      metricDerivNorm m (g t) G (g 0) x ≤ B * Real.exp (-β m * t) := by
  classical
  let a (j : ℕ) (r : ℝ) := A j * Real.exp (-β j * r)
  have hi (j : ℕ) : IntegrableOn (a j) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (hβ j)) 0).const_mul _
  have hn (j : ℕ) (r : ℝ) (_ : 0 ≤ r) : 0 ≤ a j r := mul_nonneg (hA j) (Real.exp_pos _).le
  obtain ⟨G, hG⟩ := h.exists_smooth_metric_limit_with_tails hv hg hreg hi hn
  refine ⟨G, fun m => ?_⟩
  obtain ⟨C, hC, he⟩ := h.exists_fixed_velocity_factor hv hg hreg hi hn m
  let S := 1 + ∑ j ∈ Finset.range (m + 1), A j
  have hS : 0 < S := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => hA j)
  let b (r : ℝ) := (C * S) * Real.exp (-β m * r)
  have hbi : IntegrableOn b (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (hβ m)) 0).const_mul _
  have hbn (r : ℝ) (_ : 0 ≤ r) : 0 ≤ b r :=
    mul_nonneg (mul_nonneg hC hS.le) (Real.exp_pos _).le
  have hbd (r : ℝ) (hr : 0 ≤ r) (y : M) :
      Real.sqrt (normSq0S (g 0) y (2 + m) (iterCov (g 0) 2 (v r) m y)) ≤ b r := by
    have hj (j : ℕ) (hjm : j ≤ m) : A j ≤ S := by
      have hs := Finset.single_le_sum (s := Finset.range (m + 1)) (f := A) (fun k _ => hA k)
        (Finset.mem_range.mpr (by omega : j < m + 1))
      dsimp only [S]
      linarith
    have hcommon (j : ℕ) (hjm : j ≤ m) : a j r ≤ S * Real.exp (-β m * r) := by
      exact mul_le_mul (hj j hjm) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (hmono hjm)) hr)) (Real.exp_pos _).le hS.le
    have hfixed := he r hr _ (mul_pos hS (Real.exp_pos _)) hcommon y
    simpa only [b, mul_assoc] using hfixed
  refine ⟨C * S / β m, div_nonneg (mul_nonneg hC hS.le) (hβ m).le, fun t ht x => ?_⟩
  have htail := hG m b hbi hbn hbd t ht x
  dsimp only [b] at htail
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (hβ m))] at htail
  convert htail using 1
  ring

-- End of HasMovingVelocityBounds.exists_smooth_metric_limit_of_exponential

/-- Any all-orders fixed-covariant tail estimate gives quantitative convergence
for ordinary partial derivatives of the actual metric coefficients, uniformly
on a compact part of a fixed coordinate chart. One constant works for every
time, point, and pair of frame indices on that chart. -/
theorem chart_derivative_tail_of_metric_derivative_tail
    (g : ℝ → SmoothRiemannianMetric I M) (G ref : SmoothRiemannianMetric I M)
    (b : ℕ → ℝ → ℝ) (h : ∀ m t, 0 ≤ t → ∀ x,
      metricDerivNorm m (g t) G ref x ≤ ∫ r in Ioi t, b m r)
    (p : M) {K : Set E} (hK : IsCompact K) (hKs : K ⊆ (extChartAt I p).target) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ z ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
      ‖iteratedFDeriv ℝ m (chartGramOnE (I := I) (g t) p i j) z -
        iteratedFDeriv ℝ m (chartGramOnE (I := I) G p i j) z‖ ≤
        C * ∑ k ∈ Finset.range (m + 1), ∫ r in Ioi t, b k r := by
  let U := (extChartAt I p).symm '' K
  have hU : IsCompact U := hK.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKs)
  have hUs : U ⊆ (chartAt H p).source := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target (hKs hy)
  obtain ⟨C, hC, he⟩ := chartJet_sub_le ref p hU hUs m
  refine ⟨C, hC, fun t ht z hz i j => ?_⟩
  have hjet := he (g t) G ((extChartAt I p).symm z) ⟨z, hz, rfl⟩ i j
  rw [(extChartAt I p).right_inv (hKs hz)] at hjet
  exact hjet.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h k t ht _) hC)

-- End of chart_derivative_tail_of_metric_derivative_tail

end RicciFlow.Geometry.Metric

end

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
