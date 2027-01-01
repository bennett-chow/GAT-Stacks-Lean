/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedCollarScalar

/-!
# Escape of centers of large smooth cylindrical collars

Proposition 3.8 of Bamler–Chow–Deng–Ma–Zhang uses physical collars of increasing
radius. A witness of positive scalar curvature is provided by a center of one
collar in the family. Uniformly small scalar throughout later collars then forces
their centers away from every compact set. This argument also works for balls in
an orbifold's underlying distance when the marked collars are in its regular locus.
-/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantLaw
namespace BryantBlueprint.MarkedRoundCylinderConvergence
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} (D : MarkedRoundCylinderConvergence g)

/-- The scalar of the original metric tends uniformly to zero on the entire middle slab. -/
theorem scalar_uniform :
    TendstoUniformlyOn (fun n z => metricScalarAt g (D.chart n z)) (fun _ => 0) atTop
      (univ ×ˢ Icc (-1 : ℝ) 1) := by
  have hsc := (Metric.tendstoUniformlyOn_iff.mp D.scaled_scalar_uniform) 1 one_pos
  let A := 6 / D.linkScale
  have hA : 0 < A := div_pos (by norm_num) D.linkScale_pos
  have hc : Tendsto (fun n => D.scale n ^ 2 * (A + 1)) atTop (𝓝 0) := by
    simpa using (D.scale_zero.pow 2).mul_const (A+1)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hc.eventually_lt_const hε,hsc] with n hn hs z hz
  let a := D.scale n ^ 2
  let R := metricScalarAt g (D.chart n z)
  have ha : 0 < a := sq_pos_of_pos (D.scale_pos n)
  have h₁ : |A - a⁻¹ * R| < 1 := hs z hz
  have h₂ : |a⁻¹ * R| ≤ A + 1 := abs_le.mpr (by
    obtain ⟨hL,hR⟩ := abs_lt.mp h₁
    constructor <;> linarith)
  change |0 - R| < ε
  rw [zero_sub,abs_neg]
  have he : |R| = a * |a⁻¹ * R| := by
    rw [← abs_of_pos ha,← abs_mul,abs_of_pos ha,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  exact he.trans_le (mul_le_mul_of_nonneg_left h₂ ha.le) |>.trans_lt hn

/-- If the middle slabs contain increasing physical balls, the marked centers escape
every compact set of that physical ambient space. An injective identification suffices
for transporting the positive scalar witness. -/
theorem center_escapes_of_ball_subset {X : Type*} [MetricSpace X]
    (j : M → X) (hj : Function.Injective j) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hball : ∀ᶠ n in atTop, ball (j (D.chart n (D.angle, 0))) (r n) ⊆
      (j ∘ D.chart n) '' (univ ×ˢ Icc (-1 : ℝ) 1)) :
    Tendsto (fun n => D.chart n (D.angle, 0)) atTop (comap j (cocompact X)) := by
  obtain ⟨i,hi⟩ := D.eventually_positive_center_scalar.exists
  let p := D.chart i (D.angle, 0)
  have hp : 0 < metricScalarAt g p := hi
  have hs := Metric.tendstoUniformlyOn_iff.mp D.scalar_uniform (metricScalarAt g p) hp
  apply tendsto_comap_iff.mpr
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop (j p)
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [hr.eventually_gt_atTop B,hball,hs] with n hn hb hscalar
  by_contra! h
  have hpball : j p ∈ ball (j (D.chart n (D.angle, 0))) (r n) := by
    rw [mem_ball,dist_comm]
    exact h.trans hn
  obtain ⟨z,hz,he⟩ := hb hpball
  have he' : D.chart n z = p := hj he
  have hh := hscalar z hz
  rw [he',Real.dist_eq,zero_sub,abs_neg,abs_of_pos hp] at hh
  exact lt_irrefl _ hh

/-- The fully marked sequence on the ambient physical end obtained from smooth cylindrical
convergence and the usual inclusion of expanding pointed balls in the chart images. -/
def toEscapingOfBallSubset {X : Type*} [MetricSpace X] (j : M → X) (hj : Function.Injective j)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hball : ∀ᶠ n in atTop, ball (j (D.chart n (D.angle, 0))) (r n) ⊆
      (j ∘ D.chart n) '' (univ ×ˢ Icc (-1 : ℝ) 1)) :
    MarkedRoundCylinderSequence g (comap j (cocompact X)) :=
  { D with center_escapes := D.center_escapes_of_ball_subset j hj hr hball }

/-- On a smooth steady singularity model, the marked convergence alone forces center escape.
Chen's scalar bound and the steady strong minimum principle turn the positive witness on one
collar into a positive lower bound on each compact set. -/
def toEscapingOfSmoothModel [SigmaCompactSpace M] {f : C^∞⟮I₄, M; ℝ⟯}
    (H : SmoothCylindricalModel g f) : MarkedRoundCylinderSequence g (cocompact M) := by
  refine { D with center_escapes := ?_ }
  obtain ⟨i,hi⟩ := D.eventually_positive_center_scalar.exists
  have hpos := H.scalar_positive_of_positive_at hi
  have hR := D.scalar_tendsto_zero (z := fun _ => (D.angle, 0)) (.of_forall fun _ => by simp)
  apply hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨y,hy,hm⟩ := hK.exists_isMinOn hne (metricScalar_smooth g).continuous.continuousOn
  filter_upwards [hR.eventually_lt_const (hpos y)] with n hn
  exact fun hx => hn.not_ge (hm hx)

end BryantBlueprint.MarkedRoundCylinderConvergence
