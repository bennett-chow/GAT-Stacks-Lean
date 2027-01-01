/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldHeatContact
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeightHeatEvolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.SteadyOneEnd

/-! # Global bounded parabolic comparison on a steady orbifold -/
noncomputable section
open Set Filter Manifold Metric Topology Bundle
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)
variable [ProperSpace X] [SecondCountableTopology X]

/-- A bounded-above subsolution of the positive-drift heat equation on a
complete steady orbifold obeys comparison up to both ends of a closed slab.
The exhaustion is flattened near the pole and only tested with smooth upper
supports at regular spatial contacts outside its flat part. -/
theorem parabolic_nonpos_of_positive_steady_subsolution
    (hd : ∀ x y, edist x y = g.lengthEDist x y) (hseg : HasArclengthSegments X)
    (f : SmoothFunction A) (hsol : gradientRicciSoliton g.regularMetric (-f.regularPotential) 0)
    {B : ℝ} (hB : 0 ≤ B) (hgrad : ∀ y, normGradSqFun g.regularMetric f.regularPotential y ≤ B ^ 2)
    {a b : ℝ} (w dw : ℝ → X → ℝ)
    (hw : ContinuousOn (fun z : ℝ × X => w z.1 z.2) (Icc a b ×ˢ univ))
    (hbd : ∃ k : ℝ, ∀ t ∈ Icc a b, ∀ x, w t x ≤ k)
    (hsm : ∀ t ∈ Ioc a b, SmoothOnLifts A (w t))
    (hder : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => w s x) (dw t x) (Icc a b) t)
    (hPDE : ∀ t ∈ Ioc a b, ∀ x, 0 < w t x → dw t x ≤ driftedHeatOperator g f (w t) x)
    (hinit : ∀ x, w a x ≤ 0) : ∀ t ∈ Icc a b, ∀ x, w t x ≤ 0 := by
  cases isEmpty_or_nonempty X with
  | inl h => exact fun _ _ x => isEmptyElim x
  | inr h =>
    obtain ⟨o,ho⟩ := A.dense_regularOpen.nonempty
    let O : A.regularOpen := ⟨o,ho⟩
    obtain ⟨R,hR,hsphere⟩ := exists_regular_distance_sphere (A := A) o
    let χ y := 1 + (max (dist o y-R) 0)^2
    have hχ (x : X) : 1 ≤ χ x := le_add_of_nonneg_right (sq_nonneg _)
    apply parabolic_nonpos_of_positive_proper_contact χ (by dsimp only [χ]; fun_prop) hχ
      (isCompact_flat_distance_sublevel o R) (8+B) (by linarith) w dw hw hbd hder hinit
    intro t ht x hpos c hc hm
    let W : SmoothFunction A := ⟨w t,hsm t ht⟩
    apply (hPDE t ht x hpos).trans
    apply (steadyHeatOperator_eq_weighted (g.lift x) (f.lift x) (W.lift x)
      (A.chart x).origin).le.trans
    by_cases hreg : A.Regular x
    · let v : A.regularOpen := ⟨x,hreg⟩
      apply (g.weighted_regularParam f v W.regularPotential).le.trans
      let d (y : A.regularOpen) := dist o y.val
      obtain ⟨β,he,hup,hL⟩ := exists_flat_distance_support g.regularMetric f.regularPotential
        (d := d) (continuous_const.dist continuous_subtype_val) hR.1.le hB v (by
          intro hdv
          have hov : O ≠ v := fun h => by
            have hval : o = x := congrArg Subtype.val h
            change R ≤ dist o x at hdv
            rw [hval,dist_self] at hdv
            linarith [hR.1]
          obtain ⟨ρ,he,hup,hgr,_,hL⟩ := g.exists_weighted_distance_upper_support hd hseg
            f.regularPotential hsol hB hgrad O v hov
          exact ⟨ρ,he,hup,hgr,(steadyHeatOperator_eq_weighted _ _ ρ v) ▸ hL⟩)
      let Z : C^∞⟮model, A.regularOpen; ℝ⟯ := ContMDiffMap.const 0
      have hm' : IsLocalMax
          (fun y : A.regularOpen => W.regularPotential y - Z y - c*χ y.val) v := by
        have hlim : Tendsto Subtype.val (𝓝 v) (𝓝 x) := continuous_subtype_val.continuousAt
        filter_upwards [hlim.eventually hm] with y hy
        change w t y.val - 0 - c*χ y.val ≤ w t x - 0 - c*χ x
        simpa only [sub_zero] using hy
      have htest := weighted_contact_sub g.regularMetric f.regularPotential hc.le he hup hm'
      rw [show weightedLaplacian g.regularMetric (-f.regularPotential) Z v = 0 from
        weightedLaplacian_const _ _ 0 v,sub_zero] at htest
      exact htest.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hL hc.le)
    · have hlt : dist o x < R := by
        rcases lt_trichotomy (dist o x) R with h | h | h
        · exact h
        · exact (hreg (hsphere x h)).elim
        · exact (g.not_localMax_flat_distance_at_singular hd hseg W hreg (by linarith [hR.1])
            h hc hm).elim
      have heq {y : X} (hy : dist o y < R) : χ y = 1 := by
        simp [χ,max_eq_right (sub_nonpos.mpr hy.le)]
      have hmx : IsLocalMax (w t) x := by
        filter_upwards [hm,(continuous_const.dist continuous_id).continuousAt.eventually_lt_const
          hlt] with y hy hdy
        change w t y - c*χ y ≤ w t x - c*χ x at hy
        change dist o y < R at hdy
        rwa [heq hdy,heq hlt,sub_le_sub_iff_right] at hy
      have hlift : IsLocalMax (W.lift x : (A.chart x).Domain → ℝ) (A.chart x).origin := by
        change ∀ᶠ y in 𝓝 x, w t y ≤ w t x at hmx
        change ∀ᶠ z in 𝓝 (A.chart x).origin, W.lift x z ≤ W.lift x (A.chart x).origin
        have h' := ((A.chart x).eventually_project_iff (A.chart x).origin
          (fun y => w t y ≤ w t x)).mp (by simpa only [A.center] using hmx)
        simpa only [SmoothFunction.lift_apply,A.center,W] using h'
      exact (weightedLaplacian_nonpos_of_localMax _ _ _ hlift).trans
        (mul_nonneg (mul_nonneg hc.le (by linarith)) ((hχ x).trans' zero_le_one))

/-- A bounded-above subsolution of the positive-drift heat equation on a
complete steady orbifold obeys comparison up to both ends of a closed slab.
The exhaustion is flattened near the pole and only tested with smooth upper
supports at regular spatial contacts outside its flat part. -/
theorem parabolic_nonpos_of_steady_subsolution
    (hd : ∀ x y, edist x y = g.lengthEDist x y) (hseg : HasArclengthSegments X)
    (f : SmoothFunction A) (hsol : gradientRicciSoliton g.regularMetric (-f.regularPotential) 0)
    {B : ℝ} (hB : 0 ≤ B) (hgrad : ∀ y, normGradSqFun g.regularMetric f.regularPotential y ≤ B ^ 2)
    {a b : ℝ} (w dw : ℝ → X → ℝ)
    (hw : ContinuousOn (fun z : ℝ × X => w z.1 z.2) (Icc a b ×ˢ univ))
    (hbd : ∃ k : ℝ, ∀ t ∈ Icc a b, ∀ x, w t x ≤ k)
    (hsm : ∀ t ∈ Ioc a b, SmoothOnLifts A (w t))
    (hder : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt (fun s => w s x) (dw t x) (Icc a b) t)
    (hPDE : ∀ t ∈ Ioc a b, ∀ x, dw t x ≤ driftedHeatOperator g f (w t) x)
    (hinit : ∀ x, w a x ≤ 0) : ∀ t ∈ Icc a b, ∀ x, w t x ≤ 0 :=
  g.parabolic_nonpos_of_positive_steady_subsolution hd hseg f hsol hB hgrad w dw hw hbd hsm
    hder (fun t ht x _ => hPDE t ht x) hinit

end BryantOrbifold.RiemannianMetric
