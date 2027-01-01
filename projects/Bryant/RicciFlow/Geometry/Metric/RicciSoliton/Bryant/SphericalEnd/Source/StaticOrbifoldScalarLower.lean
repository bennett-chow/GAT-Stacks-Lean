/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldShiftedContact
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.ScalarLower

/-! # Unconditional scalar lower bound on the original complete steady orbifold

Apply the weighted distance cutoff argument with S=R+a. A regular anchor with
S positive gives S nonnegative everywhere. Sending the shift down to the
negative part of the anchor scalar gives a global comparison with that anchor.
A negative scalar minimum would force the scalar to be identically zero.
-/
noncomputable section
open Set Filter Metric Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection BryantBlueprint.SphericalEnd
open DifferentialGeometry.Tensor0SBundle
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The shifted scalar is globally nonnegative if it is positive at one regular anchor. -/
theorem CylindricalModel.scalar_add_nonneg_of_regular_anchor (H : CylindricalModel g f)
    (a : ℝ) (ha : 0 ≤ a) (o : A.regularOpen) (ho : 0 < g.scalar o.val + a) (p : X) :
    0 ≤ g.scalar p + a := by
  let : ConnectedSpace X := H.connected
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  obtain ⟨E,hE⟩ := constant_hamilton_energy H.steady
  have he (y : A.regularOpen) : g.scalar y.val + normGradSqFun g.regularMetric
      f.regularPotential y = E := by rw [← RiemannianMetric.regularEnergy,hE]
  have hEp : 0 ≤ E + a := by
    have hg := metric_inner_self_nonneg g.regularMetric o
      (gradFun g.regularMetric f.regularPotential o)
    change 0 ≤ normGradSqFun g.regularMetric f.regularPotential o at hg
    linarith [he o]
  have hs := RiemannianMetric.steady_regular_of_lifts H.steady
  let S := fun x => g.scalar x + a
  apply scalar_nonneg_of_negative_cutoff_contacts S (g.continuous_scalar.add continuous_const)
    o.val ho hEp _ p
  intro T x hT hx hmin
  change g.scalar x + a < 0 at hx
  let v : A.regularOpen := ⟨x,g.regular_of_energy_pos f (by linarith [hE x])⟩
  have hox : o ≠ v := fun h => by
    have hh : o.val = x := congrArg Subtype.val h
    rw [hh] at ho
    linarith
  let B := Real.sqrt (E - g.scalar x)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = E - g.scalar x := Real.sq_sqrt (by linarith)
  obtain ⟨ρ,hr,hupper,hunit,_,hL⟩ := g.exists_weighted_distance_upper_support_on_ball
    H.length H.exists_arclength_segment f.regularPotential hs hB o v hox (by
      intro y hy
      have hl := scalar_le_on_contact_ball (S := S) hT hx hmin y.val hy
      dsimp only [S] at hl
      rw [hBsq]
      linarith [he y])
  have hm : IsLocalMin (fun y : A.regularOpen =>
      (T - ρ y)^2 * (metricScalarAt g.regularMetric y + a)) v := by
    have hct : ContinuousAt (fun y : A.regularOpen => S y.val) v :=
      ((g.continuous_scalar.add continuous_const).comp continuous_subtype_val).continuousAt
    have hnear : ∀ᶠ y : A.regularOpen in 𝓝 v, S y.val < 0 := hct.eventually_lt_const hx
    have hnear' : ∀ᶠ y in 𝓝 v, ρ y < T :=
      ρ.contMDiff.continuous.continuousAt.eventually_lt_const (hr ▸ hT)
    filter_upwards [hupper,hnear,hnear'] with y hd hn ht
    rw [g.regularScalar,g.regularScalar,hr]
    have hys : y.val ∈ closedBall o.val T := by
      rw [mem_closedBall,dist_comm]
      exact (hd.trans_lt ht).le
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ht.le) (sub_le_sub_left hd T) 2
    exact (hmin hys).trans (mul_le_mul_of_nonpos_right hpow hn.le)
  have hD := (steadyHeatOperator_eq_weighted g.regularMetric f.regularPotential ρ v).symm.le.trans
    hL
  have hh := shifted_steady_scalar_cutoff_contact g.regularMetric f.regularPotential hs a ha ρ v
    (hr ▸ hT) hunit hD ((g.regularScalar v) ▸ hx) hm
  rw [hr,g.regularScalar] at hh
  simpa only [S, add_sub_add_right_eq_sub] using hh

/-- Taking the smallest permissible constant shift compares every scalar to a regular anchor. -/
theorem CylindricalModel.min_scalar_anchor_le (H : CylindricalModel g f)
    (o : A.regularOpen) (p : X) : min 0 (g.scalar o.val) ≤ g.scalar p := by
  by_contra! hp
  let a := -(g.scalar p + min 0 (g.scalar o.val)) / 2
  have ha : 0 ≤ a := by dsimp [a]; linarith [min_le_left 0 (g.scalar o.val)]
  have ho : 0 < g.scalar o.val + a := by dsimp [a]; linarith [min_le_right 0 (g.scalar o.val)]
  have hh := H.scalar_add_nonneg_of_regular_anchor a ha o ho p
  dsimp [a] at hh
  linarith

/-- A constant scalar on the original orbifold forces every lifted Ricci tensor to vanish. -/
theorem CylindricalModel.ricciFlat_of_constant_scalar (H : CylindricalModel g f)
    {c : ℝ} (hc : ∀ y, g.scalar y = c) (p : X) (z : (A.chart p).Domain) :
    metricRicciAt (g.lift p) z = 0 := by
  let q := g.lift p
  let R : C^∞⟮model, (A.chart p).Domain; ℝ⟯ := ⟨metricScalarAt q, metricScalar_smooth q⟩
  have hz : R = ContMDiffMap.const c :=
    ContMDiffMap.ext (fun y => (g.scalar_project p y).symm.trans (hc _))
  have hL := gradientRicciSoliton_weightedLaplacian_scalar (H.steady p) z
  change weightedLaplacian q (-(f.lift p)) R z = _ at hL
  rw [hz, weightedLaplacian_const] at hL
  apply (normSq0S_eq_zero_iff q z 2 _).mp
  linarith

/-- The raw complete orbifold has nonnegative scalar before choosing an end or a scale. -/
theorem CylindricalModel.scalar_nonneg (H : CylindricalModel g f) (p : X) : 0 ≤ g.scalar p := by
  by_contra! hp
  let _ := H.connected
  obtain ⟨y,hy⟩ := A.dense_regularOpen.nonempty
  let o : A.regularOpen := ⟨y,hy⟩
  have hle := H.min_scalar_anchor_le o p
  have ho : g.scalar o.val < 0 := by
    by_contra! hn
    rw [min_eq_left hn] at hle
    linarith
  have hm (q : X) : g.scalar o.val ≤ g.scalar q := by
    simpa only [min_eq_right ho.le] using H.min_scalar_anchor_le o q
  have hconstant (q : X) : g.scalar q = g.scalar o.val :=
    scalar_eq_of_global_minimum H.steady o.val hm q
  have hR := H.ricciFlat_of_constant_scalar hconstant p (A.chart p).origin
  have hz : metricScalarAt (g.lift p) (A.chart p).origin = 0 := by
    apply metricScalarAt_eq_zero_of_ricciTensor_eq_zero
    intro v w
    rw [← metricRicciAt_apply_eq_ricciTensor, hR]
    rfl
  exact hp.ne hz

/-- One positive scalar and the strong minimum principle suffice on the entire orbifold.
In the remaining branch every Ricci tensor vanishes on every full uniformizer. -/
theorem CylindricalModel.positive_scalar_or_ricciFlat (H : CylindricalModel g f) :
    (∀ p, 0 < g.scalar p) ∨ (∀ p (z : (A.chart p).Domain), metricRicciAt (g.lift p) z = 0) := by
  let _ := H.connected
  by_cases h : ∀ p, 0 < g.scalar p
  · exact Or.inl h
  push Not at h
  obtain ⟨o,ho⟩ := h
  have hz : g.scalar o = 0 := le_antisymm ho (H.scalar_nonneg o)
  have hm (q : X) := hz.trans_le (H.scalar_nonneg q)
  exact Or.inr (H.ricciFlat_of_constant_scalar (scalar_eq_of_global_minimum H.steady o hm))

end BryantOrbifold
