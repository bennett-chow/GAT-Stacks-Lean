/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatCenterHeights

/-! # Escape of all parabolic-scale heat-center balls for the steady singularity model -/
noncomputable section
open Set Filter MeasureTheory Function Metric Manifold Bamler Topology TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.SphericalEnd

local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates M G}

omit [T3Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Hamilton's energy bound for the unnormalized metric controls potential
differences in each of the genuine metric-flow slices. -/
theorem steady_potential_dist_le_in_coordinates [ConnectedSpace M] {B : ℝ} (hB : 0 < B)
    (hgrad : ∀ x, normGradSqFun g f x ≤ B ^ 2)
    (hd : ∀ t x y, edist (e t x) (e t y) = riemannianEDistOf g x y)
    (t : Iio (0 : ℝ)) (x y : M) :
    |f x - f y| ≤ B * dist (e t x) (e t y) := by
  let L : ℝ≥0 := ⟨B,hB.le⟩
  have h := edist_map_le_of_metric_mfderiv_bound g (C := L) hB
    (f.contMDiff.of_le (by simp)) (fun p v => ?_) x y
  · rw [← hd t] at h
    have hn : (L : ℝ≥0∞) * edist (e t x) (e t y) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top (e t x) (e t y))
    have hi := ENNReal.toReal_mono hn h
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal,← dist_edist,← dist_edist,Real.dist_eq] at hi
    exact hi
  · change |mvfderiv I₄ f p v| ≤ B * Real.sqrt (g.inner p v v)
    have hv : mvfderiv I₄ f p v = g.inner p (gradFun g f p) v := (inner_gradFun g f p v).symm
    rw [hv]
    apply (g.abs_metric_inner_le_sqrt_metric_quadratic p _ _).trans
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hB.le,hgrad p⟩) (Real.sqrt_nonneg _)

/-- Every smooth non-Ricci-flat original model has a positive Hamilton speed
and a uniform-in-all-poles-and-times lower height bound for every parabolic
ball around every choice of H-center. The profile uses no additive normalization. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.exists_heat_center_height_bound
    (S : SmoothCylindricalModel g f) (hnf : ¬ ∀ x, metricRicciAt g x = 0)
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x))) :
    ∃ B > (0 : ℝ), (∀ x, hamiltonEnergy g f x = B ^ 2) ∧
      ∀ (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (p : M) (H : ℝ≥0), 0 < H →
      ∀ z : G.Slice (pastSliceTime t s), G.IsHCenter H (pastSliceTime t s) t s.property.le
        (e t p) z → ∀ D : ℝ, ∀ y : M,
        dist (e (pastSliceTime t s) y) z ≤ D * Real.sqrt ((t : ℝ) - s) →
        f p + (B ^ 2 / 2) * ((t : ℝ) - s) - B * (8 * Real.sqrt H + D) * Real.sqrt ((t : ℝ) - s) -
          2 * Real.log 2 < f y := by
  let : ConnectedSpace M := S.connected
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  obtain ⟨E,hE0,hE,hgrad⟩ := S.exists_energy_and_gradient_bound
  let B := Real.sqrt E
  have hsq : B ^ 2 = E := Real.sq_sqrt hE0
  obtain ⟨o⟩ := (inferInstance : Nonempty M)
  have hB : 0 < B := Real.sqrt_pos.mpr (by
    rw [← hE o]
    exact add_pos_of_pos_of_nonneg ((S.positive_scalar_or_ricci_flat.resolve_right hnf) o)
      (metric_inner_self_nonneg g o _))
  refine ⟨B,hB,fun y => (hE y).trans hsq.symm,?_⟩
  intro t s p H hH z hz D y hy
  let : MetrizableSpace M := (e t).isEmbedding.metrizableSpace
  apply lower_height_at_heat_center_ball e f t s p hH hB
    (steady_potential_dist_le_in_coordinates hB (fun x => (hgrad x).trans_eq hsq.symm)
      he.distance _) _ z hz y hy
  intro b
  apply measure_potential_sublevel_le (backwardProbabilityIn e t p s) f f.contMDiff.continuous
    (sm := ContMDiff I₄ 𝓘(ℝ) ∞) _ (fun _ _ h => contMDiff_const.mul h) _ _ b
  · intro K U hK hU hKU
    obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU hKU
    obtain ⟨φ,hzero,hone,hφ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) I₄
      isOpen_interior.isClosed_compl hK.isClosed
      (disjoint_left.mpr fun x hx hxK => hx (hKL hxK))
    have hs : HasCompactSupport (φ : M → ℝ) := HasCompactSupport.intro' hL hL.isClosed
      fun x hx => hzero (fun hi => hx (interior_subset hi))
    exact ⟨φ,φ.contMDiff,φ.contMDiff.continuous,hs,hone,
      fun x hx => hLU (interior_subset (not_not.mp (fun h => hx (hzero h)))),hφ⟩
  · intro φ hφ hc hs hn hbound
    rw [integral_backwardProbabilityIn e t p s hc]
    exact steady_kernelEvolution_le_exp_neg_half g f S.complete S.steady hB.le
      (fun x => (hE x).trans hsq.symm) S.scalar_nonneg he (pastSliceTime t s) t s.property
      (fun _ h => h.2.trans_lt t.property) hφ hs hn hbound t ⟨s.property.le,le_rfl⟩ p

/-- The lower height estimate forces escape along any family of growing
backward times. Poles can move and only need an eventual lower height bound.
The points to which the conclusion applies can move arbitrarily inside
any fixed parabolic multiple of the H-center radius. -/
theorem tendsto_cocompact_of_parabolic_height_bound {X ι : Type*} [TopologicalSpace X]
    {l : Filter ι} {f : X → ℝ} (hf : Continuous f) {p y : ι → X} {τ : ι → ℝ}
    {B V : ℝ} (hB : 0 < B) (ht : Tendsto τ l atTop) (hp : ∃ m : ℝ, ∀ᶠ i in l, m ≤ f (p i))
    (hh : ∀ᶠ i in l, f (p i) + (B ^ 2 / 2) * τ i - B * V * Real.sqrt (τ i) -
      2 * Real.log 2 < f (y i)) : Tendsto y l (cocompact X) := by
  obtain ⟨m,hm⟩ := hp
  apply hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  obtain ⟨k,hk⟩ := (hK.image hf).bddAbove
  have hpos : 0 < B ^ 2 / 4 := by positivity
  filter_upwards [hm,hh,ht.eventually_ge_atTop 0,
    ht.eventually_ge_atTop ((k + 2 * Real.log 2 + V^2 - m)/(B ^ 2 / 4))] with i hi hh ht0 ht'
  have he := (div_le_iff₀ hpos).mp ht'
  have hb := sq_nonneg (B/2 * Real.sqrt (τ i) - V)
  have hs := Real.sq_sqrt ht0
  have hb' : B * V * Real.sqrt (τ i) ≤ (B ^ 2 / 4) * τ i + V^2 := by
    nlinarith only [hb,congrArg (fun r : ℝ => (B ^ 2 / 4)*r) hs]
  exact fun hy => (hk ⟨_,hy,rfl⟩).not_gt (by linarith only [he,hi,hh,hb'])

/-- The displayed original-data presentation yields compact escape for any
moving sequence of points in uniformly scaled center balls. The initial
physical times are free to tend to minus infinity along any filter. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.tendsto_cocompact_of_heat_center_balls
    (S : SmoothCylindricalModel g f) (hnf : ¬ ∀ x, metricRicciAt g x = 0)
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {ι : Type*} {l : Filter ι} (t : ι → Iio (0 : ℝ)) (s : ∀ i, Iio (t i : ℝ))
    (p y : ι → M) (hp : ∃ m : ℝ, ∀ᶠ i in l, m ≤ f (p i))
    (ht : Tendsto (fun i => (t i : ℝ) - s i) l atTop)
    {H : ℝ≥0} (hH : 0 < H) (z : ∀ i, G.Slice (pastSliceTime (t i) (s i)))
    (hz : ∀ᶠ i in l, G.IsHCenter H (pastSliceTime (t i) (s i)) (t i) (s i).property.le
      (e (t i) (p i)) (z i)) {D : ℝ}
    (hy : ∀ᶠ i in l, dist (e (pastSliceTime (t i) (s i)) (y i)) (z i) ≤
      D * Real.sqrt ((t i : ℝ) - s i)) : Tendsto y l (cocompact M) := by
  obtain ⟨B,hB,_,hh⟩ := S.exists_heat_center_height_bound hnf he
  apply tendsto_cocompact_of_parabolic_height_bound f.contMDiff.continuous hB ht hp
    (V := 8 * Real.sqrt H + D)
  filter_upwards [hz,hy] with i hzi hyi
  exact hh (t i) (s i) (p i) H hH (z i) hzi D (y i) hyi

end BryantBlueprint.SphericalEnd
