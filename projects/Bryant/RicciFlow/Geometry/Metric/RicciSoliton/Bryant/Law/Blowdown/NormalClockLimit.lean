/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.TimeLimit

/-! # Parabolic limit in the normalized potential-height coordinates

The explicit height clock differs from the canonical soliton clock by the
factor `1 − S/R`, where `S` is scalar curvature of the rescaled metric. The
derivative of this factor produces two lower-order terms, one for each
covariant slot. Their common factor is the inverse square root of the height.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
local notation "Metric" => SmoothRiemannianMetric I M
local notation "Two" => Tensor0SField (I := I) (M := M) (n := ∞) 2

/-- The precise right-hand side when the time coordinate changes the potential
height at speed `−r`. The vector `e` points in the increasing height direction. -/
def normalClockRhs (g : Metric) (A : Two) (r : ℝ) (x : M) (e u v : TangentSpace I x) : ℝ :=
  (lichnerowiczValue g A x u v - (Real.sqrt r)⁻¹ *
    (mvfderiv I (metricScalarAt g) x u * A x (vec2 (I := I) e v) +
      mvfderiv I (metricScalarAt g) x v * A x (vec2 (I := I) u e))) /
    (1 - metricScalarAt g x / r)

theorem SpatialJetConvergence.normalClockRhs {α : Type*} {L : Filter α} {g : α → Metric}
    {G : Metric} {A : α → Two} {U : Two} {x : M} (h : SpatialJetConvergence L g G A U x)
    {r : α → ℝ} (hr : Tendsto r L atTop) (e u v : TangentSpace I x)
    (hS : Tendsto (fun a => metricScalarAt (g a) x) L (𝓝 (metricScalarAt G x)))
    (hD : ∀ w : TangentSpace I x, Tendsto (fun a => mvfderiv I (metricScalarAt (g a)) x w) L
      (𝓝 (mvfderiv I (metricScalarAt G) x w))) :
    Tendsto (fun a => normalClockRhs (g a) (A a) (r a) x e u v) L
      (𝓝 (lichnerowiczValue G U x u v)) := by
  have hv := ((hD u).mul (h.tensor e v)).add ((hD v).mul (h.tensor u e))
  have hsmall := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hr)).mul hv
  have hden := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hS.mul (tendsto_inv_atTop_zero.comp hr))
  rw [zero_mul] at hsmall
  rw [mul_zero, sub_zero] at hden
  have hres := ((h.operator u v).sub hsmall).div hden one_ne_zero
  rw [sub_zero, div_one] at hres
  apply hres.congr' (Eventually.of_forall fun a => ?_)
  change (_ - _ * _) / (1 - metricScalarAt (g a) x * (r a)⁻¹) = _
  rw [BryantLaw.normalClockRhs, div_eq_mul_inv (metricScalarAt (g a) x) (r a)]
  rfl

local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ
local notation "PField" => Tensor0SField (I := P) (M := Cyl) (n := ∞)

/-- In an explicit moving height chart, the limiting tensor satisfies the exact
cylinder equation. The derivative hypotheses use the finite-scale corrected
equation, with no assumed convergence of the time derivatives. -/
theorem cylinder_lichnerowicz_limit_normalClock {α : Type*} (L : Filter α) [NeBot L]
    (O : Set ℝ) (hO : IsOpen O) {s T : ℝ} (hJ : Icc s T ⊆ O) (hT : T < 1)
    (r : α → ℝ) (hr : Tendsto r L atTop)
    (g : α → ℝ → SmoothRiemannianMetric P Cyl) (G : ℝ → SmoothRiemannianMetric P Cyl)
    (A : α → ℝ → PField 2) (U : ℝ → PField 2)
    (hg : ∀ t (ht : t ∈ Icc s T), G t = roundShrinkingMetric t (ht.2.trans_lt hT))
    (hs : ∀ x : Cyl, ∀ t ∈ O, SpatialJetConvergence (L ×ˢ 𝓝 t) (fun q => g q.1 q.2) (G t)
      (fun q => A q.1 q.2) (U t) x)
    (hS : ∀ x : Cyl, ∀ t ∈ O, Tendsto (fun q : α × ℝ => metricScalarAt (g q.1 q.2) x)
      (L ×ˢ 𝓝 t) (𝓝 (metricScalarAt (G t) x)))
    (hD : ∀ x : Cyl, ∀ t ∈ O, ∀ w : TangentSpace P x, Tendsto (fun q : α × ℝ =>
      mvfderiv P (metricScalarAt (g q.1 q.2)) x w) (L ×ˢ 𝓝 t)
      (𝓝 (mvfderiv P (metricScalarAt (G t)) x w)))
    (hp : ∀ x : Cyl, ∀ t ∈ O, ∀ u v : TangentSpace P x, ∀ᶠ q : α × ℝ in L ×ˢ 𝓝 t,
      HasDerivAt (fun l => A q.1 l x (vec2 (I := P) u v))
        (normalClockRhs (g q.1 q.2) (A q.1 q.2) (r q.1) x (cylinderAxis x) u v) q.2)
    (hsym : ∀ t ∈ Icc s T, ∀ x u v, ∀ᶠ i in L,
      A i t x (vec2 (I := P) u v) = A i t x (vec2 (I := P) v u)) :
    SolvesShrinkingCylinderLichnerowicz U s T := by
  have hv (x : Cyl) (t : ℝ) (ht : t ∈ O) (u v : TangentSpace P x) :=
    ((hs x t ht).tensor u v).comp (tendsto_id.prodMk (tendsto_const_nhds (x := t)))
  constructor
  · intro t ht x u v
    exact tendsto_nhds_unique_of_eventuallyEq (hv x t (hJ ht) u v) (hv x t (hJ ht) v u)
      (hsym t ht x u v)
  · intro t ht ht' g' x ι _ _ b hb i j
    have htJ : t ∈ Icc s T := ⟨ht.1.le, ht.2⟩
    have htime := hJ htJ
    have hd := time_derivative_limit L (fun a l => A a l x (vec2 (I := P) (b i) (b j)))
      (fun a l => normalClockRhs (g a l) (A a l) (r a) x (cylinderAxis x) (b i) (b j))
      (fun l => U l x (vec2 (I := P) (b i) (b j)))
      ((hs x t htime).normalClockRhs (hr.comp tendsto_fst) _ _ _ (hS x t htime) (hD x t htime))
      (hp x t htime (b i) (b j)) (by
        filter_upwards [hO.mem_nhds htime] with l hl
        exact hv x l hl (b i) (b j))
    rw [hg t htJ, lichnerowiczValue_eq_indexed (roundShrinkingMetric t ht') (U t) x b hb i j] at hd
    exact hd.hasDerivWithinAt

end BryantLaw
