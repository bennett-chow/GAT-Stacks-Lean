/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterVolume
import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromov
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Curvature.Bounds.SectionalNorm
import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtypeBall

/-!
# Local Bishop–Gromov on relatively compact balls of incomplete manifolds

DifferentialGeometry proves the relative volume comparison (Bishop–Gromov) for complete connected
Riemannian manifolds with a Ricci lower bound on a ball
(`DifferentialGeometry.Geometry.Riemannian.VolumeComparison.localBishopGromov_cross`). Bamler's
regular charts are neither complete nor connected. This file proves the comparison on a
relatively compact ball of an arbitrary Hausdorff, σ-compact manifold, under `|Rm| ≤ C`
(DifferentialGeometry's `curvDerivNorm 0`), the form in which Definition 9.20 bounds curvature.

## Main results

- `sectionalBoundedBelowAt_of_curvDerivNorm_le`, `ricciBoundedBelowOn_of_curvDerivNorm_le`:
  `|Rm| ≤ C` gives sectional curvature `≥ -C` and Ricci curvature `≥ -(n - 1) C`.
- `ballVolume_cross_of_complete`: Bishop–Gromov for a complete connected metric with `|Rm| ≤ C`
  on the larger ball (the induced metric-space structure is installed from the metric).
- `ballVolume_cross_of_isCompact_closure`: **local Bishop–Gromov on a relatively compact ball.**
  If `B_g(p, ρ)` is relatively compact and `|Rm_g| ≤ C` on it, then for `0 < s ≤ R < ρ`
  `|B(p, R)| · V_{-C}(s) ≤ V_{-C}(R) · |B(p, s)|`, with `V_{-C}` the volume of balls in the
  `n`-dimensional model space of curvature `-C` (`modelVolume`). The metric is modified outside a
  compact set to a complete one (`exists_riemannianMetricComplete_eqOn_of_isCompact`), which has
  the same balls and ball volumes up to radius `R`, and the comparison is run on the connected
  component of `p`.
-/

open Set Filter TopologicalSpace Bundle
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- `|Rm| = |Rm_{0,4}|`: `curvDerivNorm 0` is the norm of the `(0, 4)` curvature tensor. -/
theorem curvDerivNorm_zero_eq_sqrt (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) :
    curvDerivNorm 0 g x = Real.sqrt (Tensor0SBundle.normSq0S g x 4 (metricRm04At g x)) := by
  change Real.sqrt (Tensor0SBundle.normSq0S g x 4 (metricRm04 g x)) = _
  rw [metricRm04_apply]

/-- `|Rm| ≤ C` gives sectional curvature `≥ -C`. -/
theorem sectionalBoundedBelowAt_of_curvDerivNorm_le
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) N} {x : N} {C : ℝ} (h : curvDerivNorm 0 g x ≤ C) :
    SectionalBoundedBelowAt g x (-C) :=
  sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le g x ((curvDerivNorm_zero_eq_sqrt g x) ▸ h)

/-- `|Rm| ≤ C` on a set gives Ricci curvature `≥ -(n - 1) C` there. -/
theorem ricciBoundedBelowOn_of_curvDerivNorm_le
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) N} {S : Set N} {C : ℝ}
    (h : ∀ x ∈ S, curvDerivNorm 0 g x ≤ C) :
    ricciBoundedBelowOn g S (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-C)) := by
  intro x hx v
  exact ricci_lower_of_sectionalBoundedBelowAt g x
    (sectionalBoundedBelowAt_of_curvDerivNorm_le (h x hx)) v

section Complete

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace N]

/-- **Bishop–Gromov for a complete connected metric with `|Rm| ≤ C` on the larger ball**: for
`0 < s ≤ R`, `|B(p, R)| · V_{-C}(s) ≤ V_{-C}(R) · |B(p, s)|`. The metric-space structure, the
Riemannian bundle and completeness are installed from `g`. -/
theorem ballVolume_cross_of_complete [ConnectedSpace N] (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : RiemannianMetricComplete g) (p : N) {C s R : ℝ} (hC : 0 ≤ C) (hs : 0 < s)
    (hsR : s ≤ R) (hRm : ∀ x ∈ riemannianBallOf g p R, curvDerivNorm 0 g x ≤ C) :
    riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g p R) *
        ENNReal.ofReal (modelVolume (-C) (Module.finrank ℝ E) s) ≤
      ENNReal.ofReal (modelVolume (-C) (Module.finrank ℝ E) R) *
        riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g p s) := by
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace 𝓘(ℝ, E) N
  let : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : N => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) N
  have : CompleteSpace N := hg.complete
  have : IsRiemannianManifold 𝓘(ℝ, E) N := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) g := isMetricNorm_of_riemannianBundle (I := 𝓘(ℝ, E)) g
  have hdist (y : N) : riemannianEDistOf g p y = Manifold.riemannianEDist 𝓘(ℝ, E) p y :=
    riemannianEDistOf_eq_riemannianEDist g hEnorm p y
  have hR : 0 < R := hs.trans_le hsR
  let R₀ : Set.Ioi (0 : ℝ≥0∞) := ⟨ENNReal.ofReal R, ENNReal.ofReal_pos.2 hR⟩
  have hRic : ricciBoundedBelowOn g {y | Manifold.riemannianEDist 𝓘(ℝ, E) p y < R₀.1}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-C)) :=
    ricciBoundedBelowOn_of_curvDerivNorm_le fun x hx => hRm x (by
      change riemannianEDistOf g p x < _
      rw [hdist]
      exact hx)
  have hcross := localBishopGromov_cross g hEnorm p (-C) R₀ hRic hs hsR
    (by rw [bishopGromovRadius_of_nonpos (by linarith)])
  have hball (r : ℝ) : riemannianBallOf g p r =
      {y | Manifold.riemannianEDist 𝓘(ℝ, E) p y < ENNReal.ofReal r} := by
    ext y
    change riemannianEDistOf g p y < _ ↔ _
    rw [hdist]
    rfl
  rw [hball, hball]
  exact hcross

end Complete

/-- **Locality of the curvature norm**: two metrics that agree on an open set have the same
`|∇^k Rm|` there. -/
theorem curvDerivNorm_eq_of_inner_eqOn {g g' : SmoothRiemannianMetric 𝓘(ℝ, E) N} {W : Set N}
    (hW : IsOpen W) (heq : ∀ z ∈ W, g'.inner z = g.inner z) {x : N} (hx : x ∈ W) (k : ℕ) :
    curvDerivNorm k g' x = curvDerivNorm k g x := by
  let U : Opens N := ⟨W, hW⟩
  have hext : g'.restrictOpen U = g.restrictOpen U :=
    SmoothRiemannianMetric.ext_inner fun z v w => by
      change g'.inner (z : N) v w = g.inner (z : N) v w
      rw [heq z z.2]
  rw [← curvDerivNorm_restrictOpen g' U k ⟨x, hx⟩, ← curvDerivNorm_restrictOpen g U k ⟨x, hx⟩,
    hext]

variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace N]

/-- **Local Bishop–Gromov on a relatively compact ball of an incomplete manifold.** If
`B_g(p, ρ)` is relatively compact and `|Rm_g| ≤ C` on it, then for `0 < s ≤ R < ρ`
`|B(p, R)| · V_{-C}(s) ≤ V_{-C}(R) · |B(p, s)|`. -/
theorem ballVolume_cross_of_isCompact_closure (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (p : N)
    {C ρ s R : ℝ} (hC : 0 ≤ C) (hs : 0 < s) (hsR : s ≤ R) (hRρ : R < ρ)
    (hcpt : IsCompact (closure (riemannianBallOf g p ρ)))
    (hRm : ∀ x ∈ riemannianBallOf g p ρ, curvDerivNorm 0 g x ≤ C) :
    riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g p R) *
        ENNReal.ofReal (modelVolume (-C) (Module.finrank ℝ E) s) ≤
      ENNReal.ofReal (modelVolume (-C) (Module.finrank ℝ E) R) *
        riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g p s) := by
  obtain ⟨g', W, hg', hW, hKW, heqW, hle⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact g hcpt
  set R' := (R + ρ) / 2 with hR'
  have hR : 0 < R := hs.trans_le hsR
  have hRR' : R < R' := by linarith
  have hR'ρ : R' < ρ := by linarith
  have hsub : riemannianClosedBallOf g p R' ⊆ W := fun z hz =>
    hKW (subset_closure (lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hR'ρ)))
  have heq : ∀ z ∈ riemannianClosedBallOf g p R', g'.inner z = g.inner z :=
    fun z hz => heqW z (hsub hz)
  have hp0 : p ∈ riemannianClosedBallOf g p 0 := by
    change riemannianEDistOf g p p ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le
  have hball (t : ℝ) (ht : 0 ≤ t) (htR : t ≤ R') :
      riemannianBallOf g' p t = riemannianBallOf g p t :=
    riemannianBallOf_eq_of_eqOn_outer_closedBall g g' le_rfl ht (by linarith) hp0 heq hle
  have hvol (t : ℝ) (ht : 0 ≤ t) (htR : t ≤ R') :
      riemannianVolumeMeasure 𝓘(ℝ, E) N g' (riemannianBallOf g' p t) =
        riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g p t) :=
    Measure.riemannianVolumeMeasure_ball_eq_of_eqOn_outer_closedBall g g' le_rfl ht (by linarith)
      hp0 heq hle
  let U := connectedComponentOpen (I := 𝓘(ℝ, E)) p
  have hUc : IsClosed (U : Set N) := isClosed_connectedComponent
  have : SigmaCompactSpace U := hUc.sigmaCompactSpace
  have : ConnectedSpace U := connectedComponentOpen_connectedSpace p
  let p' : U := ⟨p, mem_connectedComponent⟩
  have hcomplete := Metric.riemannianMetricComplete_restrictOpen_connCompOpen g' p hg'
  have hRmU : ∀ x ∈ riemannianBallOf (g'.restrictOpen U) p' R,
      curvDerivNorm 0 (g'.restrictOpen U) x ≤ C := by
    intro x hx
    have hx' : (x : N) ∈ riemannianBallOf g p R := by
      rw [← hball R hR.le hRR'.le]
      change riemannianEDistOf g' p x < _
      rw [← riemannianEDistOf_restrictOpen_of_isClosed g' U hUc p' x]
      exact hx
    have hxW : (x : N) ∈ W := hsub (le_of_lt (lt_of_lt_of_le hx'
      (ENNReal.ofReal_le_ofReal hRR'.le)))
    rw [curvDerivNorm_restrictOpen, curvDerivNorm_eq_of_inner_eqOn hW heqW hxW]
    exact hRm x (lt_of_lt_of_le hx' (ENNReal.ofReal_le_ofReal (by linarith)))
  have hcross := ballVolume_cross_of_complete (g'.restrictOpen U) hcomplete p' hC hs hsR hRmU
  rw [riemannianVolumeMeasure_ball_restrictOpen_of_isClosed g' U hUc p' R,
    riemannianVolumeMeasure_ball_restrictOpen_of_isClosed g' U hUc p' s, hvol R hR.le hRR'.le,
    hvol s hs.le (by linarith)] at hcross
  exact hcross

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace N] in
/-- A ball about a point at distance `≤ r₁` from `y`, of radius `r₂`, lies in the ball about `y`
of radius `r₃ ≥ r₁ + r₂`. -/
theorem riemannianBallOf_subset_of_edist_le [IsManifold 𝓘(ℝ, E) ∞ N]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) {x y : N} {r₁ r₂ r₃ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂)
    (hr : r₁ + r₂ ≤ r₃) (hx : riemannianEDistOf g y x ≤ ENNReal.ofReal r₁) :
    riemannianBallOf g x r₂ ⊆ riemannianBallOf g y r₃ := by
  intro z hz
  change riemannianEDistOf g y z < ENNReal.ofReal r₃
  calc riemannianEDistOf g y z ≤ riemannianEDistOf g y x + riemannianEDistOf g x z :=
        riemannianEDistOf_triangle g y x z
    _ < ENNReal.ofReal r₁ + ENNReal.ofReal r₂ :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx) hx hz
    _ = ENNReal.ofReal (r₁ + r₂) := (ENNReal.ofReal_add h₁ h₂).symm
    _ ≤ ENNReal.ofReal r₃ := ENNReal.ofReal_le_ofReal hr

omit [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace N] in
/-- From the cross form `A · u ≤ v · B` of Bishop–Gromov to `A · (u/v) ≤ B`. -/
theorem mul_ofReal_div_le_of_cross {A B : ℝ≥0∞} {u v : ℝ} (hv : 0 < v)
    (h : A * ENNReal.ofReal u ≤ ENNReal.ofReal v * B) : A * ENNReal.ofReal (u / v) ≤ B := by
  rw [ENNReal.ofReal_div_of_pos hv, ← mul_div_assoc]
  rw [mul_comm (ENNReal.ofReal v)] at h
  exact ENNReal.div_le_of_le_mul h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The volume of balls in the `n`-dimensional model space of curvature `-C ≤ 0` is positive. -/
theorem modelVolume_neg_pos {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) :
    0 < modelVolume (-C) (Module.finrank ℝ E) t :=
  modelVolume_pos (Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) ht
    ⟨ht.le, fun h => absurd h (by linarith)⟩

/-- **The all-centre volume bound from a single ball, with uniform constants.** Let `B_g(y, r)` be
relatively compact, `|Rm_g| ≤ C` on it, and `|B_g(y, r/2)| ≥ α ≥ 0`. For `0 < a ≤ r/4`, every centre
`x ∈ B̄_g(y, r/8)` has `|B_g(x, a)| ≥ α · (V(r/8)/V(r/2)) · (V(a)/V(r/4))`, `V = V_{-C}` the model
volume (`modelVolume`). The constant depends only on `n`, `C`, `r`, `α` and `a`. -/
theorem allCentre_volume_of_isCompact_closure (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (y : N)
    {C r α a : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (ha : 0 < a) (har : a ≤ r / 4)
    (hcpt : IsCompact (closure (riemannianBallOf g y r)))
    (hRm : ∀ x ∈ riemannianBallOf g y r, curvDerivNorm 0 g x ≤ C)
    (hvol : ENNReal.ofReal α ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g y (r / 2)))
    (x : N) (hx : x ∈ riemannianClosedBallOf g y (r / 8)) :
    ENNReal.ofReal (α * (modelVolume (-C) (Module.finrank ℝ E) (r / 8) /
        modelVolume (-C) (Module.finrank ℝ E) (r / 2)) *
        (modelVolume (-C) (Module.finrank ℝ E) a / modelVolume (-C) (Module.finrank ℝ E) (r / 4))) ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g x a) := by
  set V : ℝ → ℝ := modelVolume (-C) (Module.finrank ℝ E) with hV
  have hVpos : ∀ t, 0 < t → 0 < V t := fun t ht => modelVolume_neg_pos hC ht
  have h1 := mul_ofReal_div_le_of_cross (hVpos _ (by linarith))
    (ballVolume_cross_of_isCompact_closure g y hC (by linarith : (0 : ℝ) < r / 8)
      (by linarith : r / 8 ≤ r / 2) (by linarith : r / 2 < r) hcpt hRm)
  have hsub1 : riemannianBallOf g x (r / 2) ⊆ riemannianBallOf g y r :=
    riemannianBallOf_subset_of_edist_le g (by linarith) (by linarith) (by linarith) hx
  have h2 := mul_ofReal_div_le_of_cross (hVpos _ (by linarith))
    (ballVolume_cross_of_isCompact_closure g x hC ha har (by linarith : r / 4 < r / 2)
      (hcpt.of_isClosed_subset isClosed_closure (closure_mono hsub1))
      (fun z hz => hRm z (hsub1 hz)))
  have hxy : riemannianEDistOf g x y ≤ ENNReal.ofReal (r / 8) := by
    rw [riemannianEDistOf_comm]
    exact hx
  have hsub2 : riemannianBallOf g y (r / 8) ⊆ riemannianBallOf g x (r / 4) :=
    riemannianBallOf_subset_of_edist_le g (by linarith) (by linarith) (by linarith) hxy
  have hq1 : 0 ≤ V (r / 8) / V (r / 2) := (div_pos (hVpos _ (by linarith))
    (hVpos _ (by linarith))).le
  calc ENNReal.ofReal (α * (V (r / 8) / V (r / 2)) * (V a / V (r / 4)))
        = ENNReal.ofReal α * ENNReal.ofReal (V (r / 8) / V (r / 2)) *
            ENNReal.ofReal (V a / V (r / 4)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hα hq1), ENNReal.ofReal_mul hα]
    _ ≤ riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g y (r / 2)) *
          ENNReal.ofReal (V (r / 8) / V (r / 2)) * ENNReal.ofReal (V a / V (r / 4)) := by
          gcongr
    _ ≤ riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g y (r / 8)) *
          ENNReal.ofReal (V a / V (r / 4)) := by
          gcongr
    _ ≤ riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g x (r / 4)) *
          ENNReal.ofReal (V a / V (r / 4)) := by
          gcongr
    _ ≤ riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g x a) := h2

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
