/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitTwoSidedForward
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalTerminalConvergence
import DifferentialGeometry.Geometry.Metric.Construction.OpenExtension
import DifferentialGeometry.Geometry.Metric.DistancePullback
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.Restriction
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import DifferentialGeometry.Geometry.Metric.Convergence.Restriction
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic

/-!
# One two-sided stage of the pointed limit `P′` in the proof of Theorem 9.24, from a uniform stage

Bamler, *Compactness theory of the space of super Ricci flows*, proof of Theorem 9.24
(TeX l.6240–6242), takes a pointed limit `P′` of incomplete Ricci flows. Following scout S-PP, one
two-sided, full-radius stage of `P′` is built from DifferentialGeometry's local engines: a static
extraction at the base time `0`, a forward extraction on `[0, b]`
(`LocalFlowLimitTwoSidedForward`) and a backward extraction from `b` over `[a, b]` (this file).
This is not Hamilton's compactness theorem as printed, and DifferentialGeometry is only called.

This file takes the base-time stage as explicit hypotheses: the data `Q, gQ, V, q, Φ, G` and the
eight clauses of `exists_baseTime_stage` (`LocalFlowLimitTwoSidedStatic`), together with one more
clause `(S)`: the pull-backs `G k` of the base-time metrics are uniformly close to `gQ` on all of
`V`, `(1 - ε) gQ ≤ G k ≤ (1 + ε) gQ` for large `k`. Convergence on compact subsets of `V` alone
does not suffice (counter-model in the project notes §2).

## Main results

- `riemannianEDistOf_eq_of_localPullback`, `riemannianEDistOf_map_le_of_localPullback`,
  `riemannianEDistOf_lt_of_localPullback`: the intrinsic distance of a local pull-back by a
  partial diffeomorphism is the intrinsic distance of the image open set. Hence it bounds the
  distance between images from above, and conversely when the target ball lies in the image. The
  identification is DifferentialGeometry's `Geometry.Metric.edistOf_pullbackMetricCross` for
  `PartialDiffeomorph.toOpensDiffeo`.
- `exists_shrink_of_uniformStage`: **the shrink.** Under `(S)`, an open `W` with compact closure
  inside `V` whose images contain the closed base balls of the capture radius `r` for all large
  `k`, and whose intrinsic `gQ`-balls of radius `r` about `q` lie in a compact subset of `W`.
- `exists_twoSided_localFlowLimit_of_uniformStage`: **one two-sided stage.** A `LocalFlowLimit`
  on the window `[a, b]` (written `s = 2a - b`, `t = b`, so `(s + t)/2 = a`), with base-time
  capture of radius `r` and compact, preconnected limit balls of every radius `r' < r` at the
  base time. The backward engine is DifferentialGeometry's
  `PDE.RicciFlow.exists_local_flow_subsequence_of_terminal_metric_convergence`.
-/

open Set Filter TopologicalSpace Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section LocalPullbackDistance

variable {N P : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P] [T2Space P]

/-- **Distances of a local pull-back** (for the shrink of the base-time stage of `P′`, proof of
Bamler's Theorem 9.24, TeX l.6240–6242, one-stage form of scout S-PP). Let `Φ : N → P` be a
partial diffeomorphism, `O ⊆ N` open inside its source and `h` the pull-back of `gP` to `O`. The
`h`-distance on `O` is the intrinsic distance of the open image `Φ(O)` with the restriction of
`gP`. This is DifferentialGeometry's `Geometry.Metric.edistOf_pullbackMetricCross` for the
diffeomorphism `PartialDiffeomorph.toOpensDiffeo Φ hO : O ≃ Φ(O)`. -/
theorem riemannianEDistOf_eq_of_localPullback (gP : SmoothRiemannianMetric 𝓘(ℝ, E) P)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N P ∞) {O : Opens N} (hO : (O : Set N) ⊆ Φ.source)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) O)
    (hinner : ∀ (x : O) (v w : TangentSpace 𝓘(ℝ, E) x), h.inner x v w =
      gP.inner (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (x : N) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (x : N) w))
    (x x' : O) :
    riemannianEDistOf h x x' =
      riemannianEDistOf (gP.restrictOpen ⟨Φ '' (O : Set N), image_opens_isOpen Φ hO⟩)
        (PartialDiffeomorph.toOpensDiffeo Φ hO x) (PartialDiffeomorph.toOpensDiffeo Φ hO x') := by
  have hh : h = Diffeomorph.pullbackMetricCross
      (gP.restrictOpen ⟨Φ '' (O : Set N), image_opens_isOpen Φ hO⟩)
      (PartialDiffeomorph.toOpensDiffeo Φ hO) :=
    SmoothRiemannianMetric.ext_inner fun z v w => by
      rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
        PartialDiffeomorph.mfderiv_toOpensDiffeo, PartialDiffeomorph.mfderiv_toOpensDiffeo]
      exact hinner z v w
  rw [hh, Geometry.Metric.edistOf_pullbackMetricCross]

/-- **A local pull-back does not decrease distances of images** (for the shrink of the base-time
stage of `P′`, proof of Bamler's Theorem 9.24, TeX l.6240–6242, one-stage form of scout S-PP):
`d_{gP}(Φ x, Φ x') ≤ d_{(O, h)}(x, x')`, by `riemannianEDistOf_eq_of_localPullback` and
DifferentialGeometry's `riemannianEDistOf_le_restrictOpen`. -/
theorem riemannianEDistOf_map_le_of_localPullback (gP : SmoothRiemannianMetric 𝓘(ℝ, E) P)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N P ∞) {O : Opens N} (hO : (O : Set N) ⊆ Φ.source)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) O)
    (hinner : ∀ (x : O) (v w : TangentSpace 𝓘(ℝ, E) x), h.inner x v w =
      gP.inner (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (x : N) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (x : N) w))
    (x x' : O) : riemannianEDistOf gP (Φ x) (Φ x') ≤ riemannianEDistOf h x x' := by
  rw [riemannianEDistOf_eq_of_localPullback gP Φ hO h hinner]
  exact riemannianEDistOf_le_restrictOpen gP ⟨Φ '' (O : Set N), image_opens_isOpen Φ hO⟩
    (PartialDiffeomorph.toOpensDiffeo Φ hO x) (PartialDiffeomorph.toOpensDiffeo Φ hO x')

/-- **Lifting short distances through a local pull-back** (for the shrink of the base-time stage
of `P′`, proof of Bamler's Theorem 9.24, TeX l.6240–6242, one-stage form of scout S-PP): if the
`gP`-ball of radius `ρ` about `Φ x` lies in `Φ(O)` and `d_{gP}(Φ x, Φ x') < ρ`, then
`d_{(O, h)}(x, x') < ρ`. This is `riemannianEDistOf_eq_of_localPullback` with
DifferentialGeometry's
`Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset`. -/
theorem riemannianEDistOf_lt_of_localPullback (gP : SmoothRiemannianMetric 𝓘(ℝ, E) P)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N P ∞) {O : Opens N} (hO : (O : Set N) ⊆ Φ.source)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) O)
    (hinner : ∀ (x : O) (v w : TangentSpace 𝓘(ℝ, E) x), h.inner x v w =
      gP.inner (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (x : N) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (x : N) w))
    {ρ : ℝ} (x x' : O) (hball : riemannianBallOf gP (Φ x) ρ ⊆ Φ '' (O : Set N))
    (hlt : riemannianEDistOf gP (Φ x) (Φ x') < ENNReal.ofReal ρ) :
    riemannianEDistOf h x x' < ENNReal.ofReal ρ := by
  rw [riemannianEDistOf_eq_of_localPullback gP Φ hO h hinner]
  exact Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset gP _ _ _
    hball hlt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Distance zero** (for the capture radius `0` of the stage of `P′`, proof of Bamler's
Theorem 9.24, TeX l.6240–6242, one-stage form of scout S-PP): a point at Riemannian distance `0`
from `x` is `x`. This is DifferentialGeometry's
`Geometry.Riemannian.Exponential.riemannianEDist_eq_zero_imp_eq`. -/
theorem eq_of_riemannianEDistOf_le_zero [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) {x z : N} (h : riemannianEDistOf g x z ≤ 0) :
    x = z := by
  let : RiemannianBundle (fun p : N => TangentSpace 𝓘(ℝ, E) p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : N => TangentSpace 𝓘(ℝ, E) p) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact Geometry.Riemannian.Exponential.riemannianEDist_eq_zero_imp_eq _ _
    (nonpos_iff_eq_zero.mp h)

end LocalPullbackDistance

section Shrink

variable {X : ℕ → Type u} [∀ k, TopologicalSpace (X k)] [∀ k, ChartedSpace E (X k)]
  [∀ k, IsManifold 𝓘(ℝ, E) ∞ (X k)] [∀ k, T2Space (X k)]

/-- **The shrink of a uniform base-time stage** (proof of Bamler's Theorem 9.24, TeX l.6240–6242,
in the one-stage form of scout S-PP). Let `h k` be metrics on manifolds `X k` with base points
`z k`, `U k ⊆ X k` closed and open, `0 < r < r₁`, and let `Q, gQ, V, q, Φ, G` satisfy the
base-time clauses of `exists_baseTime_stage` at the capture radius `r₁` (relatively compact `V`,
`closure V` in every source, `Φ k q = z k`, `B̄_{h_k}(z_k, r₁) ⊆ Φ_k(V)`, `G k = Φ_k^* h_k`),
together with the uniform clause `(S)`: `(1 - ε) gQ ≤ G k ≤ (1 + ε) gQ` on all of `V` for large
`k`.

Then there are `N` and an open `W ∋ q` with compact closure inside `V` such that
`B̄_{h_j}(z_j, r) ⊆ Φ_j(W)` for every `j ≥ N`, and the intrinsic `gQ`-balls of `W` of radius `r`
about `q` lie in a fixed compact subset of `W`. Here `W = V ∩ Φ_N⁻¹ B_{h_N}(z_N, s₂)` with
`r < s₂ < r₁`. Short distances lift and push forward through `Φ_j`
(`riemannianEDistOf_lt_of_localPullback`, `riemannianEDistOf_map_le_of_localPullback`), and `(S)`
compares the intrinsic distances on `V` of `G j` and `G N` (DifferentialGeometry's
`edistOf_le_of_quad`). -/
theorem exists_shrink_of_uniformStage (h : ∀ k, SmoothRiemannianMetric 𝓘(ℝ, E) (X k))
    (z : ∀ k, X k) (U : ∀ k, Opens (X k)) (hU : ∀ k, IsClosed (U k : Set (X k)))
    {r r₁ : ℝ} (hr : 0 < r) (hrr₁ : r < r₁)
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
    (gQ : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (V : Opens Q) (q : Q)
    (Φ : ∀ k, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q (U k) ∞)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
    (hVcpt : IsCompact (closure (V : Set Q))) (hqV : q ∈ V)
    (hsource : ∀ k, closure (V : Set Q) ⊆ (Φ k).source)
    (hcenter : ∀ k, ((Φ k q : U k) : X k) = z k)
    (hcapture : ∀ k, riemannianClosedBallOf (h k) (z k) r₁ ⊆ Subtype.val '' (Φ k '' (V : Set Q)))
    (hmetric : ∀ k (x : V) (v w : TangentSpace 𝓘(ℝ, E) x), (G k).inner x v w =
      ((h k).restrictOpen (U k)).inner (Φ k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) w))
    (huniform : ∀ ε > 0, ∀ᶠ k in atTop, ∀ (x : V) (v : TangentSpace 𝓘(ℝ, E) x),
      (1 - ε) * (gQ.restrictOpen V).inner x v v ≤ (G k).inner x v v ∧
      (G k).inner x v v ≤ (1 + ε) * (gQ.restrictOpen V).inner x v v) :
    ∃ N : ℕ, ∃ W : Opens Q, q ∈ W ∧ IsCompact (closure (W : Set Q)) ∧
      closure (W : Set Q) ⊆ V ∧
      (∀ j ≥ N, riemannianClosedBallOf (h j) (z j) r ⊆ Subtype.val '' (Φ j '' (W : Set Q))) ∧
      ∃ K : Set W, IsCompact K ∧
        ∀ hq : q ∈ W, riemannianBallOf (gQ.restrictOpen W) ⟨q, hq⟩ r ⊆ K := by
  classical
  -- the radii `r < s₀ < s₂ < r₁`, the tolerance `ε` and the distortion `c = s₂ / s₀`
  set δ : ℝ := (r₁ - r) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set s₀ : ℝ := r + δ with hs₀
  set s₂ : ℝ := r + 3 * δ with hs₂
  have hs₀0 : 0 < s₀ := by linarith
  have hs₂0 : 0 < s₂ := by linarith
  have hs₂r₁ : s₂ < r₁ := by rw [hs₂, hδ]; linarith
  set ε : ℝ := (s₂ - s₀) / (s₂ + s₀) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hkey : (1 + ε) * s₀ = (1 - ε) * s₂ := by
    rw [hε]; field_simp; ring
  set c : ℝ := s₂ / s₀ with hc
  have hcs₀ : c * s₀ = s₂ := by rw [hc]; field_simp
  have hc0 : 0 < c := div_pos hs₂0 hs₀0
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ hs₀0]; linarith
  have hεc : 1 + ε ≤ c := by
    rw [hc, le_div_iff₀ hs₀0, hkey]; nlinarith [mul_pos hε0 hs₂0]
  have hsqrt : Real.sqrt c ≤ c :=
    calc Real.sqrt c ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = c := Real.sqrt_sq hc0.le
  have hcr : c * r < s₂ := by rw [← hcs₀]; exact mul_lt_mul_of_pos_left (by linarith) hc0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (huniform ε hε0)
  -- distances in the closed and open `U k` are the ambient distances
  have hdist : ∀ k (w w' : U k), riemannianEDistOf ((h k).restrictOpen (U k)) w w' =
      riemannianEDistOf (h k) w w' := fun k =>
    riemannianEDistOf_restrictOpen_of_isClosed _ _ (hU k)
  -- `f x = Φ_N x ∈ X N`, continuous on `closure V`
  set f : Q → X N := fun x => ((Φ N x : U N) : X N) with hf
  have hfcont : ContinuousOn f (closure (V : Set Q)) :=
    continuous_subtype_val.comp_continuousOn
      ((Φ N).contMDiffOn_toFun.continuousOn.mono (hsource N))
  have hfq : f q = z N := hcenter N
  -- the points of `closure V` sent into a closed ball of radius `σ ≤ r₁` form a compact subset
  -- of `V`
  have hK : ∀ σ ≤ r₁,
      IsCompact (closure (V : Set Q) ∩ f ⁻¹' riemannianClosedBallOf (h N) (z N) σ) ∧
      closure (V : Set Q) ∩ f ⁻¹' riemannianClosedBallOf (h N) (z N) σ ⊆ V := by
    intro σ hσ
    refine ⟨hVcpt.of_isClosed_subset (hfcont.preimage_isClosed_of_isClosed isClosed_closure
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)) inter_subset_left, ?_⟩
    rintro x ⟨hxcl, hxball⟩
    obtain ⟨w, ⟨x', hx'V, rfl⟩, hval⟩ :=
      hcapture N (riemannianClosedBallOf_mono _ _ hσ hxball)
    have heq : Φ N x' = Φ N x := Subtype.ext hval
    rw [← (Φ N).toPartialEquiv.injOn (hsource N (subset_closure hx'V)) (hsource N hxcl) heq]
    exact hx'V
  -- the shrunken domain
  let W : Opens Q := ⟨(V : Set Q) ∩ f ⁻¹' riemannianBallOf (h N) (z N) s₂,
    (hfcont.mono subset_closure).isOpen_inter_preimage V.isOpen
      (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist _ _) continuous_const)⟩
  have hWV : (W : Set Q) ⊆ V := inter_subset_left
  have hWV' : W ≤ V := fun x hx => hWV hx
  have hqW : q ∈ W := by
    refine ⟨hqV, ?_⟩
    change riemannianEDistOf (h N) (z N) (f q) < ENNReal.ofReal s₂
    rw [hfq, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 hs₂0
  obtain ⟨hKs₂, hKs₂V⟩ := hK s₂ hs₂r₁.le
  have hclW : closure (W : Set Q) ⊆
      closure (V : Set Q) ∩ f ⁻¹' riemannianClosedBallOf (h N) (z N) s₂ :=
    closure_minimal (fun x hx => ⟨subset_closure hx.1,
      le_of_lt (show riemannianEDistOf (h N) (z N) (f x) < ENNReal.ofReal s₂ from hx.2)⟩)
      hKs₂.isClosed
  -- capture at every `j ≥ N`
  have hcap : ∀ j ≥ N,
      riemannianClosedBallOf (h j) (z j) r ⊆ Subtype.val '' (Φ j '' (W : Set Q)) := by
    intro j hj w hw
    obtain ⟨_, ⟨x, hxV, rfl⟩, rfl⟩ := hcapture j (riemannianClosedBallOf_mono _ _ hrr₁.le hw)
    refine ⟨Φ j x, ⟨x, ⟨hxV, ?_⟩, rfl⟩, rfl⟩
    have hball : riemannianBallOf ((h j).restrictOpen (U j)) (Φ j q) s₀ ⊆
        Φ j '' (V : Set Q) := by
      intro w' hw'
      have hw'' : riemannianEDistOf (h j) (z j) w' < ENNReal.ofReal s₀ := by
        rw [← hcenter j, ← hdist]; exact hw'
      obtain ⟨w'', hw''V, hval⟩ := hcapture j
        (le_of_lt (hw''.trans_le (ENNReal.ofReal_le_ofReal (by linarith))))
      rwa [← Subtype.ext hval]
    have hlift := riemannianEDistOf_lt_of_localPullback ((h j).restrictOpen (U j)) (Φ j)
      (subset_closure.trans (hsource j)) (G j) (hmetric j) ⟨q, hqV⟩ ⟨x, hxV⟩ hball (by
        rw [hdist, hcenter j]
        exact lt_of_le_of_lt hw ((ENNReal.ofReal_lt_ofReal_iff hs₀0).2 (by linarith)))
    have hquad := edistOf_le_of_quad (G j) (G N) hc0 (fun x v => by
      have h1 := (hN N le_rfl x v).2
      have h2 := (hN j hj x v).1
      have h0 := metric_inner_self_nonneg (gQ.restrictOpen V) x v
      have h3 : (1 + ε) * s₀ * (gQ.restrictOpen V).inner x v v =
          (1 - ε) * s₂ * (gQ.restrictOpen V).inner x v v := by rw [hkey]
      rw [hc, div_mul_eq_mul_div, le_div_iff₀ hs₀0]
      nlinarith [mul_le_mul_of_nonneg_right h1 hs₀0.le, mul_le_mul_of_nonneg_left h2 hs₂0.le])
      ⟨q, hqV⟩ ⟨x, hxV⟩
    have hpush := riemannianEDistOf_map_le_of_localPullback ((h N).restrictOpen (U N)) (Φ N)
      (subset_closure.trans (hsource N)) (G N) (hmetric N) ⟨q, hqV⟩ ⟨x, hxV⟩
    rw [hdist] at hpush
    change riemannianEDistOf (h N) (z N) (f x) < ENNReal.ofReal s₂
    rw [← hfq]
    calc riemannianEDistOf (h N) (f q) (f x)
        ≤ riemannianEDistOf (G N) ⟨q, hqV⟩ ⟨x, hxV⟩ := hpush
      _ ≤ ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf (G j) ⟨q, hqV⟩ ⟨x, hxV⟩ := hquad
      _ < ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal s₀ :=
        ENNReal.mul_lt_mul_right (by simpa using hc0) ENNReal.ofReal_ne_top hlift
      _ = ENNReal.ofReal (Real.sqrt c * s₀) := (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
      _ ≤ ENNReal.ofReal s₂ := ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right hsqrt hs₀0.le).trans hcs₀.le)
  -- the limit balls: the compact set of points sent into the closed ball of radius `c r`
  obtain ⟨hKcr, hKcrV⟩ := hK (c * r) (hcr.le.trans hs₂r₁.le)
  have hKcrW : closure (V : Set Q) ∩ f ⁻¹' riemannianClosedBallOf (h N) (z N) (c * r) ⊆ W :=
    fun x hx => ⟨hKcrV hx, lt_of_le_of_lt hx.2
      ((ENNReal.ofReal_lt_ofReal_iff hs₂0).2 hcr)⟩
  refine ⟨N, W, hqW, hKs₂.of_isClosed_subset isClosed_closure hclW, hclW.trans hKs₂V, hcap,
    Subtype.val ⁻¹' (closure (V : Set Q) ∩ f ⁻¹' riemannianClosedBallOf (h N) (z N) (c * r)),
    Topology.IsInducing.subtypeVal.isCompact_preimage' hKcr (by rwa [Subtype.range_coe]), ?_⟩
  intro hq y hy
  refine ⟨subset_closure (hWV y.2), ?_⟩
  have hpush := riemannianEDistOf_map_le_of_localPullback ((h N).restrictOpen (U N)) (Φ N)
    (hWV.trans (subset_closure.trans (hsource N))) ((G N).restrictOpenOfSubset hWV')
    (fun x v w => hmetric N (Opens.inclusion hWV' x) v w) ⟨q, hq⟩ y
  rw [hdist] at hpush
  have hquad := edistOf_le_of_quad (gQ.restrictOpen W) ((G N).restrictOpenOfSubset hWV') hc0
    (fun x v => by
      have h1 := (hN N le_rfl (Opens.inclusion hWV' x) v).2
      have h0 := metric_inner_self_nonneg (gQ.restrictOpen W) x v
      calc ((G N).restrictOpenOfSubset hWV').inner x v v
          = (G N).inner (Opens.inclusion hWV' x) v v := rfl
        _ ≤ (1 + ε) * (gQ.restrictOpen V).inner (Opens.inclusion hWV' x) v v := h1
        _ = (1 + ε) * (gQ.restrictOpen W).inner x v v := rfl
        _ ≤ c * (gQ.restrictOpen W).inner x v v := mul_le_mul_of_nonneg_right hεc h0)
    ⟨q, hq⟩ y
  change riemannianEDistOf (h N) (z N) (f y) ≤ ENNReal.ofReal (c * r)
  rw [← hfq]
  calc riemannianEDistOf (h N) (f q) (f y)
      ≤ riemannianEDistOf ((G N).restrictOpenOfSubset hWV') ⟨q, hq⟩ y := hpush
    _ ≤ ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf (gQ.restrictOpen W) ⟨q, hq⟩ y := hquad
    _ ≤ ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal r := mul_le_mul_right hy.le _
    _ = ENNReal.ofReal (Real.sqrt c * r) := (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
    _ ≤ ENNReal.ofReal (c * r) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsqrt hr.le)

end Shrink

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

/-- **One two-sided stage of `P′` from a uniform base-time stage** (proof of Bamler's
Theorem 9.24, TeX l.6240–6242, in the one-stage form of scout S-PP; it is not Hamilton's
compactness theorem as printed). Let `g i` be smooth Ricci flows on `[a', b]`, `a' < a < 0 < b`,
on Hausdorff σ-compact manifolds `M i` modelled on `E` (`finrank E ≥ 1`), with base points `y i`,
relatively compact balls `B_{g_i(0)}(y_i, D')` for `D' < D`, and `|Rm| ≤ C` everywhere on the
window. Let `0 < r < r₁` and `R < D`. Let `phi, Q, gQ, V, q, Φ, G` satisfy the eight clauses of
`exists_baseTime_stage` at capture radius `r₁` and image radius `R`, and the uniform clause `(S)`:
for every `ε > 0`, eventually `(1 - ε) gQ ≤ G k ≤ (1 + ε) gQ` on all of `V`.

Then for some `R'` there is a `LocalFlowLimit` of `g` around `y` on the window `[a, b]` (written
`s = 2a - b`, `t = b`), with capture radius `0` and ball radius `R'` at the terminal time `b`,
such that at the base time `0`
- the image of its domain contains the closed ball `B̄_{g(0)}(y, r)` along the subsequence, and
- the balls of `L.limit 0` of every radius `r' < r` about the centre are relatively compact (in
  the domain) and preconnected.

The proof shrinks `V` with `(S)` (`exists_shrink_of_uniformStage`), runs the forward stage
(`exists_forward_stage`) to reach the time `b`, extends the time-`b` limit metric from a
neighbourhood of the closure of the shrunken domain to `Q` (DifferentialGeometry's
`exists_smooth_metric_agrees_on_neighborhood_of_is_closed`), and runs DifferentialGeometry's
backward engine `PDE.RicciFlow.exists_local_flow_subsequence_of_terminal_metric_convergence` from
`b` over `[a, b]`, with the jets of `curvDerivNorm_le_shiJetConst_of_window`. The limit at time
`0` is `gQ` by DifferentialGeometry's `metricCInf_unique`. -/
theorem exists_twoSided_localFlowLimit_of_uniformStage [NeZero (Module.finrank ℝ E)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (y : ∀ i, M i)
    {a' a b C D r r₁ R : ℝ} (ha'a : a' < a) (ha0 : a < 0) (hb0 : 0 < b)
    (hg : ∀ i, IsRicciFlowOn (g i) (Icc a' b))
    (hcpt : ∀ i, ∀ D' < D, IsCompact (closure (riemannianBallOf (g i 0) (y i) D')))
    (hRm : ∀ i, ∀ σ ∈ Icc a' b, ∀ z, curvDerivNorm 0 (g i σ) z ≤ C)
    (hr : 0 < r) (hrr₁ : r < r₁) (hRD : R < D)
    (phi : ℕ → ℕ) (hphi : StrictMono phi)
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
    [SecondCountableTopology Q] (gQ : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (V : Opens Q) (q : Q)
    (Φ : ∀ k, PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q
      (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k))) ∞)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) V)
    (hVcpt : IsCompact (closure (V : Set Q))) (hqV : q ∈ V)
    (hsource : ∀ k, closure (V : Set Q) ⊆ (Φ k).source)
    (hcenter : ∀ k, ((Φ k q : connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k))) : M (phi k)) =
      y (phi k))
    (hcapture : ∀ k, riemannianClosedBallOf (g (phi k) 0) (y (phi k)) r₁ ⊆
      Subtype.val '' (Φ k '' (V : Set Q)))
    (himage : ∀ k, Subtype.val '' (Φ k '' closure (V : Set Q)) ⊆
      riemannianBallOf (g (phi k) 0) (y (phi k)) R)
    (hmetric : ∀ k (x : V) (v w : TangentSpace 𝓘(ℝ, E) x), (G k).inner x v w =
      ((g (phi k) 0).restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k)))).inner
        (Φ k x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ k) (x : Q) w))
    (hconv : MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V))
    (huniform : ∀ ε > 0, ∀ᶠ k in atTop, ∀ (x : V) (v : TangentSpace 𝓘(ℝ, E) x),
      (1 - ε) * (gQ.restrictOpen V).inner x v v ≤ (G k).inner x v v ∧
      (G k).inner x v v ≤ (1 + ε) * (gQ.restrictOpen V).inner x v v) :
    ∃ R' : ℝ, ∃ L : LocalFlowLimit g y (show 2 * a - b < b by linarith) 0 R',
      (∀ k, riemannianClosedBallOf (g (L.sub k) 0) (y (L.sub k)) r ⊆
        Subtype.val '' (L.chart k '' (L.domain : Set L.Q))) ∧
      ∀ r' < r,
        IsCompact (closure (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r')) ∧
        IsPreconnected (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r') := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace E Q
  have : SigmaCompactSpace Q := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) V.isOpen)
  have ha' : a' < 0 := ha'a.trans ha0
  have hab : a < b := ha0.trans hb0
  have ha'b : a' < b := ha'a.trans hab
  set Λ := windowDistortion (Module.finrank ℝ E) C (b - a')
  have hΛ1 : 1 ≤ Λ := one_le_windowDistortion _ _ (by linarith)
  have hUc : ∀ i, IsClosed
      ((connectedComponentOpen (I := 𝓘(ℝ, E)) (y i) : Opens (M i)) : Set (M i)) :=
    fun _ => isClosed_connectedComponent
  have : ∀ i, SigmaCompactSpace (connectedComponentOpen (I := 𝓘(ℝ, E)) (y i)) :=
    fun i => (hUc i).sigmaCompactSpace
  -- 1. the forward stage on `[0, b]` over `V`
  obtain ⟨P, hP, rho₁, hrho₁, gF, -, -, hgFconv⟩ := exists_forward_stage g y ha' hb0 hRD hg hcpt
    hRm gQ V phi Φ G (fun k => subset_closure.trans (hsource k))
    (fun k => (image_mono (image_mono subset_closure)).trans (himage k)) hmetric hconv
  -- 2. the shrink, with `(S)`
  obtain ⟨N, W, hqW, hWcpt, hWV, hcap, K, hKcpt, hKball⟩ :=
    exists_shrink_of_uniformStage (X := fun k => M (phi k)) (fun k => g (phi k) 0)
      (fun k => y (phi k)) (fun k => connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi k)))
      (fun k => hUc (phi k)) hr hrr₁ gQ V q Φ G hVcpt hqV hsource hcenter hcapture hmetric
      huniform
  have hWV' : W ≤ V := fun x hx => hWV (subset_closure hx)
  have hWsrc : ∀ k, (W : Set Q) ⊆ (Φ k).source := fun k =>
    subset_closure.trans (hWV.trans (subset_closure.trans (hsource k)))
  have hWcl : ∀ x : W, (x : Q) ∈ closure (V : Set Q) := fun x =>
    subset_closure (hWV (subset_closure x.2))
  -- 3. a metric on `Q` equal to `gF b` near `closure W`
  obtain ⟨gB, V', hWV'', hV'V, hgB, -⟩ :=
    exists_smooth_metric_agrees_on_neighborhood_of_is_closed gQ V (gF b) isClosed_closure hWV
  have hgBW : gB.restrictOpen W = (gF b).restrictOpenOfSubset hWV' :=
    SmoothRiemannianMetric.ext_inner fun x v w => hgB x (hWV'' (subset_closure x.2)) v w
  -- 4. the backward engine from `b`, along indices `≥ N`
  set τ : ℕ → ℕ := fun n => rho₁ (n + N)
  have hshift : StrictMono fun n : ℕ => n + N := fun _ _ h => Nat.add_lt_add_right h N
  have hτ : StrictMono τ := hrho₁.comp hshift
  have hτN : ∀ n, N ≤ τ n := fun n => le_add_self.trans (hrho₁.id_le (n + N))
  let X := (pointedSeq (M := fun n => M (phi (τ n))) (fun n => g (phi (τ n)) b)
    (fun n => y (phi (τ n)))).connectedComponent
  let D0 := RealTimeInterval.closed a' b ha'b.le
  let S : ∀ n, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj n).M) D0 := fun n =>
    solutionOnRestrictOpen (toSolutionOn (g (phi (τ n))) D0)
      (connectedComponentOpen (I := 𝓘(ℝ, E)) (y (phi (τ n))))
  have hS : ∀ n, IsSolutionOn (S n) := fun n =>
    isSolutionOn_restrict_connCompOpen _ ((hg (phi (τ n))).isSolutionOn_closed ha'b subset_rfl)
      (y (phi (τ n)))
  let T : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) W := fun n => (P (τ n) b).restrictOpenOfSubset hWV'
  have hterminal : MetricCInfConvergenceOnCompacts T (gB.restrictOpen W) (gB.restrictOpen W) := by
    have h1 : MetricCInfConvergenceOnCompacts (fun i => P (rho₁ i) b) (gF b)
        (gQ.restrictOpen V) := fun K' hK' m ε hε =>
      (hgFconv K' hK' m ε hε).imp fun _ hN' i hi => hN' i hi b ⟨hb0.le, le_rfl⟩
    rw [hgBW]
    exact ((h1.comp_subseq hshift).change_reference (gF b)).restrictOpenOfSubset hWV'
  have hcurv : ∀ K' : Set W, IsCompact K' → ∀ m : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc a b, ∀ x ∈ K', curvDerivNorm m ((S n).base.metric t) (Φ (τ n) x) ≤ C' := by
    intro K' _ m
    refine ⟨max (shiJetConst (Module.finrank ℝ E) m (max C 1) (a - a') ((D - R) / (2 * Λ))) 0,
      le_max_right _ _, Eventually.of_forall fun n t ht x _ => ?_⟩
    refine le_trans ?_ (le_max_left _ _)
    refine (curvDerivNorm_restrictOpen _ _ m _).trans_le ?_
    exact curvDerivNorm_le_shiJetConst_of_window (y (phi (τ n))) (sub_pos.2 ha'a) (hg _)
      ⟨ha'.le, hb0.le⟩ ⟨by linarith [ht.1], ht.2⟩ hRD (hcpt _) (hRm _)
      (himage (τ n) ⟨_, ⟨x, hWcl x, rfl⟩, rfl⟩) m
  obtain ⟨Lb, -, hLb, -, -, -, rho₂, hrho₂, glim, hglimb, hglimsol, hglimconv⟩ :=
    PDE.RicciFlow.exists_local_flow_subsequence_of_terminal_metric_convergence X S hS W
      (fun n => Φ (τ n)) (fun n => hWsrc (τ n)) T (gB.restrictOpen W) hab
      (fun t ht => ⟨by linarith [ht.1], ht.2⟩) (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (fun n x v w => hP (τ n) b (Opens.inclusion hWV' x) v w) hterminal hcurv
  -- 5. the packaging, on the window `[a, b]` written as `[(s + t)/2, t]` with `s = 2a - b`
  have hmid : (2 * a - b + b) / 2 = a := by ring
  have hsol : ∀ (s : ℝ) (hs : s = a) (hsb : s ≤ b),
      IsSolutionOn (toSolutionOn glim (RealTimeInterval.closed s b hsb)) := by
    rintro s rfl hsb
    exact hglimsol
  refine ⟨4 * (Λ * R),
    { sub := fun k => phi (τ (rho₂ k))
      strictMono_sub := hphi.comp (hτ.comp hrho₂)
      Q := Q
      metric := gB
      domain := W
      center := q
      chart := fun k => Φ (τ (rho₂ k))
      isCompact_closure_domain := hWcpt
      center_mem := hqW
      closure_subset_source := fun k => hWV.trans (subset_closure.trans (hsource _))
      chart_center := fun k => hcenter _
      closedBall_subset := fun k z hz => ?_
      image_subset := fun k => ?_
      pullback := fun k => (Lb (rho₂ k)).base.metric
      pullback_inner := fun k v x c d => hLb (rho₂ k) v x c d
      limit := glim
      limit_terminal := hglimb
      isSolutionOn_limit := hsol _ hmid _
      tendsto := fun K' hK' m ε hε => (hglimconv K' hK' m ε hε).imp fun _ hN' k hk v hv =>
        hN' k hk v (by rwa [hmid] at hv) }, fun k => hcap _ (hτN _), fun r' hr' => ?_⟩
  · -- the closed ball of radius `0` is the base point
    have hz0 : y (phi (τ (rho₂ k))) = z :=
      eq_of_riemannianEDistOf_le_zero (g _ b) (le_of_le_of_eq hz ENNReal.ofReal_zero)
    exact ⟨Φ _ q, ⟨q, hqW, rfl⟩, (hcenter _).trans hz0⟩
  · -- the window distortion from time `0` to time `b`
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx0 := himage (τ (rho₂ k)) ⟨_, ⟨x, subset_closure (hWV hx), rfl⟩, rfl⟩
    change riemannianEDistOf (g _ b) (y _) _ ≤ ENNReal.ofReal (4 * (Λ * R) / 4)
    calc riemannianEDistOf (g _ b) (y _) _
        ≤ ENNReal.ofReal Λ * riemannianEDistOf (g _ 0) (y _) _ :=
          riemannianEDistOf_le_windowDistortion_mul ha'b (hg _) (hRm _) ⟨ha'b.le, le_rfl⟩
            ⟨ha'.le, hb0.le⟩ _ _
      _ ≤ ENNReal.ofReal Λ * ENNReal.ofReal R := mul_le_mul_right (le_of_lt hx0) _
      _ = ENNReal.ofReal (4 * (Λ * R) / 4) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1
        ring
  · -- the limit balls at the base time
    have hlim0 : glim 0 = gQ.restrictOpen W := by
      have hA : MetricCInfConvergenceOnCompacts (fun k => (Lb (rho₂ k)).base.metric 0) (glim 0)
          (gB.restrictOpen W) := fun K' hK' m ε hε =>
        (hglimconv K' hK' m ε hε).imp fun _ hN' k hk => hN' k hk 0 ⟨ha0.le, hb0.le⟩
      have hseq : (fun k => (Lb (rho₂ k)).base.metric 0) =
          fun k => (G (τ (rho₂ k))).restrictOpenOfSubset hWV' :=
        funext fun k => SmoothRiemannianMetric.ext_inner fun x v w =>
          (hLb (rho₂ k) 0 x v w).trans (hmetric _ (Opens.inclusion hWV' x) v w).symm
      have hrest : (gQ.restrictOpen V).restrictOpenOfSubset hWV' = gQ.restrictOpen W :=
        SmoothRiemannianMetric.ext_inner fun _ _ _ => rfl
      have hB : MetricCInfConvergenceOnCompacts (fun k => (Lb (rho₂ k)).base.metric 0)
          (gQ.restrictOpen W) (gQ.restrictOpen W) := by
        rw [hseq, ← hrest]
        exact (hconv.comp_subseq (hτ.comp hrho₂)).restrictOpenOfSubset hWV'
      exact metricCInf_unique _ _ _ _ _ hA hB
    change IsCompact (closure (riemannianBallOf (glim 0) (⟨q, hqW⟩ : W) r')) ∧
      IsPreconnected (riemannianBallOf (glim 0) (⟨q, hqW⟩ : W) r')
    rw [hlim0]
    refine ⟨hKcpt.of_isClosed_subset isClosed_closure
      (closure_minimal ((riemannianBallOf_mono _ _ hr'.le).trans (hKball hqW)) hKcpt.isClosed),
      ?_⟩
    rcases le_or_gt r' 0 with h0 | h0
    · have hempty : riemannianBallOf (gQ.restrictOpen W) (⟨q, hqW⟩ : W) r' = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have hx' : riemannianEDistOf (gQ.restrictOpen W) ⟨q, hqW⟩ x < ENNReal.ofReal r' := hx
        rw [ENNReal.ofReal_of_nonpos h0] at hx'
        exact ENNReal.not_lt_zero hx'
      rw [hempty]
      exact isPreconnected_empty
    · exact (isPathConnected_riemannianBallOf _ _ h0).isConnected.isPreconnected

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
