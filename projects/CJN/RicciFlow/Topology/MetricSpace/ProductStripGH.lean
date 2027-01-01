/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.Topology.MetricSpace.MetricFactorProductGH

/-!
A compact product factor from dense retained coordinates and actual strip coverage.
-/

noncomputable section
open Set WithLp
namespace Metric
/-- A dense retained coordinate map and actual strip coverage construct a
compact transverse factor and control exact closed-ball GH distance.
The factor is the closure of the retained transverse images; it is not
assumed to be the whole initial compact target. Only the source needs
radial geodesics. -/
theorem ghDistClosedBalls_product_of_dense_strip
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [CompactSpace Y]
    {G G₀ : Set X} (hG₀G : G₀ ⊆ G) (o : X) (ho : o ∈ G₀)
    (f : X → ℝ) (proj : G → Y) {R S T c d e ρ : ℝ}
    (hR : 0 ≤ R) (hd : 0 ≤ d) (he : 0 ≤ e) (hρ : 0 < ρ)
    (herror : d + 2 * ρ ≤ R) (hbuffer : R + e + ρ + d ≤ S)
    (hbase : |f o - c| + R ≤ T)
    (hseg : ∀ x : X, ∃ γ : Path o x,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist o x)
    (hdense : ∀ x ∈ closedBall o S, ∃ z ∈ G₀, dist x z ≤ ρ)
    (hinside : G ∩ closedBall o S ⊆ G₀)
    (hmetric : ∀ x y : G,
      |dist (toLp 2 (f x.val, proj x)) (toLp 2 (f y.val, proj y)) - dist x.val y.val| ≤ d)
    (hstrip : ∀ x : G, x.val ∈ G₀ → ∀ v : ℝ, |v - c| ≤ T →
      ∃ z : G, dist (toLp 2 (f z.val, proj z)) (toLp 2 (v, proj x)) ≤ e) :
    let Z : Set Y := closure (proj '' {x : G | x.val ∈ G₀})
    let : CompactSpace Z := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    ∃ z₀ : Z, z₀.val = proj ⟨o, hG₀G ho⟩ ∧
      ghDistClosedBalls o (toLp 2 (f o, z₀)) ⟨R, hR⟩ ≤ 2 * e + 9 * d / 2 + 11 * ρ := by
  apply ghDistClosedBalls_product_of_dense_coordinate_image hG₀G o ho f proj c
    hR hd he hρ herror hbuffer (by simpa only [Real.dist_eq] using hbase)
    hseg hdense hinside hmetric
  intro x hx v hv
  exact hstrip x hx v (by simpa only [Real.dist_eq] using hv)
end Metric
