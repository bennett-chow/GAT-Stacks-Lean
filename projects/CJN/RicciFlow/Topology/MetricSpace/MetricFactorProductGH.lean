/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.SourceRadialBallApproximation
import RicciFlow.CheegerNaber2015.AlmostSplitting.GromovHausdorffSplitting
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.L2Product

/-! A compact transverse factor and exact closed-ball GH comparison
for a proper coordinate factor. -/

noncomputable section
open Set WithLp
namespace Metric
/-- A dense retained coordinate map and actual strip coverage construct a
compact transverse factor and control exact closed-ball GH distance for
an arbitrary proper metric coordinate factor.
The factor is the closure of the retained transverse images; it is not
assumed to be the whole initial compact target. Only the source needs
radial geodesics. -/
theorem ghDistClosedBalls_product_of_dense_coordinate_image
    {X Y V : Type*} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [CompactSpace Y]
    [MetricSpace V] [ProperSpace V]
    {G G₀ : Set X} (hG₀G : G₀ ⊆ G) (o : X) (ho : o ∈ G₀)
    (f : X → V) (proj : G → Y) (c : V) {R S T d e ρ : ℝ}
    (hR : 0 ≤ R) (hd : 0 ≤ d) (he : 0 ≤ e) (hρ : 0 < ρ)
    (herror : d + 2 * ρ ≤ R) (hbuffer : R + e + ρ + d ≤ S)
    (hbase : dist (f o) c + R ≤ T)
    (hseg : ∀ x : X, ∃ γ : Path o x,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist o x)
    (hdense : ∀ x ∈ closedBall o S, ∃ z ∈ G₀, dist x z ≤ ρ)
    (hinside : G ∩ closedBall o S ⊆ G₀)
    (hmetric : ∀ x y : G,
      |dist (toLp 2 (f x.val, proj x)) (toLp 2 (f y.val, proj y)) - dist x.val y.val| ≤ d)
    (hstrip : ∀ x : G, x.val ∈ G₀ → ∀ v : V, dist v c ≤ T →
      ∃ z : G, dist (toLp 2 (f z.val, proj z)) (toLp 2 (v, proj x)) ≤ e) :
    let Z : Set Y := closure (proj '' {x : G | x.val ∈ G₀})
    let : CompactSpace Z := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    ∃ z₀ : Z, z₀.val = proj ⟨o, hG₀G ho⟩ ∧
      ghDistClosedBalls o (toLp 2 (f o, z₀)) ⟨R, hR⟩ ≤ 2 * e + 9 * d / 2 + 11 * ρ := by
  classical
  let Z : Set Y := closure (proj '' {x : G | x.val ∈ G₀})
  let : CompactSpace Z := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let oG : G := ⟨o, hG₀G ho⟩
  let z₀ : Z := ⟨proj oG, subset_closure ⟨oG, ho, rfl⟩⟩
  let q : WithLp 2 (V × Z) := toLp 2 (f o, z₀)
  let ψ : G → WithLp 2 (V × Y) := fun x => toLp 2 (f x.val, proj x)
  let emb : WithLp 2 (V × Z) → WithLp 2 (V × Y) :=
    fun w => toLp 2 (w.fst, w.snd.val)
  have hemb (w v : WithLp 2 (V × Z)) : dist (emb w) (emb v) = dist w v := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [emb, prod_dist_sq_eq_of_L2, toLp_fst, toLp_snd]
    rfl
  have hRS : R ≤ S := by linarith
  have hchoose (x : closedBall o S) : ∃ z : G, z.val ∈ G₀ ∧ dist x.val z.val ≤ ρ ∧
      (x.val ∈ G₀ → z.val = x.val) := by
    by_cases hx : x.val ∈ G₀
    · exact ⟨⟨x.val, hG₀G hx⟩, hx, by simpa using hρ.le, fun _ => rfl⟩
    · obtain ⟨z, hz, hdist⟩ := hdense x.val x.property
      exact ⟨⟨z, hG₀G hz⟩, hz, hdist, fun h => False.elim (hx h)⟩
  choose pick hpick hpickDist hpickFix using hchoose
  let F : closedBall o S → WithLp 2 (V × Z) := fun x =>
    toLp 2 (f (pick x).val, ⟨proj (pick x), subset_closure ⟨pick x, hpick x, rfl⟩⟩)
  have hFemb (x : closedBall o S) : emb (F x) = ψ (pick x) := rfl
  have hF0 : F ⟨o, mem_closedBall_self (hR.trans hRS)⟩ = q := by
    have hp : pick ⟨o, mem_closedBall_self (hR.trans hRS)⟩ = oG :=
      Subtype.ext (hpickFix _ ho)
    simp only [F, hp]
    rfl
  have hFd (x y : closedBall o S) : |dist (F x) (F y) - dist x y| ≤ d + 2 * ρ := by
    rw [← hemb, hFemb, hFemb]
    have hm := abs_le.mp (hmetric (pick x) (pick y))
    have h₁ := dist_triangle4 (pick x).val x.val y.val (pick y).val
    have h₂ := dist_triangle4 x.val (pick x).val (pick y).val y.val
    rw [dist_comm (pick x).val x.val] at h₁
    rw [dist_comm (pick y).val y.val] at h₂
    change |dist (ψ (pick x)) (ψ (pick y)) - dist x.val y.val| ≤ d + 2 * ρ
    apply abs_le.mpr
    constructor <;> linarith only [hm.1, hm.2, h₁, h₂, hpickDist x, hpickDist y]
  have hden : ∀ w ∈ closedBall q R, ∃ x, dist (F x) w ≤ e + ρ := by
    intro w hw
    have hfirst : dist w.fst (f o) ≤ R := by
      have hh := (WithLp.dist_fst_le w q).trans hw
      simpa only [q, toLp_fst] using hh
    have htime : dist w.fst c ≤ T :=
      (dist_triangle _ _ _).trans (by linarith only [hfirst, hbase])
    obtain ⟨z, hz, hclose⟩ := Metric.mem_closure_iff.mp w.snd.property ρ hρ
    obtain ⟨x, hx, hxz⟩ := hz
    subst z
    obtain ⟨z, hz⟩ := hstrip x hx w.fst htime
    have hproductNear : dist (toLp 2 (w.fst, proj x)) (emb w) ≤ ρ := by
      have heq : dist (toLp 2 (w.fst, proj x)) (emb w) = dist (proj x) w.snd.val := by
        apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
        simp only [emb, prod_dist_sq_eq_of_L2, toLp_fst, toLp_snd, dist_self, zero_pow,
          zero_add, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true]
      rw [heq, dist_comm]
      exact hclose.le
    have hzW : dist (ψ z) (emb w) ≤ e + ρ :=
      (dist_triangle _ _ _).trans (add_le_add hz hproductNear)
    have hzS : z.val ∈ closedBall o S := by
      have hm := (abs_le.mp (hmetric z oG)).1
      have ht := dist_triangle (ψ z) (emb w) (emb q)
      have hq : emb q = ψ oG := rfl
      rw [hemb, hq] at ht
      change dist z.val o ≤ S
      change -d ≤ dist (ψ z) (ψ oG) - dist z.val o at hm
      have hw' : dist w q ≤ R := hw
      linarith only [hm, ht, hzW, hw', hbuffer]
    have hz₀ : z.val ∈ G₀ := hinside ⟨z.property, hzS⟩
    let zz : closedBall o S := ⟨z.val, hzS⟩
    have hpz : pick zz = z := Subtype.ext (hpickFix zz hz₀)
    refine ⟨zz, ?_⟩
    rw [← hemb, hFemb, hpz]
    exact hzW
  refine ⟨z₀, rfl, ?_⟩
  have hgh := ghDist_closedBall_le_of_source_radial_geodesics o q hR hRS herror
    hseg F hF0 hFd hden
  let : Nonempty (closedBall o R) := ⟨⟨o, mem_closedBall_self hR⟩⟩
  let : Nonempty (closedBall q R) := ⟨⟨q, mem_closedBall_self hR⟩⟩
  change GromovHausdorff.ghDist (closedBall o R) (closedBall q R) ≤ _
  linarith only [hgh]
end Metric
