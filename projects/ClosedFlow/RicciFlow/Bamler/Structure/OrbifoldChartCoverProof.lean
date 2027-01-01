/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OrbifoldChartQuotientDistSplit

/-! # Child (Fo-4) of (F-1o): the orbifold chart covers small balls about `p`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.46 (l.1144–1146), chart form
`IsIsolatedOrbifold4`.

`OrbifoldChartCoverStatement` (`IsolatedOrbifoldAlmostFlatSplit.lean`, frozen): for an orbifold
chart `(Γ, h, r, π)` at a singular point `p` and every `t > 0`, `π(B(0, t)) ⊇ B(p, s)`.

*Why the chart alone does not suffice.* `IsOrbifoldChart4` does not exclude points near the
boundary sphere of `B(0, r)` being mapped close to `p`: collapse `S³ ∪ {0}` in the closed unit
ball to one point `p` (quotient length metric); the open ball maps injectively and openly onto
the quotient, isometrically away from `0`, yet `π(B(0, t))` is no neighbourhood of `p`. That space
violates clause 3 of the singular space structure (`d|_ℛ` is the intrinsic distance `d_g`, which
does not see the shortcut through `p`), and clause 3 is exactly what the proof uses.

*Proof.* Fix `0 < τ < min(t, r₄, r)`, `r₄` from (Q-2a) `orbifoldChartOpen`. Then
`W = π(B(0, τ) ∖ 0)` is open, `C = π(B̄(0, τ))` and `K = π(S(0, τ))` are compact, and `p ∉ K`
(fibres are orbits), so `B(p, δ) ∩ K = ∅` for some `δ > 0`. Let `s = min(δ, ρ') / 3`, `ρ'` the
isolatedness radius. For `y ∈ B(p, s) ∖ {p}` (regular), pick `a ∈ B(0, τ) ∖ 0` with
`π a ∈ B(p, s)`; clause 3 gives a `C¹` path in `ℛ_X` from `π a` to `y` of `g`-length `< 2 s`, so
its image `P` lies in `B(p, 3 s) ∖ {p}`. Points of `closure W ∩ P` lie in `C ∖ K ∖ {p} ⊆ W`; `P` is
connected and meets `W` at `π a`, hence `P ⊆ W` and `y ∈ π(B(0, τ))`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric DifferentialGeometry Manifold
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
open Bundle in
/-- **Short regular paths.** In a singular space of dimension `4`, two regular points at distance
`< D` are joined by a path in the regular part all of whose points are at distance `< D` from the
initial point (clause 3: `d|_ℛ` is the Riemannian length distance of `g_X`). -/
theorem SingularSpaceData.exists_regular_path {X : Type} [MetricSpace X]
    (reg : SingularSpaceData 4 X) (u v : reg.R) {D : ℝ≥0∞}
    (huv : edist (reg.ι u) (reg.ι v) < D) :
    ∃ γ : ℝ → reg.R, γ 0 = u ∧ γ 1 = v ∧ ContinuousOn γ (Icc 0 1) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, edist (reg.ι u) (reg.ι (γ σ)) < D := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 4) : reg.R → Type _) :=
    ⟨reg.g.toRiemannianMetric⟩
  have hd : ∀ a b : reg.R, edist (reg.ι a) (reg.ι b) = riemannianEDist (𝓡 4) a b :=
    fun a b => reg.singular.edist_eq a b
  rw [hd] at huv
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt (I := 𝓡 4) huv
  refine ⟨γ, hγ0, hγ1, hγ.continuousOn, fun σ hσ => ?_⟩
  rw [hd, ← hγ0]
  refine lt_of_le_of_lt ?_ hlen
  exact (riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl hσ.2)) rfl rfl
    hσ.1).trans (pathELength_mono le_rfl hσ.2)

/-- **(Fo-4) proved: the chart covers small balls about `p`.** -/
theorem orbifoldChartCover : OrbifoldChartCoverStatement := by
  intro X _ reg hiso p hp Γ h r π hΓ hch t ht
  obtain ⟨r₄, hr₄, hopen⟩ := orbifoldChartOpen X reg hiso p hp Γ h r π hΓ hch
  obtain ⟨hr, -, hcont, -, hπ0, hfib, -⟩ := hch
  obtain ⟨ρ', hρ', hiso1⟩ := hiso.1 p hp
  set τ : ℝ := min t (min r₄ r) / 2 with hτ
  have hm : 0 < min t (min r₄ r) := lt_min ht (lt_min hr₄ hr)
  have hτpos : 0 < τ := by positivity
  have hτt : τ < t := by
    have := min_le_left t (min r₄ r)
    linarith
  have hτr₄ : τ < r₄ := by
    have := (min_le_right t (min r₄ r)).trans (min_le_left r₄ r)
    linarith
  have hτr : τ < r := by
    have := (min_le_right t (min r₄ r)).trans (min_le_right r₄ r)
    linarith
  have hBr : closedBall (0 : 𝔼⁴) τ ⊆ ball 0 r := closedBall_subset_ball hτr
  -- the only preimage of `p` in `B(0, r)` is `0`
  have hfib0 : ∀ x ∈ ball (0 : 𝔼⁴) r, π x = p → x = 0 := by
    intro x hxr hpx
    obtain ⟨γ, -, h0⟩ := (hfib x hxr 0 (mem_ball_self hr)).1 (by rw [hpx, hπ0])
    simpa using (congrArg γ.symm h0).symm
  -- `W = π(B(0, τ) ∖ 0)` is open
  set W : Set X := π '' (ball (0 : 𝔼⁴) τ \ {0}) with hW
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, ⟨hxτ, hx0⟩, rfl⟩
    exact hopen x (ball_subset_ball hτr₄.le hxτ) hx0 _
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hxτ, hx0⟩)
  -- `C = π(B̄(0, τ))` is closed and `K = π(S(0, τ))` misses a ball about `p`
  have hCc : IsClosed (π '' closedBall (0 : 𝔼⁴) τ) :=
    ((isCompact_closedBall 0 τ).image_of_continuousOn (hcont.mono hBr)).isClosed
  have hKc : IsClosed (π '' sphere (0 : 𝔼⁴) τ) :=
    ((isCompact_sphere 0 τ).image_of_continuousOn
      (hcont.mono (sphere_subset_closedBall.trans hBr))).isClosed
  have hpK : p ∉ π '' sphere (0 : 𝔼⁴) τ := by
    rintro ⟨x, hx, hpx⟩
    have hx0 := hfib0 x (hBr (sphere_subset_closedBall hx)) hpx
    rw [hx0, mem_sphere, dist_self] at hx
    exact hτpos.ne hx
  obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl p hpK
  set s : ℝ := min δ ρ' / 3 with hs
  have hspos : 0 < s := by have := lt_min hδ hρ'; positivity
  have hsδ : 3 * s ≤ δ := by have := min_le_left δ ρ'; linarith
  have hsρ : 3 * s ≤ ρ' := by have := min_le_right δ ρ'; linarith
  refine ⟨s, hspos, fun y hy => ?_⟩
  by_cases hyp : y = p
  · exact ⟨0, mem_ball_self ht, hπ0.trans hyp.symm⟩
  -- regular points near `p`
  have hreg : ∀ q ∈ ball p ρ', q ≠ p → q ∈ range reg.ι := fun q hq hqp => by
    by_contra hn
    exact hqp (hiso1 q hq hn)
  have hyρ : y ∈ ball p ρ' := ball_subset_ball (by linarith) hy
  obtain ⟨v, rfl⟩ := hreg _ hyρ hyp
  -- a point `a ≠ 0` near `0` with `π a` near `p`
  have hpre : π ⁻¹' ball p s ∈ 𝓝 (0 : 𝔼⁴) :=
    (hcont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).preimage_mem_nhds
      (by rw [hπ0]; exact ball_mem_nhds p hspos)
  have hev : ∀ᶠ a in 𝓝[≠] (0 : 𝔼⁴), a ∈ π ⁻¹' ball p s ∩ ball 0 τ :=
    nhdsWithin_le_nhds (inter_mem hpre (ball_mem_nhds 0 hτpos))
  obtain ⟨a, ⟨haS, haτ⟩, ha0⟩ := (hev.and self_mem_nhdsWithin).exists
  have haW : π a ∈ W := ⟨a, ⟨haτ, ha0⟩, rfl⟩
  have hap : π a ≠ p := fun h' => ha0 (hfib0 a (ball_subset_ball hτr.le haτ) h')
  obtain ⟨u, hu⟩ := hreg _ (ball_subset_ball (by linarith) haS) hap
  -- a short path in the regular part from `π a` to `y`
  have huv : edist (reg.ι u) (reg.ι v) < ENNReal.ofReal (2 * s) := by
    rw [edist_lt_ofReal, hu]
    have h1 := mem_ball.1 haS
    have h2 := mem_ball'.1 hy
    calc dist (π a) (reg.ι v) ≤ dist (π a) p + dist p (reg.ι v) := dist_triangle _ _ _
      _ < s + s := add_lt_add h1 h2
      _ = 2 * s := by ring
  obtain ⟨γ, hγ0, hγ1, hγc, hγd⟩ := reg.exists_regular_path u v huv
  set P : Set X := (reg.ι ∘ γ) '' Icc 0 1 with hP
  have hPc : IsPreconnected P :=
    isPreconnected_Icc.image _ (reg.singular.isOpenEmbedding.continuous.comp_continuousOn hγc)
  -- the path stays in `B(p, δ) ∖ {p}`
  have hPδ : ∀ z ∈ P, z ∈ ball p δ ∧ z ≠ p := by
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨?_, fun h' => hp (h' ▸ mem_range_self _)⟩
    have h1 := mem_ball'.1 haS
    have h2 : dist (π a) (reg.ι (γ σ)) < 2 * s := by
      rw [← hu]; exact edist_lt_ofReal.1 (hγd σ hσ)
    rw [mem_ball']
    calc dist p (reg.ι (γ σ)) ≤ dist p (π a) + dist (π a) (reg.ι (γ σ)) := dist_triangle _ _ _
      _ < s + 2 * s := add_lt_add h1 h2
      _ ≤ δ := by linarith
  have hPW : P ⊆ W := by
    refine hPc.subset_of_closure_inter_subset hWo ⟨π a, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, haW⟩ ?_
    · simp [hγ0, hu]
    · rintro z ⟨hzW, hzP⟩
      obtain ⟨hzδ, hzp⟩ := hPδ z hzP
      have hzC : z ∈ π '' closedBall (0 : 𝔼⁴) τ :=
        closure_minimal (image_mono fun x hx => ball_subset_closedBall hx.1) hCc hzW
      obtain ⟨x, hx, rfl⟩ := hzC
      have hxs : x ∉ sphere (0 : 𝔼⁴) τ := fun hxs => hδK hzδ (mem_image_of_mem π hxs)
      have hxτ : x ∈ ball (0 : 𝔼⁴) τ := by
        rw [mem_closedBall] at hx
        rw [mem_sphere] at hxs
        exact mem_ball.2 (lt_of_le_of_ne hx hxs)
      refine ⟨x, ⟨hxτ, fun hx0 => hzp ?_⟩, rfl⟩
      rw [mem_singleton_iff.1 hx0, hπ0]
  obtain ⟨x, ⟨hxτ, -⟩, hx⟩ :=
    hPW (show reg.ι v ∈ P from ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hγ1]⟩)
  exact ⟨x, ball_subset_ball hτt.le hxτ, hx⟩

end RicciFlow.Bamler.Structure
