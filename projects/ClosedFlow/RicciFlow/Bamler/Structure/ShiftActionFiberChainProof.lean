/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberCompactChildren
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-! # Child (β1b), proved: fiber chains of bounded length

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7138–7144 (the flow-out of the level set by the `ℝ²`-action). The frozen generic (β1b)
`ShiftActionFiberChainStatement` (`CentredLimitWindowFiberCompactChildren.lean`) is proved by
`shiftActionFiberChain`.

*Proof.* Put `ρ = max r 0`, `K = |A| + |B| (3ρ + 1)` and `R_b = (1 + K)(2ρ + 1)`, chosen before
`F`. The projection `P z = Φ(z, -ȳ z)` is continuous, lands in the fiber and fixes fiber points.
Since `Φ(b, -ȳb) = Φ(Φ(b, ȳa - ȳb), -ȳa)`, `hiso` and the move bound at `b` give
`d(Pa, Pb) ≤ d(a, b) + K |ȳa - ȳb| ≤ (1 + K) d(a, b)` when `d(x₀, b) < 3ρ + 1`. So `F ∘ P` is
locally `(1 + K)`-Lipschitz near every point of `B(x, 2ρ + 1)`, for pairs in that ball. For
fiber points `x, x'` of `closure B(x₀, r)`, `d(x, x') ≤ 2ρ < 2ρ + 1`; along a `C¹` path of length
`< 2ρ + 1` (which stays in `B(x, 2ρ + 1)`), a Lebesgue number gives a fine partition and the
triangle inequality of `dY` sums the steps to `≤ (1 + K)(2ρ + 1)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

section Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Y : Type*}

/-- Telescoping for a function satisfying only the triangle inequality (at least one step). -/
private theorem sac_le_sum (dY : Y → Y → ℝ≥0∞) (htri : ∀ a b c, dY a c ≤ dY a b + dY b c)
    (f : ℕ → Y) : ∀ N, 0 < N → dY (f 0) (f N) ≤ ∑ k ∈ Finset.range N, dY (f k) (f (k + 1))
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp
  | N + 2, _ => by
    have ih := sac_le_sum dY htri f (N + 1) N.succ_pos
    rw [show N + 2 = N + 1 + 1 from rfl, Finset.sum_range_succ]
    exact (htri _ (f (N + 1)) _).trans (add_le_add ih le_rfl)

omit [IsManifold I ∞ M] in
/-- Additivity of `pathELength` along a monotone partition. -/
private theorem sac_sum_pathELength [∀ x : M, ENorm (TangentSpace I x)] (γ : ℝ → M)
    {u : ℕ → ℝ} (hu : Monotone u) (n : ℕ) :
    ∑ i ∈ Finset.range n, pathELength I γ (u i) (u (i + 1)) = pathELength I γ (u 0) (u n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pathELength_add (hu (Nat.zero_le n)) (hu (Nat.le_succ n))]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Chains along a near-shortest path.** If `G` is locally `L`-Lipschitz for `d_g`, into a
target with only a triangle inequality, near every point of `B(x, r)` and for pairs in that ball,
then `dY (G x) (G y) ≤ L r` whenever `d_g(x, y) < r`. -/
private theorem sac_chain (g : SmoothRiemannianMetric I M) (dY : Y → Y → ℝ≥0∞)
    (htri : ∀ a b c, dY a c ≤ dY a b + dY b c) (G : M → Y) (L : ℝ≥0∞) {x y : M} {r : ℝ≥0∞}
    (hr : riemannianEDistOf g x y < r)
    (hloc : ∀ p, riemannianEDistOf g x p < r → ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDistOf g x a < r → riemannianEDistOf g x b < r →
        dY (G a) (G b) ≤ L * riemannianEDistOf g a b) :
    dY (G x) (G y) ≤ L * r := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change ∀ p, riemannianEDist I x p < r → ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDist I x a < r → riemannianEDist I x b < r →
        dY (G a) (G b) ≤ L * riemannianEDist I a b at hloc
  change riemannianEDist I x y < r at hr
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt (I := I) (x := x) (y := y) hr
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, riemannianEDist I x (γ s) < r := fun s hs =>
    ((riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl hs.2)) hγ0 rfl hs.1).trans
      (by rw [← pathELength_add hs.1 hs.2]; exact le_self_add)).trans_lt hlen
  have hloc' : ∀ s : Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 (γ s), ∀ a ∈ U, ∀ b ∈ U,
      riemannianEDist I x a < r → riemannianEDist I x b < r →
        dY (G a) (G b) ≤ L * riemannianEDist I a b := fun s => hloc _ (hpt s s.2)
  choose U hU hUf using hloc'
  have hnb : ∀ s : Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s' ∈ Icc (0 : ℝ) 1, dist s' s < ε →
      γ s' ∈ U s := fun s =>
    Metric.mem_nhdsWithin_iff.1 (hγ.continuousOn s.1 s.2 (hU s)) |>.imp
      fun ε ⟨hε, h⟩ => ⟨hε, fun s' hs' hd => h ⟨hd, hs'⟩⟩
  choose ε hε hεU using hnb
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun s : Icc (0 : ℝ) 1 => Metric.ball (s : ℝ) (ε s)) isCompact_Icc
    (fun _ => Metric.isOpen_ball) fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, Metric.mem_ball_self (hε _)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  set u : ℕ → ℝ := fun k => min (k / N) 1 with hu
  have hmono : Monotone u := fun a b hab => min_le_min_right _
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hab) hNpos.le)
  have hu0 : u 0 = 0 := by simp [hu]
  have huN : u N = 1 := by simp [hu, div_self hNpos.ne']
  have huI : ∀ k, u k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hstep : ∀ k, dist (u (k + 1)) (u k) < δ := by
    intro k
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono (Nat.le_succ k)))]
    have h3 : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    exact (RicciFlow.Geometry.uniformPartition_step hNpos k).trans_lt h3
  have hlen' := hlen.le
  calc dY (G x) (G y) = dY (G (γ (u 0))) (G (γ (u N))) := by rw [hu0, huN, hγ0, hγ1]
    _ ≤ ∑ k ∈ Finset.range N, dY (G (γ (u k))) (G (γ (u (k + 1)))) :=
        sac_le_sum dY htri (fun k => G (γ (u k))) N (Nat.cast_pos.1 hNpos)
    _ ≤ ∑ k ∈ Finset.range N, L * pathELength I γ (u k) (u (k + 1)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨s, hs⟩ := hleb (u k) (huI k)
        have hk : γ (u k) ∈ U s := hεU s _ (huI k) (hs (Metric.mem_ball_self hδ))
        have hk1 : γ (u (k + 1)) ∈ U s := hεU s _ (huI (k + 1)) (hs (hstep k))
        refine (hUf s _ hk _ hk1 (hpt _ (huI k)) (hpt _ (huI (k + 1)))).trans ?_
        have hle := riemannianEDist_le_pathELength
          (hγ.mono (Icc_subset_Icc (huI k).1 (huI (k + 1)).2)) rfl rfl (hmono (Nat.le_succ k))
        gcongr
    _ = L * pathELength I γ 0 1 := by
        rw [← Finset.mul_sum, sac_sum_pathELength γ hmono N, hu0, huN]
    _ ≤ L * r := by gcongr

end Chain

/-- **Child (β1b), proved.** -/
theorem shiftActionFiberChain : ShiftActionFiberChainStatement.{u} := by
  intro d _ M _ _ _ _ g yS hsm Φ hΦ hΦ0 hadd hshift hiso hlip x₀ A B hmove r
  have hρ0 : 0 ≤ max r 0 := le_max_right _ _
  have hK0 : 0 ≤ |A| + |B| * (3 * max r 0 + 1) := by positivity
  refine ⟨(1 + (|A| + |B| * (3 * max r 0 + 1))) * (2 * max r 0 + 1),
    fun Y dY htri F hF x x' hx hx' hxc hx'c => ?_⟩
  have hcont : Continuous (windowVec yS) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (hsm a).continuous)
  have hP : Continuous fun z => Φ (z, -windowVec yS z) :=
    hΦ.comp (continuous_id.prodMk hcont.neg)
  have hPfib : ∀ z, windowVec yS (Φ (z, -windowVec yS z)) = 0 := fun z => by
    rw [hshift, add_neg_cancel]
  -- points of the closed ball
  have hcl : ∀ z ∈ closure (riemannianBallOf g x₀ r),
      riemannianEDistOf g x₀ z ≤ ENNReal.ofReal (max r 0) := by
    intro z hz
    have hz' : z ∈ riemannianClosedBallOf g x₀ (max r 0) := by
      refine closure_minimal (fun w hw => ?_)
        (Geometry.Metric.isClosed_riemannianClosedBallOf g x₀ (max r 0)) hz
      have hw' : riemannianEDistOf g x₀ w < ENNReal.ofReal r := hw
      exact le_of_lt (lt_of_lt_of_le hw' (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    exact hz'
  -- the projection is Lipschitz near the ball
  have hPlip : ∀ a b, riemannianEDistOf g x₀ b < ENNReal.ofReal (3 * max r 0 + 1) →
      riemannianEDistOf g (Φ (a, -windowVec yS a)) (Φ (b, -windowVec yS b)) ≤
        ENNReal.ofReal (1 + (|A| + |B| * (3 * max r 0 + 1))) * riemannianEDistOf g a b := by
    intro a b hb
    have hfin : riemannianEDistOf g x₀ b ≠ ⊤ := ne_top_of_lt hb
    have ht0 : 0 ≤ (riemannianEDistOf g x₀ b).toReal := ENNReal.toReal_nonneg
    have ht1 : (riemannianEDistOf g x₀ b).toReal ≤ 3 * max r 0 + 1 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hb.le
    have hΦb : Φ (b, -windowVec yS b) =
        Φ (Φ (b, windowVec yS a - windowVec yS b), -windowVec yS a) := by
      rw [hadd, show windowVec yS a - windowVec yS b + -windowVec yS a = -windowVec yS b by
        abel]
    have hw : ENNReal.ofReal ‖windowVec yS a - windowVec yS b‖ ≤ riemannianEDistOf g a b := by
      rw [← dist_eq_norm, ← edist_dist]
      exact hlip a b
    have hmv : riemannianEDistOf g b (Φ (b, windowVec yS a - windowVec yS b)) ≤
        ENNReal.ofReal (|A| + |B| * (3 * max r 0 + 1)) * riemannianEDistOf g a b := by
      calc riemannianEDistOf g b (Φ (b, windowVec yS a - windowVec yS b))
          ≤ ENNReal.ofReal ((A + B * (riemannianEDistOf g x₀ b).toReal) *
              ‖windowVec yS a - windowVec yS b‖) := hmove b _ hfin
        _ ≤ ENNReal.ofReal ((|A| + |B| * (3 * max r 0 + 1)) *
              ‖windowVec yS a - windowVec yS b‖) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            have h1 : B * (riemannianEDistOf g x₀ b).toReal ≤
                |B| * (riemannianEDistOf g x₀ b).toReal :=
              mul_le_mul_of_nonneg_right (le_abs_self B) ht0
            have h2 : |B| * (riemannianEDistOf g x₀ b).toReal ≤ |B| * (3 * max r 0 + 1) :=
              mul_le_mul_of_nonneg_left ht1 (abs_nonneg B)
            linarith [le_abs_self A]
        _ = ENNReal.ofReal (|A| + |B| * (3 * max r 0 + 1)) *
              ENNReal.ofReal ‖windowVec yS a - windowVec yS b‖ := ENNReal.ofReal_mul hK0
        _ ≤ ENNReal.ofReal (|A| + |B| * (3 * max r 0 + 1)) * riemannianEDistOf g a b := by
            gcongr
    calc riemannianEDistOf g (Φ (a, -windowVec yS a)) (Φ (b, -windowVec yS b))
        ≤ riemannianEDistOf g (Φ (a, -windowVec yS a)) (Φ (b, -windowVec yS a)) +
            riemannianEDistOf g (Φ (b, -windowVec yS a)) (Φ (b, -windowVec yS b)) :=
          riemannianEDistOf_triangle _ _ _ _
      _ = riemannianEDistOf g a b +
            riemannianEDistOf g b (Φ (b, windowVec yS a - windowVec yS b)) := by
          rw [hiso, hΦb, hiso]
      _ ≤ riemannianEDistOf g a b +
            ENNReal.ofReal (|A| + |B| * (3 * max r 0 + 1)) * riemannianEDistOf g a b :=
          add_le_add le_rfl hmv
      _ = ENNReal.ofReal (1 + (|A| + |B| * (3 * max r 0 + 1))) * riemannianEDistOf g a b := by
          rw [ENNReal.ofReal_add zero_le_one hK0, ENNReal.ofReal_one, add_mul, one_mul]
  have hxρ := hcl x hxc
  have hx'ρ := hcl x' hx'c
  have hr : riemannianEDistOf g x x' < ENNReal.ofReal (2 * max r 0 + 1) := by
    calc riemannianEDistOf g x x' ≤ riemannianEDistOf g x x₀ + riemannianEDistOf g x₀ x' :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal (max r 0) + ENNReal.ofReal (max r 0) := by
          rw [riemannianEDistOf_comm g x x₀]
          exact add_le_add hxρ hx'ρ
      _ = ENNReal.ofReal (2 * max r 0) := by rw [← ENNReal.ofReal_add hρ0 hρ0, two_mul]
      _ < ENNReal.ofReal (2 * max r 0 + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hchain : dY (F (Φ (x, -windowVec yS x))) (F (Φ (x', -windowVec yS x'))) ≤
      ENNReal.ofReal (1 + (|A| + |B| * (3 * max r 0 + 1))) *
        ENNReal.ofReal (2 * max r 0 + 1) := by
    refine sac_chain g dY htri (fun z => F (Φ (z, -windowVec yS z))) _ hr fun p _ => ?_
    obtain ⟨V, hV, hVf⟩ := hF _ (hPfib p)
    refine ⟨(fun z => Φ (z, -windowVec yS z)) ⁻¹' V, hP.continuousAt.preimage_mem_nhds hV, ?_⟩
    intro a ha b hb _ hbr
    have hb3 : riemannianEDistOf g x₀ b < ENNReal.ofReal (3 * max r 0 + 1) := by
      calc riemannianEDistOf g x₀ b ≤ riemannianEDistOf g x₀ x + riemannianEDistOf g x b :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (max r 0) + ENNReal.ofReal (2 * max r 0 + 1) :=
            ENNReal.add_lt_add_of_le_of_lt
              (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxρ) hxρ hbr
        _ = ENNReal.ofReal (3 * max r 0 + 1) := by
            rw [← ENNReal.ofReal_add hρ0 (by positivity)]
            congr 1
            ring
    exact (hVf _ ha _ hb (hPfib a) (hPfib b)).trans (hPlip a b hb3)
  have hPx : Φ (x, -windowVec yS x) = x := by rw [hx, neg_zero, hΦ0]
  have hPx' : Φ (x', -windowVec yS x') = x' := by rw [hx', neg_zero, hΦ0]
  rw [hPx, hPx'] at hchain
  exact hchain.trans_eq (ENNReal.ofReal_mul (by positivity)).symm

end RicciFlow.Bamler.Structure
