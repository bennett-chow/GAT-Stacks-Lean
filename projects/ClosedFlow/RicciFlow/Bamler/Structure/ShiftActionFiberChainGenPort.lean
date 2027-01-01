/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberCompactGenPort
import RicciFlow.Bamler.MetricFlow.RegularSliceDistance
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Children (β1b-Gen) and (β2b-Gen), proved: fiber chains and the link Lipschitz bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7138–7144 (the flow-out of the level set by the `ℝᵏ`-action). The frozen generic (β1b-Gen)
`ShiftActionFiberChainStatementGen` (`CentredLimitWindowFiberCompactGenPort.lean`) is proved by
`shiftActionFiberChainGen`, a verbatim port of the proved `ℝ²` version `shiftActionFiberChain`
(`ShiftActionFiberChainProof.lean`), `Fin 2 ↦ Fin k`, `windowVec ↦ windowVecGen`. The private
helpers `sac_*` of that file are copied as `sacGen_*`.

*Proof.* Put `ρ = max r 0`, `K = |A| + |B| (3ρ + 1)` and `R_b = (1 + K)(2ρ + 1)`, chosen before
`F`. The projection `P z = Φ(z, -ȳ z)` is continuous, lands in the fiber and fixes fiber points.
Since `Φ(b, -ȳb) = Φ(Φ(b, ȳa - ȳb), -ȳa)`, `hiso` and the move bound at `b` give
`d(Pa, Pb) ≤ d(a, b) + K |ȳa - ȳb| ≤ (1 + K) d(a, b)` when `d(x₀, b) < 3ρ + 1`. So `F ∘ P` is
locally `(1 + K)`-Lipschitz near every point of `B(x, 2ρ + 1)`, for pairs in that ball. For
fiber points `x, x'` of `closure B(x₀, r)`, `d(x, x') ≤ 2ρ < 2ρ + 1`; along a `C¹` path of length
`< 2ρ + 1` (which stays in `B(x, 2ρ + 1)`), a Lebesgue number gives a fine partition and the
triangle inequality of `dY` sums the steps to `≤ (1 + K)(2ρ + 1)`. No step uses `k = 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section ChainGen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Y : Type*}

/-- Telescoping for a function satisfying only the triangle inequality (at least one step). -/
private theorem sacGen_le_sum (dY : Y → Y → ℝ≥0∞) (htri : ∀ a b c, dY a c ≤ dY a b + dY b c)
    (f : ℕ → Y) : ∀ N, 0 < N → dY (f 0) (f N) ≤ ∑ k ∈ Finset.range N, dY (f k) (f (k + 1))
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp
  | N + 2, _ => by
    have ih := sacGen_le_sum dY htri f (N + 1) N.succ_pos
    rw [show N + 2 = N + 1 + 1 from rfl, Finset.sum_range_succ]
    exact (htri _ (f (N + 1)) _).trans (add_le_add ih le_rfl)

omit [IsManifold I ∞ M] in
/-- Additivity of `pathELength` along a monotone partition. -/
private theorem sacGen_sum_pathELength [∀ x : M, ENorm (TangentSpace I x)] (γ : ℝ → M)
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
private theorem sacGen_chain (g : SmoothRiemannianMetric I M) (dY : Y → Y → ℝ≥0∞)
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
        sacGen_le_sum dY htri (fun k => G (γ (u k))) N (Nat.cast_pos.1 hNpos)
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
        rw [← Finset.mul_sum, sacGen_sum_pathELength γ hmono N, hu0, huN]
    _ ≤ L * r := by gcongr

end ChainGen

/-- **Child (β1b-Gen), proved** (port of `shiftActionFiberChain`, `Fin 2 ↦ Fin k`). With
`ρ = max r 0`, `K = |A| + |B| (3ρ + 1)` and `R_b = (1 + K)(2ρ + 1)` chosen before `F`, the
projection `P z = Φ(z, -ȳ z)` onto the fiber is `(1 + K)`-Lipschitz near the ball; `F ∘ P` is then
locally `(1 + K)`-Lipschitz there, and a near-shortest path from `x` to `x'` with a Lebesgue
number sums the steps. -/
theorem shiftActionFiberChainGen : ShiftActionFiberChainStatementGen.{u} := by
  intro k d _ M _ _ _ _ g yS hsm Φ hΦ hΦ0 hadd hshift hiso hlip x₀ A B hmove r
  have hρ0 : 0 ≤ max r 0 := le_max_right _ _
  have hK0 : 0 ≤ |A| + |B| * (3 * max r 0 + 1) := by positivity
  refine ⟨(1 + (|A| + |B| * (3 * max r 0 + 1))) * (2 * max r 0 + 1),
    fun Y dY htri F hF x x' hx hx' hxc hx'c => ?_⟩
  have hcont : Continuous (windowVecGen yS) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (hsm a).continuous)
  have hP : Continuous fun z => Φ (z, -windowVecGen yS z) :=
    hΦ.comp (continuous_id.prodMk hcont.neg)
  have hPfib : ∀ z, windowVecGen yS (Φ (z, -windowVecGen yS z)) = 0 := fun z => by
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
      riemannianEDistOf g (Φ (a, -windowVecGen yS a)) (Φ (b, -windowVecGen yS b)) ≤
        ENNReal.ofReal (1 + (|A| + |B| * (3 * max r 0 + 1))) * riemannianEDistOf g a b := by
    intro a b hb
    have hfin : riemannianEDistOf g x₀ b ≠ ⊤ := ne_top_of_lt hb
    have ht0 : 0 ≤ (riemannianEDistOf g x₀ b).toReal := ENNReal.toReal_nonneg
    have ht1 : (riemannianEDistOf g x₀ b).toReal ≤ 3 * max r 0 + 1 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hb.le
    have hΦb : Φ (b, -windowVecGen yS b) =
        Φ (Φ (b, windowVecGen yS a - windowVecGen yS b), -windowVecGen yS a) := by
      rw [hadd, show windowVecGen yS a - windowVecGen yS b + -windowVecGen yS a =
        -windowVecGen yS b by abel]
    have hw : ENNReal.ofReal ‖windowVecGen yS a - windowVecGen yS b‖ ≤ riemannianEDistOf g a b := by
      rw [← dist_eq_norm, ← edist_dist]
      exact hlip a b
    have hmv : riemannianEDistOf g b (Φ (b, windowVecGen yS a - windowVecGen yS b)) ≤
        ENNReal.ofReal (|A| + |B| * (3 * max r 0 + 1)) * riemannianEDistOf g a b := by
      calc riemannianEDistOf g b (Φ (b, windowVecGen yS a - windowVecGen yS b))
          ≤ ENNReal.ofReal ((A + B * (riemannianEDistOf g x₀ b).toReal) *
              ‖windowVecGen yS a - windowVecGen yS b‖) := hmove b _ hfin
        _ ≤ ENNReal.ofReal ((|A| + |B| * (3 * max r 0 + 1)) *
              ‖windowVecGen yS a - windowVecGen yS b‖) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            have h1 : B * (riemannianEDistOf g x₀ b).toReal ≤
                |B| * (riemannianEDistOf g x₀ b).toReal :=
              mul_le_mul_of_nonneg_right (le_abs_self B) ht0
            have h2 : |B| * (riemannianEDistOf g x₀ b).toReal ≤ |B| * (3 * max r 0 + 1) :=
              mul_le_mul_of_nonneg_left ht1 (abs_nonneg B)
            linarith [le_abs_self A]
        _ = ENNReal.ofReal (|A| + |B| * (3 * max r 0 + 1)) *
              ENNReal.ofReal ‖windowVecGen yS a - windowVecGen yS b‖ := ENNReal.ofReal_mul hK0
        _ ≤ ENNReal.ofReal (|A| + |B| * (3 * max r 0 + 1)) * riemannianEDistOf g a b := by
            gcongr
    calc riemannianEDistOf g (Φ (a, -windowVecGen yS a)) (Φ (b, -windowVecGen yS b))
        ≤ riemannianEDistOf g (Φ (a, -windowVecGen yS a)) (Φ (b, -windowVecGen yS a)) +
            riemannianEDistOf g (Φ (b, -windowVecGen yS a)) (Φ (b, -windowVecGen yS b)) :=
          riemannianEDistOf_triangle _ _ _ _
      _ = riemannianEDistOf g a b +
            riemannianEDistOf g b (Φ (b, windowVecGen yS a - windowVecGen yS b)) := by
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
  have hchain : dY (F (Φ (x, -windowVecGen yS x))) (F (Φ (x', -windowVecGen yS x'))) ≤
      ENNReal.ofReal (1 + (|A| + |B| * (3 * max r 0 + 1))) *
        ENNReal.ofReal (2 * max r 0 + 1) := by
    refine sacGen_chain g dY htri (fun z => F (Φ (z, -windowVecGen yS z))) _ hr fun p _ => ?_
    obtain ⟨V, hV, hVf⟩ := hF _ (hPfib p)
    refine ⟨(fun z => Φ (z, -windowVecGen yS z)) ⁻¹' V, hP.continuousAt.preimage_mem_nhds hV, ?_⟩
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
  have hPx : Φ (x, -windowVecGen yS x) = x := by rw [hx, neg_zero, hΦ0]
  have hPx' : Φ (x', -windowVecGen yS x') = x' := by rw [hx', neg_zero, hΦ0]
  rw [hPx, hPx'] at hchain
  exact hchain.trans_eq (ENNReal.ofReal_mul (by positivity)).symm


/-! ## (β2b-Gen): a link map is locally `1`-Lipschitz on the fiber

Port of `WindowFiberLinkLipschitzProof.lean` (Bamler III line 7138; Bamler II, Theorem 9.24),
`4 ↦ n` in the private helpers (copied as `wflGen_*`) and the window vocabulary
`windowSliceComponent ↦ windowSliceComponentGen` etc. Let `c'` be the link chart of the fiber
point `x`. Both ends of `[-5/8, -1/2]` are relatively open chart times of every link chart, so
links are unique; `c'` has dimension `n`, so `Rm = 0` below `-1/2` and
`c'.metric (-1/2) = c'.metric (-5/8)`; near `x`,
`d_c(F a, F b) = d_{c'(-1/2)}(βa, βb) = d_{c'(-5/8)}(βa, βb) = d_g(a, b) ≤ d_S(a, b)`.
-/

section LinkLipschitzGen

open TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open _root_.Bamler _root_.Bamler.MetricFlowPair _root_.Bamler.MetricFlow

section HelpersGen

variable {I : Set ℝ} {F : MetricFlow.{u} I} {n : ℕ}

/-- A closed interval of chart times whose endpoints are relatively open chart times lies in the
relative interior of the chart interval. -/
private theorem wflGen_Icc_subset_openTimes (χ : F.RegularChart) {a b : ℝ}
    (hsub : Icc a b ⊆ χ.times) (ha : a ∈ χ.openTimes) (hb : b ∈ χ.openTimes) :
    Icc a b ⊆ χ.openTimes := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · exact h1 ▸ ha
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · exact h2 ▸ hb
  exact ⟨hsub ht, mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (Icc_mem_nhds h1 h2) hsub)⟩

/-- The chart of a window link has `[-5/8, -1/2]` among its relatively open chart times. -/
private theorem wflGen_link_openTimes {c : F.RegularChart} {hq : (-1 / 2 : ℝ) ∈ c.times}
    (hint : (-1 / 2 : ℝ) ∈ interior c.times) {q' : c.Carrier} {x : SliceManifold F (-5 / 8) n}
    {c' : F.RegularChart} {b : c'.Carrier} (h₁ : (-1 / 2 : ℝ) ∈ c'.times)
    (h₂ : (-5 / 8 : ℝ) ∈ c'.times) (hI : uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times)
    (h12 : c'.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩))
    (h58 : c'.toSpaceTime (b, ⟨-5 / 8, h₂⟩) = ((x : F.regularPart) : F.SpaceTime)) :
    Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.openTimes := by
  have hreg12 : F.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-1 / 2, h₁⟩) (h12 ▸ hreg12)
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c' (b, ⟨-5 / 8, h₂⟩)
      (h58 ▸ (x : F.regularPart).2)
  have hIcc : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times := by
    rw [← uIcc_of_le (by norm_num)]
    exact hI
  exact wflGen_Icc_subset_openTimes c' hIcc ho58 ho12

/-- **Uniqueness of links**: a chart worldline over `[-5/8, -1/2]` through the point `x` at
`-5/8` reaches the linked point at `-1/2`. -/
private theorem wflGen_link_eq (hTI : F.TransitionsTimeIndependent) {c : F.RegularChart}
    {hq : (-1 / 2 : ℝ) ∈ c.times} (hint : (-1 / 2 : ℝ) ∈ interior c.times) {q' : c.Carrier}
    {x : SliceManifold F (-5 / 8) n} (hl : WindowFiberLinkGen c hq q' x) (φ : F.RegularChart)
    (hφ : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ φ.openTimes) (β : φ.Carrier)
    (hβ : φ.toSpaceTime (β, ⟨-5 / 8, (hφ ⟨le_rfl, by norm_num⟩).1⟩) =
      ((x : F.regularPart) : F.SpaceTime)) :
    φ.toSpaceTime (β, ⟨-1 / 2, (hφ ⟨by norm_num, le_rfl⟩).1⟩) =
      c.toSpaceTime (q', ⟨-1 / 2, hq⟩) := by
  obtain ⟨c', b, h₁, h₂, hI, h12, h58⟩ := hl
  have hO := wflGen_link_openTimes hint h₁ h₂ hI h12 h58
  rw [← h12]
  exact RegularChart.toSpaceTime_eq_of_transitionsTimeIndependent hTI φ c' hφ hO
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (hβ.trans h58.symm)

/-- Chart times in the interior of `[-5/8, -1/2]` are interior chart times, and so are its ends
when the flow's times are neighbourhoods of them. -/
private theorem wflGen_Icc_subset_interior (χ : F.RegularChart)
    (h : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ χ.openTimes) (h58 : I ∈ 𝓝 (-5 / 8 : ℝ))
    (h12 : I ∈ 𝓝 (-1 / 2 : ℝ)) : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior χ.times := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · rw [← h1]
    have h' := (h ⟨le_rfl, by norm_num⟩).2
    rw [nhdsWithin_eq_nhds.2 h58] at h'
    exact mem_interior_iff_mem_nhds.2 h'
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · rw [h2]
    have h' := (h ⟨by norm_num, le_rfl⟩).2
    rw [nhdsWithin_eq_nhds.2 h12] at h'
    exact mem_interior_iff_mem_nhds.2 h'
  exact mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Ioo_mem_nhds h1 h2)
    fun s hs => (h ⟨hs.1.le, hs.2.le⟩).1)

/-- **The flow is static on the window**: an `n`-dimensional chart whose interior times contain
`[-5/8, -1/2]` has `g(-1/2) = g(-5/8)` when `Rm = 0` below `-1/2`. -/
private theorem wflGen_metric_eq
    (hRm : ∀ (c : F.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric s) q = 0)
    (χ : F.RegularChart) (hd : χ.dim = n) (h : Icc (-5 / 8 : ℝ) (-1 / 2) ⊆ interior χ.times) :
    χ.metric (-1 / 2) = χ.metric (-5 / 8) := by
  have h12 : (-1 / 2 : ℝ) ∈ interior χ.times := h ⟨by norm_num, le_rfl⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 isOpen_interior (-5 / 8 : ℝ) (h ⟨le_rfl, by norm_num⟩)
  have hsub : Ioo (-5 / 8 - ε) (-1 / 2 : ℝ) ⊆ χ.times := by
    intro s hs
    rcases le_or_gt s (-5 / 8) with hs' | hs'
    · apply interior_subset
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1]
    · exact interior_subset (h ⟨hs'.le, hs.2.le⟩)
  have hRm' : ∀ s ∈ Ioo (-5 / 8 - ε) (-1 / 2 : ℝ), ∀ x, metricRm04At (χ.metric s) x = 0 :=
    fun s hs => hRm χ s (hsub hs) hs.2 hd
  have h58 : (-5 / 8 : ℝ) ∈ Ioo (-5 / 8 - ε) (-1 / 2 : ℝ) := ⟨by linarith, by norm_num⟩
  refine SmoothRiemannianMetric.ext_inner fun x v w => ?_
  have hc : ContinuousAt (fun r => (χ.metric r).inner x v w) (-1 / 2) :=
    (χ.isRicciFlowOn.hasDerivAt h12 x v w).continuousAt
  have hlim : Tendsto (fun r => (χ.metric r).inner x v w) (𝓝[<] (-1 / 2))
      (𝓝 ((χ.metric (-5 / 8)).inner x v w)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -5 / 8 - ε < (-1 / 2 : ℝ))] with r hr
    rw [metric_eq_of_isRicciFlowOn_rm04_eq_zero χ.isRicciFlowOn hsub hRm' hr h58]
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim

end HelpersGen

/-- **Child (β2b-Gen), proved** (port of `windowFiberLinkLipschitz`, `4 ↦ n`). The link chart
`c'` of the fiber point `x` has dimension `n`, so `Rm = 0` below `-1/2` makes
`c'.metric (-1/2) = c'.metric (-5/8)`; near `x` the link map reads as the identity of `c'` between
the slices `-5/8` and `-1/2`, and restriction to the open window component only increases
distances. -/
theorem windowFiberLinkLipschitzGen (n : ℕ) : WindowFiberLinkLipschitzStatementGen.{u} n := by
  intro _ R H hH hRm c₀ q₀ hc₀d hc₀t c hq _ hint yS Fm hF x hx
  have hTI := hH.transitionsTimeIndependent
  obtain ⟨c', β₀, h₁, h₂, hI, h12, h58⟩ := hF x hx
  have hO := wflGen_link_openTimes hint h₁ h₂ hI h12 h58
  have ho58 : (-5 / 8 : ℝ) ∈ c'.openTimes := hO ⟨le_rfl, by norm_num⟩
  have hd : c'.dim = n := SliceManifold.dim_eq_of_toSpaceTime_eq _ c' h₂ h58
  have hR12 : R.times ∈ 𝓝 (-1 / 2 : ℝ) :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hint) c.times_subset
  have hR58 : R.times ∈ 𝓝 (-5 / 8 : ℝ) := by
    obtain ⟨c₁, -, -, hJ, -⟩ := windowSliceComponentGen_subset R.flow _ x.2
    exact Filter.mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num))
      (hJ.trans c₁.times_subset)
  have hmet := wflGen_metric_eq hRm c' hd (wflGen_Icc_subset_interior c' hO hR58 hR12)
  obtain ⟨U58, hU58, hU58e⟩ := c'.exists_mem_nhds_riemannianEDistOf_sliceMetric_eq ho58 hd β₀
  obtain ⟨U12, hU12, hU12e⟩ := c'.localIsometry ⟨-1 / 2, h₁⟩ β₀
  obtain ⟨Uc, hUc, hUce⟩ := c.localIsometry ⟨-1 / 2, hq⟩ (Fm x)
  have hcont : Continuous fun β : c'.Carrier => c'.toSpaceTime (β, ⟨-1 / 2, h₁⟩) :=
    c'.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set V : Set c'.Carrier := (fun β : c'.Carrier => c'.toSpaceTime (β, ⟨-1 / 2, h₁⟩)) ⁻¹'
    (c.toSpaceTime '' (interior Uc ×ˢ univ))
  have hVn : V ∈ 𝓝 β₀ := by
    refine (hcont.isOpen_preimage _ (c.isOpenEmbedding_toSpaceTime.isOpenMap _
      (isOpen_interior.prod isOpen_univ))).mem_nhds ?_
    exact ⟨(Fm x, ⟨-1 / 2, hq⟩), ⟨mem_interior_iff_mem_nhds.2 hUc, mem_univ _⟩, h12.symm⟩
  have hW : U58 ∩ U12 ∩ V ∈ 𝓝 β₀ := inter_mem (inter_mem hU58 hU12) hVn
  have hx0 : (x : SliceManifold R.flow (-5 / 8) n) = c'.toSliceManifold ho58 hd β₀ :=
    SliceManifold.ext (Subtype.ext h58.symm)
  -- the link of a fiber point near `x`, read through `c'`
  have key : ∀ (z : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
      (βz : c'.Carrier), βz ∈ V → c'.toSliceManifold ho58 hd βz = z → windowVecGen yS z = 0 →
      Fm z ∈ Uc ∧ c.slice ⟨-1 / 2, hq⟩ (Fm z) = c'.slice ⟨-1 / 2, h₁⟩ βz := by
    intro z βz hβzV hβz hz
    have hβ' : c'.toSpaceTime (βz, ⟨-5 / 8, (hO ⟨le_rfl, by norm_num⟩).1⟩) =
        (((z : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime) :=
      congrArg (fun w : SliceManifold R.flow (-5 / 8) n =>
        ((w : R.flow.regularPart) : R.flow.SpaceTime)) hβz
    have heq := wflGen_link_eq hTI hint (hF z hz) c' hO βz hβ'
    have hmem : c'.toSpaceTime (βz, ⟨-1 / 2, h₁⟩) ∈ c.toSpaceTime '' (interior Uc ×ˢ univ) :=
      hβzV
    obtain ⟨p, hp1, hp⟩ := hmem
    have hpe : p = (Fm z, ⟨-1 / 2, hq⟩) := c.injective_toSpaceTime (hp.trans heq)
    rw [hpe] at hp1
    exact ⟨interior_subset hp1.1, RegularChart.slice_eq_of_toSpaceTime_eq c c' hq h₁ heq.symm⟩
  refine ⟨Subtype.val ⁻¹' (c'.toSliceManifold ho58 hd '' (U58 ∩ U12 ∩ V)), ?_, ?_⟩
  · apply continuous_subtype_val.continuousAt.preimage_mem_nhds
    rw [hx0]
    exact (c'.isOpenEmbedding_toSliceManifold ho58 hd).isOpenMap.image_mem_nhds hW
  rintro a ⟨βa, hβaW, hβa⟩ b ⟨βb, hβbW, hβb⟩ ha hb
  obtain ⟨hFa, hsa⟩ := key a βa hβaW.2 hβa ha
  obtain ⟨hFb, hsb⟩ := key b βb hβbW.2 hβb hb
  calc riemannianEDistOf (c.metric (-1 / 2)) (Fm a) (Fm b)
      = edist (c.slice ⟨-1 / 2, hq⟩ (Fm a)) (c.slice ⟨-1 / 2, hq⟩ (Fm b)) :=
        (hUce _ hFa _ hFb).symm
    _ = edist (c'.slice ⟨-1 / 2, h₁⟩ βa) (c'.slice ⟨-1 / 2, h₁⟩ βb) := by rw [hsa, hsb]
    _ = riemannianEDistOf (c'.metric (-1 / 2)) βa βb := hU12e _ hβaW.1.2 _ hβbW.1.2
    _ = riemannianEDistOf (c'.metric (-5 / 8)) βa βb := by rw [hmet]
    _ = riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) n)
          (c'.toSliceManifold ho58 hd βa) (c'.toSliceManifold ho58 hd βb) :=
        (hU58e _ hβaW.1.1 _ hβbW.1.1).symm
    _ = riemannianEDistOf (SliceManifold.metric R.flow (-5 / 8) n)
          (a : SliceManifold R.flow (-5 / 8) n) (b : SliceManifold R.flow (-5 / 8) n) := by
        rw [hβa, hβb]
    _ ≤ riemannianEDistOf
          (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) a b :=
        riemannianEDistOf_le_restrictOpen (SliceManifold.metric R.flow (-5 / 8) n)
          (windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)) a b

end LinkLipschitzGen

/-! ## (α3b′-Gen) over the one remaining child -/

/-- **(α3b′-Gen) over (β2a-Gen) alone**: `centredLimitWindowFiberCompactGen'_of_children` with
(β1b-Gen) `shiftActionFiberChainGen` and (β2b-Gen) `windowFiberLinkLipschitzGen` discharged. -/
theorem centredLimitWindowFiberCompactGen'_of_linkMap {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hLink : WindowFiberLinkMapStatementGen.{u} n) :
    CentredLimitWindowFiberCompactStatementGen'.{u} E n :=
  centredLimitWindowFiberCompactGen'_of_children shiftActionFiberChainGen hLink
    (windowFiberLinkLipschitzGen n)

end RicciFlow.Bamler.Structure
