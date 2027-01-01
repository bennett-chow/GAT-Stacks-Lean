/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevChartsDevelopChildrenProofE
import DifferentialGeometry.Analysis.Calculus.Compactness.CountableFiniteJet

/-! # Child (3C) of the flat development, proved: Arzelà–Ascoli in `C^∞` on a manifold

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7295 ("converge … to an isometric embedding"). The frozen statement is
`WeakBckwdsDevSmoothSubseqStatement` (`WeakBckwdsDevChartsDevelopChildren.lean`).

**Refute note.** True as frozen and proved here. Non-vacuous: constant sequences satisfy every
hypothesis. `σ`-compactness makes the open `V` a countable union of closed coordinate balls
(`weakBckwdsDev_exists_chart_ball_cover`); on a ball the derivative bound of order one and the
pointwise bound at the centre bound the maps (mean value theorem), so the countable-family
Arzelà–Ascoli theorem `exists_countable_family_finite_order_subsequence` gives one subsequence
converging in `C^p` on every ball, for every `p`. The limit `G` is the pointwise limit; in each
ball it is the chart limit, hence smooth, and the chain rule through the ball's chart gives the
convergence of the differentials.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **A countable cover of an open set by closed coordinate balls.** In a `σ`-compact
manifold, a nonempty open `V` is covered by the open balls of countably many closed balls of
atlas charts, each closed ball lying in its chart target and mapped into `V`. -/
theorem weakBckwdsDev_exists_chart_ball_cover {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SigmaCompactSpace M] {V : Set M}
    (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ (c : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (z : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ),
      (∀ a, c a ∈ atlas (EuclideanSpace ℝ (Fin n)) M) ∧
      (∀ a, Metric.closedBall (z a) (r a) ⊆ (c a).target ∧
        (c a).symm '' Metric.closedBall (z a) (r a) ⊆ V) ∧
      ∀ x ∈ V, ∃ a, x ∈ (c a).source ∧ c a x ∈ Metric.ball (z a) (r a) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  have hρ : ∀ x : M, ∃ ρ : ℝ, (x ∈ V → 0 < ρ) ∧
      Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin n)) x x) ρ ⊆
        (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∩
          (chartAt (EuclideanSpace ℝ (Fin n)) x).symm ⁻¹' V := by
    intro x
    by_cases hx : x ∈ V
    · have hW := (chartAt (EuclideanSpace ℝ (Fin n)) x).isOpen_inter_preimage_symm hV
      have hmem : chartAt (EuclideanSpace ℝ (Fin n)) x x ∈
          (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∩
            (chartAt (EuclideanSpace ℝ (Fin n)) x).symm ⁻¹' V := by
        refine ⟨(chartAt _ x).map_source (mem_chart_source _ x), ?_⟩
        rw [mem_preimage, (chartAt _ x).left_inv (mem_chart_source _ x)]
        exact hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hmem
      exact ⟨ε / 2, fun _ => half_pos hε,
        (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
    · refine ⟨-1, fun h => (hx h).elim, ?_⟩
      rw [Metric.closedBall_eq_empty.2 (by norm_num)]
      exact empty_subset _
  choose ρ hρpos hρsub using hρ
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x => (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∩
      (chartAt (EuclideanSpace ℝ (Fin n)) x) ⁻¹' Metric.ball (chartAt _ x x) (ρ x))
    (fun x => (chartAt _ x).isOpen_inter_preimage Metric.isOpen_ball)
  obtain ⟨x₀, -⟩ := hVne
  obtain ⟨f, hf⟩ := (hTc.insert x₀).exists_eq_range (insert_nonempty x₀ T)
  refine ⟨fun a => chartAt _ (f a), fun a => chartAt _ (f a) (f a), fun a => ρ (f a),
    fun a => chart_mem_atlas _ (f a), fun a => ⟨fun w hw => (hρsub (f a) hw).1, ?_⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hρsub (f a) hw).2
  · intro x hx
    have hxO : x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∩
        (chartAt (EuclideanSpace ℝ (Fin n)) x) ⁻¹' Metric.ball (chartAt _ x x) (ρ x) :=
      ⟨mem_chart_source _ x, Metric.mem_ball_self (hρpos x hx)⟩
    have hx' : x ∈ ⋃ y ∈ T, (chartAt (EuclideanSpace ℝ (Fin n)) y).source ∩
        (chartAt (EuclideanSpace ℝ (Fin n)) y) ⁻¹' Metric.ball (chartAt _ y y) (ρ y) := by
      rw [hTU]
      exact mem_iUnion.2 ⟨x, hxO⟩
    obtain ⟨y, hyT, hyO⟩ := mem_iUnion₂.1 hx'
    have hy : y ∈ range f := by
      rw [← hf]
      exact mem_insert_of_mem x₀ hyT
    obtain ⟨a, rfl⟩ := hy
    exact ⟨a, hyO.1, hyO.2⟩

/-- **Chain rule through an atlas chart.** If `F = F' ∘ c` near `x`, with `F'` differentiable at
`c x`, then `dF_x v = DF'_{c x} (dc_x v)`. -/
theorem weakBckwdsDev_mfderiv_eq_of_eventuallyEq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : M} (hx : x ∈ c.source)
    {F : M → EuclideanSpace ℝ (Fin n)}
    {F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF' : DifferentiableAt ℝ F' (c x)) (heq : F =ᶠ[𝓝 x] fun y => F' (c y))
    (v : TangentSpace (𝓡 n) x) :
    mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x v =
      fderiv ℝ F' (c x) (mfderiv (𝓡 n) (𝓡 n) c x v) := by
  have hcd : MDifferentiableAt (𝓡 n) (𝓡 n) c x :=
    (mdifferentiable_of_mem_atlas hc).mdifferentiableAt hx
  rw [heq.mfderiv_eq, show (fun y => F' (c y)) = F' ∘ c from rfl,
    mfderiv_comp x hF'.mdifferentiableAt hcd, mfderiv_eq_fderiv]
  rfl

/-- `C^1` convergence at a point gives convergence of the values and of the differentials. -/
theorem weakBckwdsDev_tendsto_of_cP_one {n : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k, DifferentiableAt ℝ (f k) w) (hg : DifferentiableAt ℝ g w)
    (h : MapCPConvergenceOn {w} 1 f g) (u : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k => fderiv ℝ (f k) w u) atTop (𝓝 (fderiv ℝ g w u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k0, hk0⟩ := h (ε / (‖u‖ + 1)) (by positivity)
  refine ⟨k0, fun k hk => ?_⟩
  have hb := hk0 k hk 1 le_rfl w rfl
  unfold mapDerivNorm at hb
  have hd : fderiv ℝ (fun y => f k y - g y) w = fderiv ℝ (f k) w - fderiv ℝ g w :=
    ((hf k).hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [norm_iteratedFDeriv_one, hd] at hb
  rw [dist_eq_norm, ← _root_.sub_apply]
  calc ‖(fderiv ℝ (f k) w - fderiv ℝ g w) u‖
      ≤ ‖fderiv ℝ (f k) w - fderiv ℝ g w‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε / (‖u‖ + 1) * ‖u‖ := by gcongr
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg u]

/-- `C^0` convergence at a point gives convergence of the values. -/
theorem weakBckwdsDev_tendsto_of_cP {n p : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {w : EuclideanSpace ℝ (Fin n)}
    (h : MapCPConvergenceOn {w} p f g) :
    Tendsto (fun k => f k w) atTop (𝓝 (g w)) :=
  (tendstoUniformlyOn_of_cPConvergence (h.mono_order (Nat.zero_le p))).tendsto_at rfl

/-- **`WeakBckwdsDevSmoothSubseqStatement` holds** (Arzelà–Ascoli in `C^∞` on a manifold). -/
theorem weakBckwdsDevSmoothSubseq : WeakBckwdsDevSmoothSubseqStatement.{u} := by
  intro n M _ _ _ _ _ V hV Φ hsm hbd hder
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · exact ⟨id, strictMono_id, 0, contMDiffOn_empty, fun x hx => hx.elim⟩
  obtain ⟨c, z, r, hcA, hball, hcov⟩ := weakBckwdsDev_exists_chart_ball_cover (n := n) hV hVne
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsm
  have hΨ : ∀ k, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (Φ (k + N)) V :=
    fun k => hN _ (Nat.le_add_left N k)
  have hread : ∀ k a, ∀ w ∈ Metric.closedBall (z a) (r a),
      ContDiffAt ℝ ∞ (fun w => Φ (k + N) ((c a).symm w)) w := fun k a w hw =>
    weakBckwdsDev_contDiffAt_comp_symm hV (hΨ k) (hcA a) ((hball a).1 hw)
      ((hball a).2 ⟨w, hw, rfl⟩)
  -- jet bounds on compacta of the open balls, including order zero
  have hjet : ∀ a q, ∀ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S →
      S ⊆ Metric.ball (z a) (r a) → ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ q (fun w => Φ (k + N) ((c a).symm w)) x‖ ≤ C := by
    intro a q S hS hSb
    have hSc : S ⊆ Metric.closedBall (z a) (r a) := hSb.trans Metric.ball_subset_closedBall
    rcases q with _ | q
    · obtain ⟨C1, hC1⟩ := hder (c a) (hcA a) _ (hball a).1 (isCompact_closedBall _ _)
        (hball a).2 1 le_rfl
      rcases lt_or_ge (r a) 0 with hr | hr
      · refine ⟨0, Eventually.of_forall fun k x hx => ?_⟩
        have := hSb hx
        rw [Metric.mem_ball] at this
        exact absurd (dist_nonneg.trans_lt this) (not_lt.2 hr.le)
      have hz : z a ∈ Metric.closedBall (z a) (r a) := Metric.mem_closedBall_self hr
      obtain ⟨C0, hC0⟩ := hbd _ ((hball a).2 ⟨z a, hz, rfl⟩)
      refine ⟨C0 + max C1 0 * r a, ?_⟩
      filter_upwards [(tendsto_add_atTop_nat N).eventually hC1,
        (tendsto_add_atTop_nat N).eventually hC0] with k hk1 hk0 x hx
      rw [norm_iteratedFDeriv_zero]
      have hmv := (convex_closedBall (z a) (r a)).norm_image_sub_le_of_norm_fderiv_le
        (f := fun w => Φ (k + N) ((c a).symm w))
        (fun y hy => (hread k a y hy).differentiableAt (by simp))
        (fun y hy => by
          rw [← norm_iteratedFDeriv_one]
          exact (hk1 y hy).trans (le_max_left C1 0)) hz (hSc hx)
      have hxz : ‖x - z a‖ ≤ r a := by
        rw [← dist_eq_norm]
        exact hSc hx
      calc ‖Φ (k + N) ((c a).symm x)‖
          ≤ ‖Φ (k + N) ((c a).symm (z a))‖ +
              ‖Φ (k + N) ((c a).symm x) - Φ (k + N) ((c a).symm (z a))‖ := norm_le_insert' _ _
        _ ≤ C0 + max C1 0 * r a :=
            add_le_add hk0 (hmv.trans (mul_le_mul_of_nonneg_left hxz (le_max_right _ _)))
    · obtain ⟨C, hC⟩ := hder (c a) (hcA a) S (hSc.trans (hball a).1) hS
        ((image_mono hSc).trans (hball a).2) (q + 1) (Nat.succ_pos q)
      exact ⟨C, (tendsto_add_atTop_nat N).eventually hC⟩
  obtain ⟨φ, fL, hφ, hfL⟩ := exists_countable_family_finite_order_subsequence
    (fun _ => EuclideanSpace ℝ (Fin n)) (fun _ => EuclideanSpace ℝ (Fin n))
    (fun i => Metric.ball (z (Nat.unpair i).1) (r (Nat.unpair i).1))
    (fun _ => Metric.isOpen_ball) (fun i => (Nat.unpair i).2)
    (fun i k w => Φ (k + N) ((c (Nat.unpair i).1).symm w))
    (fun i k w hw => ((hread k _ w (Metric.ball_subset_closedBall hw)).of_le
      (by exact_mod_cast le_top)).contDiffWithinAt)
    (fun i q _ S hS hSb => hjet _ q S hS hSb)
  have hL : ∀ a p : ℕ, ContDiffOn ℝ p (fL (Nat.pair a p)) (Metric.ball (z a) (r a)) ∧
      ∀ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S → S ⊆ Metric.ball (z a) (r a) →
        MapCPConvergenceOn S p (fun k w => Φ (φ k + N) ((c a).symm w))
          (fL (Nat.pair a p)) := by
    intro a p
    have := hfL (Nat.pair a p)
    simp only [Nat.unpair_pair] at this
    exact this
  have hpt : ∀ a p : ℕ, ∀ w ∈ Metric.ball (z a) (r a),
      Tendsto (fun k => Φ (φ k + N) ((c a).symm w)) atTop (𝓝 (fL (Nat.pair a p) w)) :=
    fun a p w hw => weakBckwdsDev_tendsto_of_cP ((hL a p).2 {w} isCompact_singleton
      (singleton_subset_iff.2 hw))
  let G : M → EuclideanSpace ℝ (Fin n) := fun x => limUnder atTop fun k => Φ (φ k + N) x
  have hGconv : ∀ x ∈ V, Tendsto (fun k => Φ (φ k + N) x) atTop (𝓝 (G x)) := by
    intro x hx
    obtain ⟨a, hxs, hxb⟩ := hcov x hx
    have h := hpt a 0 _ hxb
    rw [(c a).left_inv hxs] at h
    exact tendsto_nhds_limUnder ⟨_, h⟩
  have hGeq : ∀ a p : ℕ, ∀ y ∈ (c a).source ∩ c a ⁻¹' Metric.ball (z a) (r a),
      G y = fL (Nat.pair a p) (c a y) := by
    intro a p y hy
    have h := hpt a p _ hy.2
    rw [(c a).left_inv hy.1] at h
    exact tendsto_nhds_unique
      (hGconv y ((hball a).2 ⟨c a y, Metric.ball_subset_closedBall hy.2, (c a).left_inv hy.1⟩))
      h
  have hcm : ∀ a, ∀ x ∈ (c a).source, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (c a) x := fun a x hx =>
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) (hcA a)) hx
  refine ⟨fun k => φ k + N, hφ.add_const N, G, ?_, ?_⟩
  · -- smoothness of the limit
    rw [contMDiffOn_infty]
    intro m x hx
    obtain ⟨a, hxs, hxb⟩ := hcov x hx
    have hO := (c a).isOpen_inter_preimage (Metric.isOpen_ball (x := z a) (ε := r a))
    have hfm : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) m
        (fun y => fL (Nat.pair a m) (c a y)) x :=
      (contMDiffAt_iff_contDiffAt.2 ((hL a m).1.contDiffAt
        (Metric.isOpen_ball.mem_nhds hxb))).comp x
        ((hcm a x hxs).of_le (by exact_mod_cast le_top))
    refine (hfm.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hO.mem_nhds ⟨hxs, hxb⟩] with y hy
    exact hGeq a m y hy
  · -- convergence of the differentials
    intro x hx v
    obtain ⟨a, hxs, hxb⟩ := hcov x hx
    have hO := (c a).isOpen_inter_preimage (Metric.isOpen_ball (x := z a) (ε := r a))
    have hL1 := hL a 1
    have hLd : DifferentiableAt ℝ (fL (Nat.pair a 1)) (c a x) :=
      (hL1.1.contDiffAt (Metric.isOpen_ball.mem_nhds hxb)).differentiableAt (by simp)
    have hfd : ∀ k, DifferentiableAt ℝ (fun w => Φ (φ k + N) ((c a).symm w)) (c a x) :=
      fun k => (hread (φ k) a _ (Metric.ball_subset_closedBall hxb)).differentiableAt
        (by simp)
    have hrep : ∀ k, mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ (φ k + N)) x v =
        fderiv ℝ (fun w => Φ (φ k + N) ((c a).symm w)) (c a x)
          (mfderiv (𝓡 n) (𝓡 n) (c a) x v) := by
      intro k
      refine weakBckwdsDev_mfderiv_eq_of_eventuallyEq (hcA a) hxs (hfd k) ?_ v
      filter_upwards [hO.mem_nhds ⟨hxs, hxb⟩] with y hy
      rw [(c a).left_inv hy.1]
    have hGrep : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) G x v =
        fderiv ℝ (fL (Nat.pair a 1)) (c a x) (mfderiv (𝓡 n) (𝓡 n) (c a) x v) := by
      refine weakBckwdsDev_mfderiv_eq_of_eventuallyEq (hcA a) hxs hLd ?_ v
      filter_upwards [hO.mem_nhds ⟨hxs, hxb⟩] with y hy
      exact hGeq a 1 y hy
    rw [hGrep]
    refine (weakBckwdsDev_tendsto_of_cP_one hfd hLd
      (hL1.2 {c a x} isCompact_singleton (singleton_subset_iff.2 hxb)) _).congr ?_
    intro k
    exact (hrep k).symm

end RicciFlow.Bamler.Structure
