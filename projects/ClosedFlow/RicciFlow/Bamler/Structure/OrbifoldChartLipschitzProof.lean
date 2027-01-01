/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.OrbifoldChartQuotientDistSplit
import DifferentialGeometry.Geometry.Metric.LocalChartDistance

/-! # Child (Q-1) of (Fo-2): the orbifold chart is 1-Lipschitz from `d_h` near `0`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.46 (l.1144–1146), chart form
`IsOrbifoldChart4`.

`OrbifoldChartLipschitzStatement` (`OrbifoldChartQuotientDistSplit.lean`, frozen) is proved here
(`orbifoldChartLipschitz`).

*Proof.* Short `h`-paths from points near `0` stay in the chart ball `B(0, r)`
(`exists_pos_short_path_mapsTo`). Along such a `C¹` path `γ` on `[0, 1]`, the chart is locally
an isometry from `d_h` at every parameter with `γ s ≠ 0`, and `d_h(γ s₁, γ s₂)` is at most the
`h`-length of `γ|[s₁, s₂]`; a Lebesgue-number chain (`edist_le_of_locally_additive`) gives
`d(π γ a, π γ b) ≤ L_h(γ|[a, b])` on parameter intervals avoiding `γ⁻¹(0)`. If `γ` meets `0`,
split at the first and last hitting times `t₀ ≤ t₁` (where `π γ = p`), pass to the limit at
`t₀`, `t₁` by continuity of `π ∘ γ`, and add (`edist_le_of_locally_additive_off`). Taking the
infimum over paths gives `d(π x, π y) ≤ d_h(x, y)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric DifferentialGeometry
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- `ℝ⁴` with its Euclidean structure. -/
local notation "𝔼⁴" => EuclideanSpace ℝ (Fin 4)

/-! ## Generic chain lemmas -/

/-- **Chain lemma with an additive length.** If `Ψ` is locally (in the parameter `s ∈ [a, b]`)
bounded by an additive interval length `ℓ`, then `d(Ψ a, Ψ b) ≤ ℓ(a, b)` (Lebesgue number,
uniform partition). -/
theorem edist_le_of_locally_additive {Z : Type*} [PseudoEMetricSpace Z] {a b : ℝ}
    (hab : a ≤ b) (Ψ : ℝ → Z) (ℓ : ℝ → ℝ → ℝ≥0∞)
    (hadd : ∀ x y z : ℝ, x ≤ y → y ≤ z → ℓ x y + ℓ y z = ℓ x z)
    (hloc : ∀ s ∈ Icc a b, ∃ V ∈ 𝓝[Icc a b] s, ∀ s₁ ∈ V, ∀ s₂ ∈ V,
      s₁ ∈ Icc a b → s₂ ∈ Icc a b → s₁ ≤ s₂ → edist (Ψ s₁) (Ψ s₂) ≤ ℓ s₁ s₂) :
    edist (Ψ a) (Ψ b) ≤ ℓ a b := by
  choose! V hV hVc using hloc
  have hδ : ∀ s ∈ Icc a b, ∃ δ > 0, ball s δ ∩ Icc a b ⊆ V s := fun s hs =>
    Metric.mem_nhdsWithin_iff.1 (hV s hs)
  choose! δ hδpos hδV using hδ
  obtain ⟨η, hη, hcov⟩ := lebesgue_number_lemma_of_metric (s := Icc a b)
    (c := fun i : Icc a b => ball (i : ℝ) (δ i)) isCompact_Icc (fun _ => isOpen_ball)
    (fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, mem_ball_self (hδpos s hs)⟩)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / η)
  set N : ℕ := N₀ + 1 with hN_def
  have hNpos : (0 : ℝ) < N := by positivity
  have hNη : (b - a) / N < η := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hη] at hN₀
    have : (N₀ : ℝ) < N := by simp [N]
    nlinarith
  set u : ℕ → ℝ := fun k => a + (b - a) * min ((k : ℝ) / N) 1 with hu_def
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hu : Monotone u := fun i j hij => by
    simp only [u]
    gcongr
  have huI : ∀ k, u k ∈ Icc a b := fun k => by
    have h0 : 0 ≤ min ((k : ℝ) / N) 1 := le_min (by positivity) zero_le_one
    have h1 : min ((k : ℝ) / N) 1 ≤ 1 := min_le_right _ _
    constructor
    · simp only [u]; nlinarith
    · simp only [u]; nlinarith
  have hu0 : u 0 = a := by simp [u]
  have huN : u N = b := by simp [u]
  have hstep : ∀ k, edist (Ψ (u k)) (Ψ (u (k + 1))) ≤ ℓ (u k) (u (k + 1)) := by
    intro k
    obtain ⟨i, hi⟩ := hcov (u k) (huI k)
    have hle : u k ≤ u (k + 1) := hu (Nat.le_succ k)
    have hmin : min (((k + 1 : ℕ) : ℝ) / N) 1 ≤ min ((k : ℝ) / N) 1 + 1 / N := by
      rw [← min_add_add_right]
      refine min_le_min (le_of_eq ?_) (by linarith [one_div_pos.2 hNpos])
      push_cast
      rw [add_div]
    have hle2 : u (k + 1) ≤ u k + (b - a) / N := by
      simp only [u]
      have := mul_le_mul_of_nonneg_left hmin hba
      rw [mul_add, mul_one_div] at this
      linarith
    have hk1 : u (k + 1) ∈ ball (u k) η := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have h1 : u k ∈ V i := hδV i i.2 ⟨hi (mem_ball_self hη), huI k⟩
    have h2 : u (k + 1) ∈ V i := hδV i i.2 ⟨hi hk1, huI (k + 1)⟩
    exact hVc i i.2 _ h1 _ h2 (huI k) (huI (k + 1)) hle
  have hsum : ∀ m, ∑ k ∈ Finset.range m, ℓ (u k) (u (k + 1)) ≤ ℓ (u 0) (u m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← hadd (u 0) (u m) (u (m + 1)) (hu (Nat.zero_le m))
        (hu (Nat.le_succ m))]
      gcongr
  calc edist (Ψ a) (Ψ b) = edist (Ψ (u 0)) (Ψ (u N)) := by rw [hu0, huN]
    _ ≤ ∑ k ∈ Finset.range N, edist (Ψ (u k)) (Ψ (u (k + 1))) :=
        edist_le_range_sum_edist (fun k => Ψ (u k)) N
    _ ≤ ∑ k ∈ Finset.range N, ℓ (u k) (u (k + 1)) := Finset.sum_le_sum fun k _ => hstep k
    _ ≤ ℓ (u 0) (u N) := hsum N
    _ = ℓ a b := by rw [hu0, huN]

/-- An additive interval length is monotone under enlarging the interval on the right. -/
theorem additive_length_le_right {ℓ : ℝ → ℝ → ℝ≥0∞}
    (hadd : ∀ x y z : ℝ, x ≤ y → y ≤ z → ℓ x y + ℓ y z = ℓ x z) {x y z : ℝ} (hxy : x ≤ y)
    (hyz : y ≤ z) : ℓ x y ≤ ℓ x z := by
  rw [← hadd x y z hxy hyz]
  exact le_self_add

/-- An additive interval length is monotone under enlarging the interval on the left. -/
theorem additive_length_le_left {ℓ : ℝ → ℝ → ℝ≥0∞}
    (hadd : ∀ x y z : ℝ, x ≤ y → y ≤ z → ℓ x y + ℓ y z = ℓ x z) {x y z : ℝ} (hxy : x ≤ y)
    (hyz : y ≤ z) : ℓ y z ≤ ℓ x z := by
  rw [← hadd x y z hxy hyz]
  exact le_add_self

/-- **Chain lemma off a closed set where `Ψ` is constant.** If `Ψ` is continuous on `[a, b]`,
constant (`= q`) on a closed set `K`, and locally bounded by an additive length `ℓ` at every
parameter outside `K`, then `d(Ψ a, Ψ b) ≤ ℓ(a, b)`: split at the first and last parameters in
`K`, and pass to the limit there. -/
theorem edist_le_of_locally_additive_off {Z : Type*} [PseudoEMetricSpace Z] {a b : ℝ}
    (hab : a ≤ b) (Ψ : ℝ → Z) (hΨ : ContinuousOn Ψ (Icc a b)) (ℓ : ℝ → ℝ → ℝ≥0∞)
    (hadd : ∀ x y z : ℝ, x ≤ y → y ≤ z → ℓ x y + ℓ y z = ℓ x z) (K : Set ℝ) (hK : IsClosed K)
    (q : Z) (hKq : ∀ t ∈ K, Ψ t = q)
    (hloc : ∀ s ∈ Icc a b, s ∉ K → ∃ V ∈ 𝓝[Icc a b] s, ∀ s₁ ∈ V, ∀ s₂ ∈ V,
      s₁ ∈ Icc a b → s₂ ∈ Icc a b → s₁ ≤ s₂ → edist (Ψ s₁) (Ψ s₂) ≤ ℓ s₁ s₂) :
    edist (Ψ a) (Ψ b) ≤ ℓ a b := by
  -- the chain lemma on a subinterval `[c, d] ⊆ [a, b]` missing `K`
  have hsub : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → (∀ t ∈ Icc c d, t ∉ K) →
      edist (Ψ c) (Ψ d) ≤ ℓ c d := by
    intro c d hac hcd hdb hcK
    refine edist_le_of_locally_additive hcd Ψ ℓ hadd fun s hs => ?_
    have hsI : s ∈ Icc a b := ⟨hac.trans hs.1, hs.2.trans hdb⟩
    obtain ⟨V, hV, hVc⟩ := hloc s hsI (hcK s hs)
    refine ⟨V, nhdsWithin_mono _ (Icc_subset_Icc hac hdb) hV, fun s₁ h₁ s₂ h₂ h₁I h₂I h12 => ?_⟩
    exact hVc s₁ h₁ s₂ h₂ ⟨hac.trans h₁I.1, h₁I.2.trans hdb⟩ ⟨hac.trans h₂I.1, h₂I.2.trans hdb⟩
      h12
  by_cases hne : (Icc a b ∩ K).Nonempty
  swap
  · exact hsub a b le_rfl hab le_rfl fun t ht htK => hne ⟨t, ht, htK⟩
  have hC : IsCompact (Icc a b ∩ K) := isCompact_Icc.inter_right hK
  set t₀ := sInf (Icc a b ∩ K) with ht₀_def
  set t₁ := sSup (Icc a b ∩ K) with ht₁_def
  have ht₀ : t₀ ∈ Icc a b ∩ K := hC.sInf_mem hne
  have ht₁ : t₁ ∈ Icc a b ∩ K := hC.sSup_mem hne
  have hbdd : BddBelow (Icc a b ∩ K) := hC.bddBelow
  have hbdd' : BddAbove (Icc a b ∩ K) := hC.bddAbove
  have h01 : t₀ ≤ t₁ := csInf_le_csSup hne hbdd hbdd'
  -- left piece
  have hleft : edist (Ψ a) (Ψ t₀) ≤ ℓ a t₀ := by
    rcases eq_or_lt_of_le ht₀.1.1 with h | h
    · rw [← h, edist_self]; exact bot_le
    have hf : ContinuousOn (fun t => edist (Ψ a) (Ψ t)) (Icc a t₀) :=
      (continuous_const.edist continuous_id).comp_continuousOn
        (hΨ.mono (Icc_subset_Icc le_rfl ht₀.1.2))
    have hcl : IsClosed (Icc a t₀ ∩ (fun t => edist (Ψ a) (Ψ t)) ⁻¹' Iic (ℓ a t₀)) :=
      hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hIco : Ico a t₀ ⊆ Icc a t₀ ∩ (fun t => edist (Ψ a) (Ψ t)) ⁻¹' Iic (ℓ a t₀) := by
      intro t ht
      refine ⟨Ico_subset_Icc_self ht, ?_⟩
      have htb : t ≤ b := ht.2.le.trans ht₀.1.2
      have hnot : ∀ s ∈ Icc a t, s ∉ K := fun s hs hsK =>
        absurd (csInf_le hbdd ⟨⟨hs.1, hs.2.trans htb⟩, hsK⟩) (not_le.2 (hs.2.trans_lt ht.2))
      exact (hsub a t le_rfl ht.1 htb hnot).trans
        (additive_length_le_right hadd ht.1 ht.2.le)
    have hmem : t₀ ∈ closure (Ico a t₀) := by
      rw [closure_Ico h.ne]; exact right_mem_Icc.2 h.le
    exact (hcl.closure_subset_iff.2 hIco hmem).2
  -- right piece
  have hright : edist (Ψ t₁) (Ψ b) ≤ ℓ t₁ b := by
    rcases eq_or_lt_of_le ht₁.1.2 with h | h
    · rw [h, edist_self]; exact bot_le
    have hf : ContinuousOn (fun t => edist (Ψ t) (Ψ b)) (Icc t₁ b) :=
      (continuous_id.edist continuous_const).comp_continuousOn
        (hΨ.mono (Icc_subset_Icc ht₁.1.1 le_rfl))
    have hcl : IsClosed (Icc t₁ b ∩ (fun t => edist (Ψ t) (Ψ b)) ⁻¹' Iic (ℓ t₁ b)) :=
      hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hIoc : Ioc t₁ b ⊆ Icc t₁ b ∩ (fun t => edist (Ψ t) (Ψ b)) ⁻¹' Iic (ℓ t₁ b) := by
      intro t ht
      refine ⟨Ioc_subset_Icc_self ht, ?_⟩
      have hat : a ≤ t := ht₁.1.1.trans ht.1.le
      have hnot : ∀ s ∈ Icc t b, s ∉ K := fun s hs hsK =>
        absurd (le_csSup hbdd' ⟨⟨hat.trans hs.1, hs.2⟩, hsK⟩) (not_le.2 (ht.1.trans_le hs.1))
      exact (hsub t b hat ht.2 le_rfl hnot).trans
        (additive_length_le_left hadd ht.1.le ht.2)
    have hmem : t₁ ∈ closure (Ioc t₁ b) := by
      rw [closure_Ioc h.ne]; exact left_mem_Icc.2 h.le
    exact (hcl.closure_subset_iff.2 hIoc hmem).2
  have hq : Ψ t₀ = Ψ t₁ := by rw [hKq t₀ ht₀.2, hKq t₁ ht₁.2]
  calc edist (Ψ a) (Ψ b) ≤ edist (Ψ a) (Ψ t₀) + edist (Ψ t₀) (Ψ b) := edist_triangle _ _ _
    _ = edist (Ψ a) (Ψ t₀) + edist (Ψ t₁) (Ψ b) := by rw [hq]
    _ ≤ ℓ a t₀ + ℓ t₁ b := add_le_add hleft hright
    _ ≤ ℓ a t₀ + (ℓ t₀ t₁ + ℓ t₁ b) := by gcongr; exact le_add_self
    _ = ℓ a b := by
        rw [hadd t₀ t₁ b h01 ht₁.1.2, hadd a t₀ b ht₀.1.1 (h01.trans ht₁.1.2)]

/-! ## (Q-1) proved -/

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
open Bundle Manifold in
/-- **(Q-1) proved: the orbifold chart is 1-Lipschitz from `d_h` near `0`.** Short `h`-paths
from points near `0` stay in the chart ball; along them the chart is locally an isometry away
from `γ⁻¹(0)`, and the chain lemma off the hitting set (`edist_le_of_locally_additive_off`)
bounds `d(π x, π y)` by the `h`-length. -/
theorem orbifoldChartLipschitz : OrbifoldChartLipschitzStatement := by
  intro X _ p Γ h r f hch
  obtain ⟨hr, -, hcont, -, hf0, -, hloc⟩ := hch
  let : RiemannianBundle (TangentSpace (𝓡 4) : 𝔼⁴ → Type _) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle 𝔼⁴ (TangentSpace (𝓡 4) : 𝔼⁴ → Type _) :=
    ⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩
  obtain ⟨δ, hδ, hpath⟩ :=
    Geometry.Metric.exists_pos_short_path_mapsTo h 0 (ball 0 r) (ball_mem_nhds 0 hr)
  have hδ2 : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 :=
    ENNReal.half_pos (ENNReal.coe_ne_zero.2 hδ.ne')
  have hev : ∀ᶠ y in 𝓝 (0 : 𝔼⁴), riemannianEDistOf h 0 y < (δ : ℝ≥0∞) / 2 :=
    eventually_riemannianEDist_lt (𝓡 4) (0 : 𝔼⁴) hδ2
  obtain ⟨r₂, hr₂, hsub⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨r₂, hr₂, fun x hx y hy => ?_⟩
  have hx' : riemannianEDistOf h 0 x < (δ : ℝ≥0∞) / 2 := hsub hx
  have hy' : riemannianEDistOf h 0 y < (δ : ℝ≥0∞) / 2 := hsub hy
  have hxy : riemannianEDistOf h x y < δ := by
    calc riemannianEDistOf h x y ≤ riemannianEDistOf h x 0 + riemannianEDistOf h 0 y :=
          riemannianEDistOf_triangle h x 0 y
      _ < (δ : ℝ≥0∞) / 2 + (δ : ℝ≥0∞) / 2 := by
          rw [riemannianEDistOf_comm h x 0]
          exact ENNReal.add_lt_add hx' hy'
      _ = δ := ENNReal.add_halves _
  -- the chain bound along a short path
  have key : ∀ L : ℝ≥0∞, riemannianEDistOf h x y < L → L ≤ δ → edist (f x) (f y) < L := by
    intro L hL hLδ
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
      exists_lt_of_riemannianEDist_lt (I := 𝓡 4) (x := x) (y := y) (r := L) hL
    have hmaps : MapsTo γ (Icc 0 1) (ball 0 r) := by
      refine hpath γ hγ ?_ (lt_of_lt_of_le hlen hLδ)
      rw [hγ0]
      exact lt_of_lt_of_le hx' ENNReal.half_le_self
    have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
    have hΨ : ContinuousOn (f ∘ γ) (Icc 0 1) := hcont.comp hγc hmaps
    have hK : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' {0}) :=
      hγc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hchain : edist ((f ∘ γ) 0) ((f ∘ γ) 1) ≤ pathELength (𝓡 4) γ 0 1 := by
      refine edist_le_of_locally_additive_off zero_le_one (f ∘ γ) hΨ (pathELength (𝓡 4) γ)
        (fun a b c hab hbc => pathELength_add hab hbc) _ hK p
        (fun t ht => by
          simp only [Function.comp_apply, show γ t = 0 from ht.2, hf0]) fun s hs hsK => ?_
      have hne : γ s ≠ 0 := fun h0 => hsK ⟨hs, h0⟩
      obtain ⟨U, hU, hUc⟩ := hloc (γ s) (hmaps hs) hne
      refine ⟨γ ⁻¹' U, (hγc s hs).preimage_mem_nhdsWithin hU,
        fun s₁ h₁ s₂ h₂ h₁I h₂I h12 => ?_⟩
      simp only [Function.comp_apply]
      rw [hUc _ h₁ _ h₂]
      exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc h₁I.1 h₂I.2)) rfl rfl h12
    simp only [Function.comp_apply, hγ0, hγ1] at hchain
    exact lt_of_le_of_lt hchain hlen
  have hle : edist (f x) (f y) ≤ riemannianEDistOf h x y := by
    refine le_of_forall_gt fun c hc => ?_
    exact lt_of_lt_of_le (key (min c δ) (lt_min hc hxy) (min_le_right _ _)) (min_le_left _ _)
  rw [edist_dist] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal (riemannianEDistOf_ne_top h x y)).1 hle

end RicciFlow.Bamler.Structure
