/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonDoubling
import RicciFlow.Geometry.Metric.LocalBallComparison

/-!
# Distance distortion and a packing cover along a Ricci flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
Lemma 9.19(b) (`Lem_HK_regular_weak`, TeX l.5285–5291): "using standard volume comparison and
distance distortion estimates, we can find points `x'_1, …, x'_N` with … `N ≤ C₂(n)`" covering the
annulus `P(x; .49 + c₂, -T) ∖ P(x; .49, -T)` by small balls. Blueprint bp919, node P1 (and the
distortion node D1 in the form needed by P1 and by the final step BB5).

The setting is a smooth Ricci flow `g` on a manifold `M` without boundary (the chart flow of a
regular chart), with `|Rm| ≤ r⁻²` on `[t₁, t₂] × B_{g_{t₂}}(p, r)` only; `M` need not be
complete, and the curvature is not controlled outside this parabolic neighbourhood.

## Main results

- `riemannianBallOf_subset_of_curvDerivNorm_le` (**distance distortion**): if `|Rm| ≤ K` on
  `[t₁, t₂] × B_{g_s}(z, R)`, then `B_{g_t}(z, R / √Q) ⊆ B_{g_s}(z, R)` for all `s, t ∈ [t₁, t₂]`,
  `Q = exp(2 n² K (t₂ - t₁))`. Both directions of time are allowed; no completeness is needed
  (first exit of near-minimizing paths, `riemannianEDistOf_ball_subset_of_local_quad_centered`,
  and the pointwise metric comparison T1 `metric_inner_le_of_curvDerivNorm_le` of CP-G2b).
- `exists_finset_cover_of_forall_card_le` (private helper): a bound on the size of `δ`-separated
  subsets gives a cover by boundedly many `δ`-balls (a maximal separated subset).
- `card_le_of_forall_ofReal_le_riemannianEDistOf` (**packing**): in one metric, a
  `δ`-separated subset of a set of diameter `< D` has at most
  `2ⁿ exp((n - 1)(D + δ/2)/ρ) ((D + δ/2)/(δ/2))ⁿ` points, if the closed balls of radius
  `D + δ/2` around its points are compact and `|Rm| ≤ ρ⁻²` on them (local Bishop–Gromov,
  `volume_mul_pow_le_of_local_ricci_lower_bound`, applied at the point of least ball volume).
- `exists_finset_cover_of_curvDerivNorm_le` (**node P1**): if `2 n² r⁻² (t₂ - t₁) ≤ 1`, the
  closure of `B_{g_{t₂}}(p, r)` is compact and `|Rm| ≤ r⁻²` on `[t₁, t₂] × B_{g_{t₂}}(p, r)`, then
  at every time `t ∈ [t₁, t₂]` every subset of `B_{g_{t₂}}(p, r/32)` is covered by at most
  `(30/c)ⁿ` balls `B_{g_t}(z, c r / 16)`, `0 < c ≤ 1`, centred in the subset. The count does not
  depend on the flow, the scale or the time. The radii `r/32` and `c r/16` are those of the use
  in Lemma 9.19(b) (cutoff scale `ρ = r/16`, annulus `[ρ/4, ρ/2)`, Claim 9.19.1 radius `c₁ ρ`).
-/

noncomputable section

open Bundle Function Manifold Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure

section Distortion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Distance distortion on a parabolic neighbourhood.** Along a smooth Ricci flow on `[t₁, t₂]`
with `|Rm| ≤ K` on `[t₁, t₂] × B_{g_s}(z, R)`, for all `s, t ∈ [t₁, t₂]`,
`B_{g_t}(z, R / √Q) ⊆ B_{g_s}(z, R)` with `Q = exp(2 n² K (t₂ - t₁))`. -/
theorem riemannianBallOf_subset_of_curvDerivNorm_le (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (hJ : Icc t₁ t₂ ⊆ J) {s t : ℝ} (hs : s ∈ Icc t₁ t₂) (ht : t ∈ Icc t₁ t₂) (z : M)
    {R K : ℝ}
    (hRm : ∀ y ∈ riemannianBallOf (g s) z R, ∀ σ ∈ Icc t₁ t₂,
      CheegerGromovCompactness.curvDerivNorm 0 (g σ) y ≤ K) :
    riemannianBallOf (g t) z
        (R / Real.sqrt (Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * K) * (t₂ - t₁)))) ⊆
      riemannianBallOf (g s) z R := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  exact riemannianEDistOf_ball_subset_of_local_quad_centered (g s) (g t) z (Real.exp_pos _)
    fun q hq v => metric_inner_le_of_curvDerivNorm_le g hg h12 hJ (fun σ hσ => hRm q hq σ hσ)
      hs ht v

/-- If `2 n² K (t₂ - t₁) ≤ 1` then `√(exp(2 n² K (t₂ - t₁))) ≤ 2`. -/
private theorem sqrt_exp_le_two {x : ℝ} (hx : x ≤ 1) : Real.sqrt (Real.exp x) ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  calc Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.2 hx
    _ ≤ 2 ^ 2 := by
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith

/-- **Distance distortion with a factor `2`.** Under the hypotheses of
`riemannianBallOf_subset_of_curvDerivNorm_le` with `2 n² K (t₂ - t₁) ≤ 1`,
`B_{g_t}(z, R/2) ⊆ B_{g_s}(z, R)`. -/
theorem riemannianBallOf_half_subset_of_curvDerivNorm_le (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (hJ : Icc t₁ t₂ ⊆ J) {s t : ℝ} (hs : s ∈ Icc t₁ t₂) (ht : t ∈ Icc t₁ t₂) (z : M)
    {R K : ℝ} (hR : 0 ≤ R)
    (hQ : 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * K) * (t₂ - t₁) ≤ 1)
    (hRm : ∀ y ∈ riemannianBallOf (g s) z R, ∀ σ ∈ Icc t₁ t₂,
      CheegerGromovCompactness.curvDerivNorm 0 (g σ) y ≤ K) :
    riemannianBallOf (g t) z (R / 2) ⊆ riemannianBallOf (g s) z R :=
  (riemannianBallOf_mono _ _ (div_le_div_of_nonneg_left hR
    (Real.sqrt_pos.2 (Real.exp_pos _)) (sqrt_exp_le_two hQ))).trans
    (riemannianBallOf_subset_of_curvDerivNorm_le g hg h12 hJ hs ht z hRm)

end Distortion

section Cover

/-- **A cover from a maximal separated subset.** Let `d` be symmetric with `d a a < δ`, and
suppose every `δ`-separated finite subset of `A` has at most `N` points. Then some finite
`S ⊆ A` with at most `N` points has every point of `A` at `d`-distance `< δ` from `S`. -/
private theorem exists_finset_cover_of_forall_card_le {X : Type*} (d : X → X → ℝ≥0∞)
    (hd : ∀ a b, d a b = d b a) {A : Set X} {δ : ℝ≥0∞} (hδ : ∀ a, d a a < δ) {N : ℕ}
    (hN : ∀ S : Finset X, ↑S ⊆ A → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ d a b) → S.card ≤ N) :
    ∃ S : Finset X, ↑S ⊆ A ∧ S.card ≤ N ∧ ∀ a ∈ A, ∃ z ∈ S, d z a < δ := by
  classical
  set P : ℕ → Prop := fun k => ∃ S : Finset X, (↑S ⊆ A ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ d a b) ∧ S.card = k with hP
  have h0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨S, ⟨hSA, hSsep⟩, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨S, hSA, hcard ▸ hN S hSA hSsep, fun a ha => ?_⟩
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have haS : a ∉ S := fun h => absurd (hcon a h) (not_le.2 (hδ a))
  have hsep : ∀ x ∈ insert a S, ∀ y ∈ insert a S, x ≠ y → δ ≤ d x y := by
    intro x hx y hy hxy
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · rw [hd]
      exact hcon y hy
    · exact hcon x hx
    · exact hSsep x hx y hy hxy
  have hsub : (↑(insert a S) : Set X) ⊆ A := by
    rw [Finset.coe_insert]
    exact insert_subset ha hSA
  have hle := hN _ hsub hsep
  have hk : Nat.findGreatest P N + 1 ≤ Nat.findGreatest P N := by
    refine Nat.le_findGreatest (by rw [← hcard, ← Finset.card_insert_of_notMem haS]; exact hle)
      ⟨insert a S, ⟨hsub, hsep⟩, by rw [Finset.card_insert_of_notMem haS, hcard]⟩
  omega

end Cover

section Packing

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **Packing by Bishop–Gromov.** Let `S` be a finite `δ`-separated subset of a set `A` of
`g`-diameter `< D`, and suppose that around every point of `A` the closed ball of radius
`R = D + δ/2` is compact and `|Rm| ≤ ρ⁻²` on the open ball. Then
`#S ≤ 2ⁿ exp((n - 1) R / ρ) (R / (δ/2))ⁿ`. -/
theorem card_le_of_forall_ofReal_le_riemannianEDistOf (g : SmoothRiemannianMetric I M)
    {A : Set M} {δ D ρ : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, riemannianEDistOf g a b < ENNReal.ofReal D)
    (hcpt : ∀ z ∈ A, IsCompact (riemannianClosedBallOf g z (D + δ / 2)))
    (hRm : ∀ z ∈ A, ∀ y ∈ riemannianBallOf g z (D + δ / 2),
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (ρ ^ 2)⁻¹)
    (S : Finset M) (hSA : ↑S ⊆ A)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ENNReal.ofReal δ ≤ riemannianEDistOf g a b) :
    (S.card : ℝ) ≤ 2 ^ Module.finrank ℝ E *
      Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (D + δ / 2) / ρ) *
        ((D + δ / 2) / (δ / 2)) ^ Module.finrank ℝ E := by
  classical
  set n := Module.finrank ℝ E with hn
  set R := D + δ / 2 with hR
  have hK0 : 0 ≤ 2 ^ n * Real.exp (((n - 1 : ℕ) : ℝ) * R / ρ) * (R / (δ / 2)) ^ n := by
    rw [hR]
    positivity
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · rw [hS0, Finset.card_empty, Nat.cast_zero]
    exact hK0
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  set μ := riemannianVolumeMeasure I M g with hμ
  have hpos : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have hfin : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hcont : ∀ z : M, Continuous fun y => riemannianEDistOf g z y := fun z =>
    continuous_riemannianEDistOf g z
  have hopen : ∀ z : M, ∀ ε : ℝ, IsOpen (riemannianBallOf g z ε) := fun z ε =>
    isOpen_lt (hcont z) continuous_const
  -- the point of least ball volume
  obtain ⟨z₀, hz₀S, hz₀min⟩ := S.exists_min_image (fun z => μ (riemannianBallOf g z (δ / 2))) hSne
  have hz₀A : z₀ ∈ A := hSA hz₀S
  have hRpos : 0 < R := by positivity
  set m := μ (riemannianBallOf g z₀ (δ / 2)) with hm
  have hm0 : m ≠ 0 := by
    refine (IsOpen.measure_pos μ (hopen z₀ _) ⟨z₀, ?_⟩).ne'
    change riemannianEDistOf g z₀ z₀ < ENNReal.ofReal (δ / 2)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.2 (by positivity)
  have hBR : riemannianBallOf g z₀ R ⊆ riemannianClosedBallOf g z₀ R := fun _ hy =>
    le_of_lt (show riemannianEDistOf g z₀ _ < ENNReal.ofReal R from hy)
  have hmtop : m ≠ ⊤ := by
    refine (lt_of_le_of_lt (measure_mono ((riemannianBallOf_mono g z₀
      (show δ / 2 ≤ R by rw [hR]; linarith)).trans hBR)) ?_).ne
    exact (hcpt z₀ hz₀A).measure_lt_top
  -- disjoint small balls inside the big ball
  have hdisj : (S : Set M).PairwiseDisjoint fun z => riemannianBallOf g z (δ / 2) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun y hya hyb => ?_
    have hy1 : riemannianEDistOf g a y < ENNReal.ofReal (δ / 2) := hya
    have hy2 : riemannianEDistOf g b y < ENNReal.ofReal (δ / 2) := hyb
    have h := hS a ha b hb hab
    have htri : riemannianEDistOf g a b < ENNReal.ofReal δ :=
      calc riemannianEDistOf g a b ≤ riemannianEDistOf g a y + riemannianEDistOf g y b :=
            riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
            rw [riemannianEDistOf_comm g y b]
            exact ENNReal.add_lt_add hy1 hy2
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    exact absurd h (not_le.2 htri)
  have hunion : (⋃ z ∈ S, riemannianBallOf g z (δ / 2)) ⊆ riemannianBallOf g z₀ R := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨z, hzS, hyz⟩ := hy
    have hyz' : riemannianEDistOf g z y < ENNReal.ofReal (δ / 2) := hyz
    change riemannianEDistOf g z₀ y < ENNReal.ofReal R
    calc riemannianEDistOf g z₀ y ≤ riemannianEDistOf g z₀ z + riemannianEDistOf g z y :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal D + ENNReal.ofReal (δ / 2) :=
          ENNReal.add_lt_add (hdiam z₀ hz₀A z (hSA hzS)) hyz'
      _ = ENNReal.ofReal R := by
          rw [← ENNReal.ofReal_add hD (by positivity)]
  have hsum : (S.card : ℝ≥0∞) * m ≤ μ (riemannianBallOf g z₀ R) := by
    calc (S.card : ℝ≥0∞) * m = ∑ _z ∈ S, m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ S, μ (riemannianBallOf g z (δ / 2)) := Finset.sum_le_sum fun z hz => hz₀min z hz
      _ = μ (⋃ z ∈ S, riemannianBallOf g z (δ / 2)) :=
          (measure_biUnion_finset hdisj fun z _ => (hopen z _).measurableSet).symm
      _ ≤ μ (riemannianBallOf g z₀ R) := measure_mono hunion
  -- Bishop–Gromov at `z₀`
  have hBG := VolumeComparison.volume_mul_pow_le_of_local_ricci_lower_bound g z₀
    (q := 1 / ρ) (r := δ / 2) (R := R) (by positivity) (by positivity)
    (by rw [hR]; linarith) (hcpt z₀ hz₀A)
    (fun y hy v => ricciTensor_lower_of_curvDerivNorm_le g y (hRm z₀ hz₀A y hy) v)
  change μ (riemannianBallOf g z₀ R) * ENNReal.ofReal ((δ / 2) ^ n) ≤
    ENNReal.ofReal (2 ^ n * Real.exp (1 / ρ * ((n - 1 : ℕ) : ℝ) * R) * R ^ n) * m at hBG
  have hkey : (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ n) * m ≤
      ENNReal.ofReal (2 ^ n * Real.exp (1 / ρ * ((n - 1 : ℕ) : ℝ) * R) * R ^ n) * m := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 2) ^ n) * m =
          (S.card : ℝ≥0∞) * m * ENNReal.ofReal ((δ / 2) ^ n) := by ring
      _ ≤ μ (riemannianBallOf g z₀ R) * ENNReal.ofReal ((δ / 2) ^ n) := by gcongr
      _ ≤ _ := hBG
  have hkey' := (ENNReal.mul_le_mul_iff_left hm0 hmtop).1 hkey
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hkey'
  have hδn : 0 < (δ / 2) ^ n := by positivity
  rw [div_pow, mul_div_assoc', le_div_iff₀ hδn]
  calc (S.card : ℝ) * (δ / 2) ^ n ≤ 2 ^ n * Real.exp (1 / ρ * ((n - 1 : ℕ) : ℝ) * R) * R ^ n :=
        hkey'
    _ = 2 ^ n * Real.exp (((n - 1 : ℕ) : ℝ) * R / ρ) * R ^ n := by
        congr 3
        ring

/-- **The packing cover (node P1).** Along a smooth Ricci flow on `[t₁, t₂]` with
`2 n² r⁻² (t₂ - t₁) ≤ 1`, the closure of `B_{g_{t₂}}(p, r)` compact and `|Rm| ≤ r⁻²` on
`[t₁, t₂] × B_{g_{t₂}}(p, r)`, at every time `t ∈ [t₁, t₂]` every subset `A` of
`B_{g_{t₂}}(p, r/32)` is covered by the balls `B_{g_t}(z, c r/16)`, `0 < c ≤ 1`, around at most
`(30/c)ⁿ` points `z ∈ A`. -/
theorem exists_finset_cover_of_curvDerivNorm_le (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (hJ : Icc t₁ t₂ ⊆ J) (p : M) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hc1 : c ≤ 1)
    (hQ : 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * (r ^ 2)⁻¹) * (t₂ - t₁) ≤ 1)
    (hcpt : IsCompact (closure (riemannianBallOf (g t₂) p r)))
    (hRm : ∀ σ ∈ Icc t₁ t₂, ∀ y ∈ riemannianBallOf (g t₂) p r,
      CheegerGromovCompactness.curvDerivNorm 0 (g σ) y ≤ (r ^ 2)⁻¹)
    {t : ℝ} (ht : t ∈ Icc t₁ t₂) {A : Set M} (hA : A ⊆ riemannianBallOf (g t₂) p (r / 32)) :
    ∃ S : Finset M, ↑S ⊆ A ∧ (S.card : ℝ) ≤ (30 / c) ^ Module.finrank ℝ E ∧
      ∀ a ∈ A, ∃ z ∈ S, riemannianEDistOf (g t) z a < ENNReal.ofReal (c * r / 16) := by
  classical
  set n := Module.finrank ℝ E with hn
  have h2 : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 h12.le
  -- balls of `g_{t₂}` around points of `B_{g_{t₂}}(p, r/32)` of radius `≤ r/2` lie in `B(p, r)`
  have hin : ∀ z ∈ riemannianBallOf (g t₂) p (r / 32), ∀ R', R' ≤ r / 2 →
      riemannianBallOf (g t₂) z R' ⊆ riemannianBallOf (g t₂) p r := by
    intro z hz R' hR' y hy
    have hz' : riemannianEDistOf (g t₂) p z < ENNReal.ofReal (r / 32) := hz
    have hy' : riemannianEDistOf (g t₂) z y < ENNReal.ofReal R' := hy
    change riemannianEDistOf (g t₂) p y < ENNReal.ofReal r
    calc riemannianEDistOf (g t₂) p y
        ≤ riemannianEDistOf (g t₂) p z + riemannianEDistOf (g t₂) z y :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (r / 32) + ENNReal.ofReal (r / 2) :=
          ENNReal.add_lt_add hz' (hy'.trans_le (ENNReal.ofReal_le_ofReal hR'))
      _ = ENNReal.ofReal (r / 32 + r / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
  -- time-`t` balls of radius `R'/2` around such points lie in `B_{g_{t₂}}(p, r)`
  have hint : ∀ z ∈ riemannianBallOf (g t₂) p (r / 32), ∀ R', 0 ≤ R' → R' ≤ r / 2 →
      riemannianBallOf (g t) z (R' / 2) ⊆ riemannianBallOf (g t₂) p r := by
    intro z hz R' hR'0 hR'
    exact (riemannianBallOf_half_subset_of_curvDerivNorm_le g hg h12 hJ h2 ht z hR'0 hQ
      fun y hy σ hσ => hRm σ hσ y (hin z hz R' hR' hy)).trans (hin z hz R' hR')
  -- the `g_t`-diameter of `A` is `< r/8`
  have hdiam : ∀ a ∈ A, ∀ b ∈ A, riemannianEDistOf (g t) a b < ENNReal.ofReal (r / 8) := by
    intro a ha b hb
    have hab : riemannianEDistOf (g t₂) a b < ENNReal.ofReal (r / 16) := by
      have ha' : riemannianEDistOf (g t₂) p a < ENNReal.ofReal (r / 32) := hA ha
      have hb' : riemannianEDistOf (g t₂) p b < ENNReal.ofReal (r / 32) := hA hb
      calc riemannianEDistOf (g t₂) a b ≤ riemannianEDistOf (g t₂) a p +
            riemannianEDistOf (g t₂) p b := riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (r / 32) + ENNReal.ofReal (r / 32) := by
            rw [riemannianEDistOf_comm (g t₂) a p]
            exact ENNReal.add_lt_add ha' hb'
        _ = ENNReal.ofReal (r / 16) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    have hsub := riemannianBallOf_half_subset_of_curvDerivNorm_le g hg h12 hJ ht h2 a
      (R := r / 8) (by positivity) hQ fun y hy σ hσ =>
        hRm σ hσ y (hint a (hA ha) (r / 4) (by positivity) (by linarith)
          (by rwa [show r / 4 / 2 = r / 8 by ring]))
    exact hsub (show riemannianEDistOf (g t₂) a b < ENNReal.ofReal (r / 8 / 2) by
      rwa [show r / 8 / 2 = r / 16 by ring])
  -- compact closed balls and the curvature bound at time `t`
  set δ := c * r / 16 with hδ
  have hδ0 : 0 < δ := by positivity
  have hRle : r / 8 + δ / 2 < r / 4 := by
    rw [hδ]
    nlinarith
  have hcl : ∀ z ∈ A, riemannianClosedBallOf (g t) z (r / 8 + δ / 2) ⊆
      riemannianBallOf (g t₂) p r := by
    intro z hz y hy
    refine hint z (hA hz) (r / 2) (by positivity) le_rfl ?_
    have hy' : riemannianEDistOf (g t) z y ≤ ENNReal.ofReal (r / 8 + δ / 2) := hy
    change riemannianEDistOf (g t) z y < ENNReal.ofReal (r / 2 / 2)
    exact hy'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have hcptA : ∀ z ∈ A, IsCompact (riemannianClosedBallOf (g t) z (r / 8 + δ / 2)) := by
    intro z hz
    have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    exact hcpt.of_isClosed_subset
      (isClosed_le (continuous_riemannianEDistOf (g t) z) continuous_const)
      ((hcl z hz).trans subset_closure)
  have hRmA : ∀ z ∈ A, ∀ y ∈ riemannianBallOf (g t) z (r / 8 + δ / 2),
      CheegerGromovCompactness.curvDerivNorm 0 (g t) y ≤ (r ^ 2)⁻¹ := fun z hz y hy =>
    hRm t ht y (hcl z hz (le_of_lt (show riemannianEDistOf (g t) z y <
      ENNReal.ofReal (r / 8 + δ / 2) from hy)))
  -- the packing bound and the bound `(30/c)ⁿ`
  have hpack : ∀ S : Finset M, ↑S ⊆ A →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ENNReal.ofReal δ ≤ riemannianEDistOf (g t) a b) →
        (S.card : ℝ) ≤ (30 / c) ^ n := by
    intro S hSA hS
    refine (card_le_of_forall_ofReal_le_riemannianEDistOf (g t) hδ0 (by positivity) hr hdiam
      hcptA hRmA S hSA hS).trans ?_
    have he : Real.exp (((n - 1 : ℕ) : ℝ) * (r / 8 + δ / 2) / r) ≤ 3 ^ n := by
      calc Real.exp (((n - 1 : ℕ) : ℝ) * (r / 8 + δ / 2) / r) ≤ Real.exp ((n : ℝ) * 1) := by
            refine Real.exp_le_exp.2 ?_
            rw [mul_div_assoc]
            refine mul_le_mul (by exact_mod_cast Nat.sub_le n 1) ?_ (by positivity)
              (by positivity)
            rw [div_le_one hr]
            linarith
        _ = Real.exp 1 ^ n := Real.exp_nat_mul 1 n
        _ ≤ 3 ^ n := by
            refine pow_le_pow_left₀ (Real.exp_pos 1).le ?_ n
            have := Real.exp_one_lt_d9
            norm_num at this
            linarith
    have hq : (r / 8 + δ / 2) / (δ / 2) ≤ 5 / c := by
      rw [div_le_div_iff₀ (by positivity) hc, hδ]
      nlinarith
    calc 2 ^ n * Real.exp (((n - 1 : ℕ) : ℝ) * (r / 8 + δ / 2) / r) *
          ((r / 8 + δ / 2) / (δ / 2)) ^ n ≤ 2 ^ n * 3 ^ n * (5 / c) ^ n := by
          gcongr
      _ = (30 / c) ^ n := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
  obtain ⟨S, hSA, hScard, hcov⟩ := exists_finset_cover_of_forall_card_le
    (fun a b => riemannianEDistOf (g t) a b) (fun a b => riemannianEDistOf_comm (g t) a b)
    (A := A) (δ := ENNReal.ofReal δ) (N := ⌊(30 / c) ^ n⌋₊)
    (fun a => by
      simp only [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 hδ0)
    fun S hSA hS => Nat.le_floor (hpack S hSA hS)
  exact ⟨S, hSA, (Nat.cast_le.2 hScard).trans (Nat.floor_le (by positivity)), hcov⟩

end Packing

end RicciFlow.Geometry.ChartCutoff
