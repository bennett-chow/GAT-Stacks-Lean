import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.PointedCover

/-! Volume growth in a pointed limit from a quantitative comparison of separated balls. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace Metric
universe u v

private theorem card_mul_ofReal (k : ℕ) (x : ℝ) :
    (k : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (k * x) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp

private theorem scale_cover_mass {n k : ℕ} {v C c R δ : ℝ} (hC : 0 < C) (hc : 0 ≤ c)
    (h : v * R ^ n ≤ k * (C * (3 * δ) ^ n)) :
    (v * c / (C * 9 ^ n)) * R ^ n ≤ k * (c * (δ / 3) ^ n) := by
  calc
    _ = (c / (C * 9 ^ n)) * (v * R ^ n) := by ring
    _ ≤ (c / (C * 9 ^ n)) * (k * (C * (3 * δ) ^ n)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow, mul_pow, div_pow]
      field_simp

/-- Source noncollapse and uniform upper volume bounds on small balls pass to
a lower growth bound on the whole pointed limit. The target only needs its
own lower small-ball density, uniformly below a compact-dependent scale. -/
theorem TendstoPointedGromovHausdorff.volume_growth_lower_of_small_ball_bounds
    {X : ℕ → Type u} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {p : ∀ i, X i} {Y : Type v} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {b : Y} (h : TendstoPointedGromovHausdorff X p b)
    (μ : ∀ i, Measure (X i)) (ν : Measure Y) {n : ℕ} {v C c R : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hR : 0 < R) (hK : IsCompact (closedBall b (2 * R)))
    (hV : ∀ᶠ i in atTop, ENNReal.ofReal (v * R ^ n) ≤ μ i (ball (p i) R))
    (hu : ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ᶠ i in atTop, ∀ z, μ i (ball z r) ≤ ENNReal.ofReal (C * r ^ n))
    (hl : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ closedBall b (2 * R), ∀ r : ℝ, 0 < r → r ≤ ρ →
      ENNReal.ofReal (c * r ^ n) ≤ ν (ball z r)) :
    ENNReal.ofReal ((v * c / (C * 9 ^ n)) * R ^ n) ≤ ν (ball b (3 * R)) := by
  classical
  obtain ⟨ρ, hρ, hsmall⟩ := hl
  let δ := min R (min ρ (1 / 3))
  have hδ : 0 < δ := lt_min hR (lt_min hρ (by norm_num))
  have hδR : δ ≤ R := min_le_left ..
  have hδρ : δ ≤ ρ := (min_le_right ..).trans (min_le_left ..)
  have hδ1 : δ ≤ 1 / 3 := (min_le_right ..).trans (min_le_right ..)
  let d : ℝ≥0 := ⟨δ, hδ.le⟩
  have hd : 0 < d := hδ
  obtain ⟨T, _, hTK, hfin, hsep, hcov⟩ :=
    DifferentialGeometry.Topology.exists_finite_separated_cover_containing hK.totallyBounded
      finite_empty (empty_subset _) hd (by simp : IsSeparated d (∅ : Set Y))
  let S := hfin.toFinset
  have hst (z : Y) : z ∈ S ↔ z ∈ T := hfin.mem_toFinset
  have hsK (z) (hz : z ∈ S) := hTK ((hst z).mp hz)
  have hnet (z) (hz : z ∈ closedBall b (2 * R)) : ∃ s ∈ S, dist z s ≤ δ := by
    obtain ⟨s, hs, hz'⟩ := hcov hz
    refine ⟨s, (hst s).mpr hs, ?_⟩
    change edist z s ≤ d at hz'
    rw [edist_dist, show (d : ℝ≥0∞) = ENNReal.ofReal δ by
      exact (show ENNReal.ofReal (d : ℝ) = (d : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal).symm,
      ENNReal.ofReal_le_ofReal_iff hδ.le] at hz'
    exact hz'
  have hcount := h.lower_bound_of_finite_ball_cover μ hR hδ hδR hsK hnet hV
    (hu (3 * δ) (by positivity) (by linarith))
  rw [card_mul_ofReal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcount
  let A (s : S) := ball (s : Y) (δ / 3)
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro a b hab
    have he := hsep ((hst _).mp a.property) ((hst _).mp b.property) (Subtype.val_injective.ne hab)
    change (d : ℝ≥0∞) < edist (a : Y) (b : Y) at he
    rw [edist_dist, show (d : ℝ≥0∞) = ENNReal.ofReal δ by
      exact (show ENNReal.ofReal (d : ℝ) = (d : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal).symm,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le] at he
    exact ball_disjoint_ball (by linarith)
  have hsub : (⋃ s, A s) ⊆ ball b (3 * R) := by
    rintro z ⟨_, ⟨s, rfl⟩, hz⟩
    have hzb : dist z (s : Y) < δ / 3 := hz
    have hsb : dist (s : Y) b ≤ 2 * R := hsK s s.property
    exact (dist_triangle z (s : Y) b).trans_lt (by linarith)
  calc
    _ ≤ ENNReal.ofReal (S.card * (c * (δ / 3) ^ n)) :=
      ENNReal.ofReal_le_ofReal (scale_cover_mass hC hc.le hcount)
    _ = ∑' _ : S, ENNReal.ofReal (c * (δ / 3) ^ n) := by rw [← card_mul_ofReal]; simp
    _ ≤ ∑' s : S, ν (A s) := ENNReal.tsum_le_tsum fun s =>
      hsmall s (hsK s s.property) (δ / 3) (by positivity) (by linarith)
    _ = ν (⋃ s, A s) := (measure_iUnion hdis (fun _ => measurableSet_ball)).symm
    _ ≤ _ := measure_mono hsub

end Metric
