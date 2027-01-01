/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.SharpRealizationLimit
import CheegerColdingNaber.Topology.MetricSpace.LipschitzCompactness
import CheegerColdingNaber.Topology.UniformVaryingMajorant
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Constructed uniformly bounded realization limits with the sharp limiting constant. -/
noncomputable section
open Set Filter Metric
open scoped Topology NNReal ENNReal

/-- Uniformly bounded functions on compact realized spaces, with Lipschitz
constants converging to L, admit an actual globally L-Lipschitz ambient limit
along a subsequence. The function, subsequence and uniform approximation are
constructed; the same compact Hausdorff limit is retained. -/
theorem exists_sharp_lipschitz_limit_subseq_of_isometric_embeddings
    {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, Nonempty (X i)] {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, X i → Z) (he : ∀ i, Isometry (e i))
    {S : Set Z} (hS : IsCompact S) (hSne : S.Nonempty)
    (hHaus : Tendsto (fun i => hausdorffDist (range (e i)) S) atTop (𝓝 0))
    (f : ∀ i, X i → ℝ) {C : ℕ → ℝ≥0} {L : ℝ≥0}
    (hC : Tendsto (fun i => (C i : ℝ)) atTop (𝓝 (L : ℝ)))
    (hf : ∀ i, LipschitzWith (C i) (f i)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i x, |f i x| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Z → ℝ,
      LipschitzWith L F ∧ (∀ z, |F z| ≤ B) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x : X (φ i), |f (φ i) x - F (e (φ i) x)| < ε := by
  obtain ⟨b, hcb⟩ := hC.bddAbove_range
  let K : ℝ≥0 := ⟨max 0 b, le_max_left _ _⟩
  have hCK : ∀ i, C i ≤ K := by
    intro i
    exact_mod_cast (hcb (mem_range_self i)).trans (le_max_right 0 b)
  obtain ⟨φ, hφ, H, hH, hbH, happ⟩ :=
    exists_lipschitz_limit_subseq_of_isometric_embeddings e he f
      (fun i => (hf i).weaken (hCK i)) hB hb
  have herrorbound (i : ℕ) : BddAbove (range fun x : X (φ i) =>
      |f (φ i) x - H (e (φ i) x)|) := by
    refine ⟨2 * B, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_sub _ _).trans (by linarith [hb (φ i) x, hbH (e (φ i) x)])
  obtain ⟨τ, _, hτ, hclose⟩ := exists_nonneg_tendsto_zero_majorant
    (fun i => X (φ i)) (fun i x => |f (φ i) x - H (e (φ i) x)|) herrorbound happ
  have hi (i : ℕ) : IsCompact (range (e i)) := isCompact_range (he i).continuous
  have hn (i : ℕ) : (range (e i)).Nonempty := range_nonempty _
  have hHL : LipschitzOnWith L H S :=
    hH.lipschitzOnWith_of_sharp_realization_limit (fun i => e (φ i))
      (fun i => hi (φ i)) (fun i => hn (φ i)) hS hSne (hHaus.comp hφ.tendsto_atTop)
      (fun i => f (φ i)) (hC.comp hφ.tendsto_atTop)
      (fun i x y => by
        simpa only [Real.dist_eq, (he (φ i)).dist_eq] using (hf (φ i)).dist_le_mul x y)
      hτ hclose
  have hHsub : LipschitzWith L (fun x : S => H x) := fun x y => hHL x.property y.property
  obtain ⟨F, hF, hbF, heq⟩ :=
    isometry_subtype_coe.exists_lipschitz_extension_real_of_abs_le hHsub hB (fun x => hbH x)
  have hnear (i : ℕ) (x : X i) :
      |F (e i x) - H (e i x)| ≤ ((L : ℝ) + K) * hausdorffDist (range (e i)) S := by
    obtain ⟨w, hw, hwd⟩ := hS.exists_infDist_eq_dist hSne (e i x)
    have hfin : hausdorffEDist (range (e i)) S ≠ ∞ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded (hn i) hSne (hi i).isBounded hS.isBounded
    have hd : dist (e i x) w ≤ hausdorffDist (range (e i)) S := by
      rw [← hwd]
      exact infDist_le_hausdorffDist_of_mem (mem_range_self x) hfin
    have h1 := hF.dist_le_mul (e i x) w
    have h2 := hH.dist_le_mul w (e i x)
    simp only [Real.dist_eq] at h1 h2
    have h3 := abs_sub_le (F (e i x)) (F w) (H (e i x))
    have heqw : F w = H w := heq ⟨w, hw⟩
    rw [heqw] at h1 h3
    rw [dist_comm w (e i x)] at h2
    have h4 := mul_le_mul_of_nonneg_left hd (show 0 ≤ (L : ℝ) + K by positivity)
    nlinarith
  refine ⟨φ, hφ, F, hF, hbF, ?_⟩
  have htotal : Tendsto (fun i => τ i + ((L : ℝ) + K) *
      hausdorffDist (range (e (φ i))) S) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, Function.comp_apply] using hτ.add
      ((hHaus.comp hφ.tendsto_atTop).const_mul ((L : ℝ) + K))
  intro ε hε
  filter_upwards [htotal.eventually (gt_mem_nhds hε)] with i hiε x
  have h1 := abs_sub_le (f (φ i) x) (H (e (φ i) x)) (F (e (φ i) x))
  have h2 := hnear (φ i) x
  rw [abs_sub_comm (F (e (φ i) x)) (H (e (φ i) x))] at h2
  linarith [hclose i x]
