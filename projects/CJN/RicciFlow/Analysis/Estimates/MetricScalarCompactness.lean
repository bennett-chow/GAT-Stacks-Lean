/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MetricTestRecovery
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Scalar compactness through actual distance approximation maps. Infimal
extensions preserve uniform Lipschitz and scalar bounds; Arzela--Ascoli supplies
a common subsequence on a compact target observation. No measure, map density
or singular gradient identification is assumed. -/

noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

/-- Bounded scalar data with an additive Lipschitz defect through an arbitrary
map admit a genuine bounded Lipschitz approximation on its target. -/
theorem exists_bounded_lipschitz_approximation_along_map
    {X Y : Type*} [Nonempty X] [PseudoMetricSpace Y]
    (F : X → Y) (f : X → ℝ) (L C : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε)
    (hcoarse : ∀ x y, f x ≤ f y + (L : ℝ) * dist (F x) (F y) + ε)
    (hbound : ∀ x, |f x| ≤ C) :
    ∃ u : Y →ᵇ ℝ, LipschitzWith L u ∧ (∀ y, |u y| ≤ C) ∧
      ∀ x, |u (F x) - f x| ≤ ε := by
  let v (y : Y) := ⨅ x : X, f x + (L : ℝ) * dist y (F x)
  have hbelow (y : Y) : BddBelow (range fun x : X => f x + (L : ℝ) * dist y (F x)) := by
    refine ⟨-(C : ℝ), ?_⟩
    rintro a ⟨x, rfl⟩
    exact (abs_le.mp (hbound x)).1.trans
      (le_add_of_nonneg_right (mul_nonneg L.coe_nonneg dist_nonneg))
  have hLip : LipschitzWith L v := by
    apply LipschitzWith.of_le_add_mul L
    intro x y
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun z => ?_
    rw [sub_le_iff_le_add]
    calc
      v x ≤ f z + (L : ℝ) * dist x (F z) := ciInf_le (hbelow x) z
      _ ≤ f z + (L : ℝ) * dist y (F z) + (L : ℝ) * dist x y := by
        have hh := mul_le_mul_of_nonneg_left (dist_triangle x y (F z)) L.coe_nonneg
        linarith
  have herr (x : X) : |v (F x) - f x| ≤ ε := by
    have hlo : f x - ε ≤ v (F x) := by
      apply le_ciInf
      intro y
      linarith only [hcoarse x y]
    have hhi : v (F x) ≤ f x := by
      simpa only [dist_self, mul_zero, add_zero] using ciInf_le (hbelow (F x)) x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let clip (a : ℝ) := max (-(C : ℝ)) (min (C : ℝ) a)
  have hclip : LipschitzWith 1 clip :=
    (LipschitzWith.id.const_min (C : ℝ)).const_max (-(C : ℝ))
  have hLc : LipschitzWith L (fun y => clip (v y)) := by
    simpa only [one_mul, Function.comp_def] using hclip.comp hLip
  have hc (y : Y) : |clip (v y)| ≤ C :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [C.coe_nonneg]) (min_le_left _ _)⟩
  let u : Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => clip (v y)) hLc.continuous C (by intro y; exact hc y)
  refine ⟨u, hLc, hc, ?_⟩
  intro x
  have heq : clip (f x) = f x := by
    dsimp only [clip]
    rw [min_eq_right (abs_le.mp (hbound x)).2, max_eq_right (abs_le.mp (hbound x)).1]
  have hd := hclip.dist_le_mul (v (F x)) (f x)
  simp only [heq, NNReal.coe_one, one_mul, Real.dist_eq] at hd
  exact hd.trans (herr x)

/-- Uniformly bounded Lipschitz scalars on varying spaces have a uniformly
converging subsequence through the given distance approximation maps when their
images lie in one compact target set. The global limit has the same bounds. -/
theorem exists_lipschitz_limit_along_distance_approximations
    {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] [∀ n, Nonempty (X n)]
    {Y : Type*} [MetricSpace Y] {S : Set Y} (hScompact : IsCompact S)
    (F : ∀ n, X n → Y) (hImage : ∀ n x, F n x ∈ S)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hF : ∀ n x y, dist x y ≤ dist (F n x) (F n y) + δ n)
    (f : ∀ n, X n → ℝ) (L C : ℝ≥0) (hLip : ∀ n, LipschitzWith L (f n))
    (hbound : ∀ n x, |f n x| ≤ C) :
    ∃ (ι : ℕ → ℕ) (_ : StrictMono ι) (φ : Y →ᵇ ℝ),
      LipschitzWith L φ ∧ (∀ y, |φ y| ≤ C) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : X (ι n), |f (ι n) x - φ (F (ι n) x)| < ε := by
  classical
  have hrows (n : ℕ) : ∃ u : Y →ᵇ ℝ, LipschitzWith L u ∧ (∀ y, |u y| ≤ C) ∧
      ∀ x, |u (F n x) - f n x| ≤ (L : ℝ) * δ n := by
    apply exists_bounded_lipschitz_approximation_along_map (F n) (f n) L C
      (mul_nonneg L.coe_nonneg (hδ n)) _ (hbound n)
    intro x y
    have hh := (hLip n).le_add_mul x y
    have hd := mul_le_mul_of_nonneg_left (hF n x y) L.coe_nonneg
    linarith
  choose u hu huc hue using hrows
  have hS : S.Nonempty := ⟨F 0 (Classical.choice (inferInstance : Nonempty (X 0))), hImage _ _⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hScompact
  let U (n : ℕ) : S →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => u n x) ((u n).continuous.comp continuous_subtype_val) C
      (by intro x; exact huc n x)
  have hUL (n : ℕ) : LipschitzWith L (U n) := by
    change LipschitzWith L (fun x : S => u n x)
    simpa only [mul_one, Function.comp_def] using (hu n).comp (LipschitzWith.subtype_val S)
  have hA : IsCompact (closure (range U)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-(C : ℝ)) C) isCompact_Icc
    · intro v x hv
      obtain ⟨n, rfl⟩ := hv
      exact abs_le.mp (huc n x)
    · apply Metric.equicontinuous_of_continuity_modulus (fun t => (L : ℝ) * t)
        (by
          convert (continuous_const.mul continuous_id :
            Continuous (fun t : ℝ => (L : ℝ) * t)).tendsto (0 : ℝ) using 1
          norm_num)
      intro x y v
      obtain ⟨n, hn⟩ := v.property
      rw [← hn]
      exact (hUL n).dist_le_mul x y
  obtain ⟨v, _, ι, hι, hconv⟩ := hA.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hpoint (x : S) : Tendsto (fun n => U (ι n) x) atTop (𝓝 (v x)) :=
    ((continuous_apply x).tendsto (v : S → ℝ)).comp
      ((BoundedContinuousFunction.continuous_coe.tendsto v).comp hconv)
  have hvL : LipschitzWith L v := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hpoint x).dist (hpoint y))
      (Eventually.of_forall fun n => (hUL (ι n)).dist_le_mul x y)
  have hvC (x : S) : |v x| ≤ C :=
    le_of_tendsto (hpoint x).abs (Eventually.of_forall fun n => huc (ι n) x)
  obtain ⟨g, hg, hgC, hge⟩ := exists_bounded_lipschitz_approximation_of_additive_error
    hS (fun x => v x) L C (show (0 : ℝ) ≤ 0 by rfl)
    (fun x y => by
      change v x ≤ v y + (L : ℝ) * dist x y + 0
      simpa only [add_zero] using hvL.le_add_mul x y) hvC
  let φ : Y →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous C
    (by intro y; exact hgC y)
  have heq (x : S) : φ x = v x := sub_eq_zero.mp (abs_nonpos_iff.mp (hge x))
  have hdistlim : Tendsto (fun n => (L : ℝ) * δ (ι n) + dist (U (ι n)) v) atTop (𝓝 0) := by
    have ht := ((hδlim.comp hι.tendsto_atTop).const_mul (L : ℝ)).add
      (tendsto_iff_dist_tendsto_zero.mp hconv)
    simpa only [Function.comp_apply, mul_zero, add_zero] using ht
  refine ⟨ι, hι, φ, hg, hgC, ?_⟩
  intro ε hε
  filter_upwards [hdistlim.eventually (gt_mem_nhds hε)] with n hn
  intro x
  have ht : |u (ι n) (F (ι n) x) - φ (F (ι n) x)| ≤ dist (U (ι n)) v := by
    rw [show φ (F (ι n) x) = v ⟨F (ι n) x, hImage _ _⟩ from heq ⟨_, hImage _ _⟩]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := U (ι n)) (g := v) ⟨_, hImage _ _⟩
  have hh := abs_sub_le (f (ι n) x) (u (ι n) (F (ι n) x)) (φ (F (ι n) x))
  have hsource : |f (ι n) x - u (ι n) (F (ι n) x)| ≤ (L : ℝ) * δ (ι n) := by
    rw [abs_sub_comm]
    exact hue (ι n) x
  exact (hh.trans (add_le_add hsource ht)).trans_lt hn

end RicciFlow.Analysis.Estimates
