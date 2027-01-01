/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.MetricScalarCompactness

/-! One common subsequence for countably many compact scalar observations.
The proof uses a countable product of compact families of bounded continuous
functions, allowing radius-dependent scalar and Lipschitz bounds. -/

noncomputable section
open Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction
namespace RicciFlow.Analysis.Estimates

/-- Countably many compact observations of uniformly Lipschitz scalar data
admit one common subsequence, retaining the given approximation maps on every
observation. The bounds may depend on the observation. -/
theorem exists_common_lipschitz_limits_along_distance_approximations
    {X : ℕ → ℕ → Type*} [∀ m n, PseudoMetricSpace (X m n)]
    [∀ m n, Nonempty (X m n)] {Y : ℕ → Type*} [∀ m, MetricSpace (Y m)]
    {S : ∀ m, Set (Y m)} (hScompact : ∀ m, IsCompact (S m))
    (F : ∀ m n, X m n → Y m) (hImage : ∀ m n x, F m n x ∈ S m)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ m n, 0 ≤ δ m n)
    (hδlim : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hdist : ∀ m n x y, dist x y ≤ dist (F m n x) (F m n y) + δ m n)
    (f : ∀ m n, X m n → ℝ) (L C : ℕ → ℝ≥0)
    (hLip : ∀ m n, LipschitzWith (L m) (f m n))
    (hbound : ∀ m n x, |f m n x| ≤ C m) :
    ∃ (ι : ℕ → ℕ) (_ : StrictMono ι) (φ : ∀ m, Y m →ᵇ ℝ),
      (∀ m, LipschitzWith (L m) (φ m)) ∧ (∀ m y, |φ m y| ≤ C m) ∧
      ∀ m ε, 0 < ε → ∀ᶠ n in atTop,
        ∀ x : X m (ι n), |f m (ι n) x - φ m (F m (ι n) x)| < ε := by
  classical
  have hrows (m n : ℕ) : ∃ u : Y m →ᵇ ℝ,
      LipschitzWith (L m) u ∧ (∀ y, |u y| ≤ C m) ∧
      ∀ x, |u (F m n x) - f m n x| ≤ (L m : ℝ) * δ m n := by
    apply exists_bounded_lipschitz_approximation_along_map (F m n) (f m n) (L m) (C m)
      (mul_nonneg (L m).coe_nonneg (hδ m n)) _ (hbound m n)
    intro x y
    have hh := (hLip m n).le_add_mul x y
    have hd := mul_le_mul_of_nonneg_left (hdist m n x y) (L m).coe_nonneg
    linarith
  choose u hu huc hue using hrows
  have hS (m : ℕ) : (S m).Nonempty :=
    ⟨F m 0 (Classical.choice (inferInstance : Nonempty (X m 0))), hImage _ _ _⟩
  let : ∀ m, CompactSpace (S m) := fun m => isCompact_iff_compactSpace.mp (hScompact m)
  let U (m n : ℕ) : S m →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => u m n x) ((u m n).continuous.comp continuous_subtype_val) (C m)
      (by intro x; exact huc m n x)
  have hUL (m n : ℕ) : LipschitzWith (L m) (U m n) := by
    change LipschitzWith (L m) (fun x : S m => u m n x)
    simpa only [mul_one, Function.comp_def] using
      (hu m n).comp (LipschitzWith.subtype_val (S m))
  have hA (m : ℕ) : IsCompact (closure (range (U m))) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-(C m : ℝ)) (C m)) isCompact_Icc
    · intro v x hv
      obtain ⟨n, rfl⟩ := hv
      exact abs_le.mp (huc m n x)
    · apply Metric.equicontinuous_of_continuity_modulus (fun t => (L m : ℝ) * t)
        (by
          convert (continuous_const.mul continuous_id :
            Continuous (fun t : ℝ => (L m : ℝ) * t)).tendsto (0 : ℝ) using 1
          norm_num)
      intro x y v
      obtain ⟨n, hn⟩ := v.property
      rw [← hn]
      exact (hUL m n).dist_le_mul x y
  let A (m : ℕ) := closure (range (U m))
  let : ∀ m, CompactSpace (A m) := fun m => isCompact_iff_compactSpace.mp (hA m)
  let V (n : ℕ) : ∀ m, A m := fun m => ⟨U m n, subset_closure (mem_range_self n)⟩
  obtain ⟨v, ι, hι, hconv⟩ := CompactSpace.tendsto_subseq V
  have hrow (m : ℕ) : Tendsto (fun n => U m (ι n)) atTop (𝓝 (v m : S m →ᵇ ℝ)) :=
    continuous_subtype_val.tendsto (v m) |>.comp
      (((continuous_apply m).tendsto v).comp hconv)
  have hpoint (m : ℕ) (x : S m) :
      Tendsto (fun n => U m (ι n) x) atTop (𝓝 ((v m : S m →ᵇ ℝ) x)) :=
    ((continuous_apply x).tendsto (v m : S m → ℝ)).comp
      ((BoundedContinuousFunction.continuous_coe.tendsto _).comp (hrow m))
  have hvL (m : ℕ) : LipschitzWith (L m) (v m : S m →ᵇ ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hpoint m x).dist (hpoint m y))
      (Eventually.of_forall fun n => (hUL m (ι n)).dist_le_mul x y)
  have hvC (m : ℕ) (x : S m) : |(v m : S m →ᵇ ℝ) x| ≤ C m :=
    le_of_tendsto (hpoint m x).abs (Eventually.of_forall fun n => huc m (ι n) x)
  have hex (m : ℕ) : ∃ φ : Y m →ᵇ ℝ, LipschitzWith (L m) φ ∧
      (∀ y, |φ y| ≤ C m) ∧ ∀ x : S m, φ x = (v m : S m →ᵇ ℝ) x := by
    obtain ⟨g, hg, hgC, hge⟩ := exists_bounded_lipschitz_approximation_of_additive_error
      (hS m) (fun x => (v m : S m →ᵇ ℝ) x) (L m) (C m) (show (0 : ℝ) ≤ 0 by rfl)
      (fun x y => by
        change (v m : S m →ᵇ ℝ) x ≤ (v m : S m →ᵇ ℝ) y + (L m : ℝ) * dist x y + 0
        simpa only [add_zero] using (hvL m).le_add_mul x y) (hvC m)
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous (C m)
      (by intro y; exact hgC y), hg, hgC,
      fun x => sub_eq_zero.mp (abs_nonpos_iff.mp (hge x))⟩
  choose φ hφ hφC heq using hex
  refine ⟨ι, hι, φ, hφ, hφC, ?_⟩
  intro m ε hε
  have hdistlim : Tendsto
      (fun n => (L m : ℝ) * δ m (ι n) + dist (U m (ι n)) (v m)) atTop (𝓝 0) := by
    have ht := (((hδlim m).comp hι.tendsto_atTop).const_mul (L m : ℝ)).add
      (tendsto_iff_dist_tendsto_zero.mp (hrow m))
    simpa only [Function.comp_apply, mul_zero, add_zero] using ht
  filter_upwards [hdistlim.eventually (gt_mem_nhds hε)] with n hn
  intro x
  have ht : |u m (ι n) (F m (ι n) x) - φ m (F m (ι n) x)| ≤
      dist (U m (ι n)) (v m) := by
    rw [show φ m (F m (ι n) x) = (v m : S m →ᵇ ℝ) ⟨F m (ι n) x, hImage _ _ _⟩ from
      heq m ⟨_, hImage _ _ _⟩]
    exact BoundedContinuousFunction.dist_coe_le_dist
      (f := U m (ι n)) (g := v m) ⟨_, hImage _ _ _⟩
  have hh := abs_sub_le (f m (ι n) x) (u m (ι n) (F m (ι n) x)) (φ m (F m (ι n) x))
  have hsource : |f m (ι n) x - u m (ι n) (F m (ι n) x)| ≤ (L m : ℝ) * δ m (ι n) := by
    rw [abs_sub_comm]
    exact hue m (ι n) x
  exact (hh.trans (add_le_add hsource ht)).trans_lt hn

end RicciFlow.Analysis.Estimates
