/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Surface.CellArea
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The area of a union of disks in polar form

Source: the Cohn–Vossen lesson, polar argument (`cohn-vossen.html#polar`, page
`dg-d48ac480adad`), request #49.

Let `c i` (for `i` in a finite index set) be distinct points of the Euclidean plane `ℝ²`, and
let `0 < s < R`. Write `|p − a|² = (p₁ − a₁)² + (p₂ − a₂)²` for the Euclidean squared distance,
in coordinates (not the sup norm of `ℝ × ℝ`). The quantity studied is

`B(s) = area of ⋃ᵢ {p : |p − c i| < s}`,

the Lebesgue area of the union of the open `s`-disks about the centres. We prove

`B(s) = ∑ᵢ ∫_{(−π, π]} ∫_0^{min(s, ρᵢ(θ))} r dr dθ`,

where `ρᵢ = exitRadius (fun j ↦ c j − c i) R` is the exit radius of the ray from `c i` in
direction `θ` from the nearest-centre cell of `c i`, capped at `R`. The offset of `c i` from
itself is `0`; a zero offset never cuts the ray, and its capped exit time is `R`, so including
it in the minimum changes nothing.

The proof has three steps.
1. The strict nearest-centre cells `Cᵢ = {p : |p − c i| < s, |p − c i| < |p − c j| for j ≠ i}`
   are pairwise disjoint and lie in the union. A point of the union that lies in no `Cᵢ` is
   equidistant from two distinct centres, so it lies on one of finitely many perpendicular
   bisectors. A bisector is a line, hence Lebesgue-null (`volume_bisector_eq_zero`).
2. Translating by `−c i` preserves Lebesgue measure and carries `Cᵢ` to the cell of the origin
   with offsets `c j − c i`. Its area is the polar integral, by `volume_cell_eq_polar`.
3. Summing over `i` gives `B(s)`.

We also record that the tie hypothesis of `radialArea_hasDerivAt` holds for these exit radii:
`{θ : ρᵢ(θ) = s}` is Lebesgue-null for `0 < s ≠ R` (`volume_exitRadius_sub_eq_zero`).
-/

namespace RicciFlow.Geometry.Surface

open MeasureTheory

/-- Euclidean squared distance from `p` to `a` in coordinates. -/
private def sqd (p a : ℝ × ℝ) : ℝ := (p.1 - a.1) ^ 2 + (p.2 - a.2) ^ 2

private lemma continuous_sqd (a : ℝ × ℝ) : Continuous fun p : ℝ × ℝ => sqd p a := by
  unfold sqd; fun_prop

/-- A capped exit time never exceeds the cutoff. -/
private lemma exitTime_le (d : ℝ × ℝ) (R θ : ℝ) : exitTime d R θ ≤ R := by
  unfold exitTime
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

/-- The zero offset never cuts the ray. -/
private lemma exitTime_zero (R θ : ℝ) : exitTime 0 R θ = R := by
  simp [exitTime]

/-- An offset at distance `2R` cuts no ray before the cutoff `R`. -/
private lemma exitTime_far (R θ : ℝ) : exitTime (2 * R, 0) R θ = R := by
  unfold exitTime
  split_ifs with h
  · refine min_eq_left ?_
    simp only [zero_mul, add_zero] at h ⊢
    rw [le_div_iff₀ (by linarith)]
    nlinarith [Real.cos_le_one θ]
  · rfl

/-- **Ties are null for the exit radii of a disk union.** For distinct centres `c i`, the exit
radius `ρᵢ = exitRadius (fun j ↦ c j − c i) R` of the ray from `c i` takes the value `s` only on
a Lebesgue-null set of directions, whenever `0 < s ≠ R`. The offset `j = i` is `0` and
contributes the constant `R ≠ s`; every other offset is nonzero by injectivity of `c`, and its
level set is null by `volume_exitRadius_eq_zero`. -/
theorem volume_exitRadius_sub_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ × ℝ)
    (hc : Function.Injective c) (i : ι) (R : ℝ) {s : ℝ} (hs : 0 < s) (hsR : s ≠ R) :
    volume {θ : ℝ | exitRadius (fun j => c j - c i) R θ = s} = 0 := by
  have hsub : {θ : ℝ | exitRadius (fun j => c j - c i) R θ = s} ⊆
      ⋃ j, {θ : ℝ | exitTime (c j - c i) R θ = s} := by
    intro θ hθ
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
      fun j => exitTime (c j - c i) R θ
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    simp only [Set.mem_ofPred_eq] at hθ ⊢
    rw [exitRadius, hj] at hθ
    exact hθ
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  by_cases hji : j = i
  · subst hji
    have : {θ : ℝ | exitTime (c j - c j) R θ = s} = ∅ := by
      ext θ
      simp only [sub_self, exitTime_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hsR h.symm
    rw [this, measure_empty]
  · have := volume_exitRadius_eq_zero (fun _ : Unit => c j - c i)
      (fun _ => sub_ne_zero.2 (hc.ne hji)) R hs hsR
    simpa [exitRadius, Finset.univ_unique, Finset.inf'_singleton] using this

/-- A perpendicular bisector of two distinct points is a line, hence Lebesgue-null. -/
private lemma volume_bisector_eq_zero {a b : ℝ × ℝ} (hab : a ≠ b) :
    volume {p : ℝ × ℝ | sqd p a = sqd p b} = 0 := by
  set L : ℝ × ℝ →ₗ[ℝ] ℝ := (b.1 - a.1) • LinearMap.fst ℝ ℝ ℝ + (b.2 - a.2) • LinearMap.snd ℝ ℝ ℝ
    with hLdef
  have hL : ∀ p : ℝ × ℝ, L p = (b.1 - a.1) * p.1 + (b.2 - a.2) * p.2 := fun p => by
    simp [hLdef]
  have hker : LinearMap.ker L ≠ ⊤ := by
    rw [Ne, LinearMap.ker_eq_top]
    intro h0
    have h1 : L (1, 0) = 0 := by rw [h0]; rfl
    have h2 : L (0, 1) = 0 := by rw [h0]; rfl
    rw [hL] at h1 h2
    norm_num at h1 h2
    exact hab (Prod.ext (by linarith) (by linarith))
  rcases Set.eq_empty_or_nonempty {p : ℝ × ℝ | sqd p a = sqd p b} with h | ⟨p0, hp0⟩
  · rw [h, measure_empty]
  · refine measure_mono_null (t := (fun p => p + (-p0)) ⁻¹' (LinearMap.ker L : Set (ℝ × ℝ)))
      ?_ ?_
    · intro p hp
      simp only [Set.mem_ofPred_eq, sqd] at hp hp0
      simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hL, Prod.fst_add,
        Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      linear_combination (1 / 2 : ℝ) * hp - (1 / 2 : ℝ) * hp0
    · rw [measure_preimage_add_right]
      exact Measure.addHaar_submodule volume _ hker

/-- The exit radius of `c i` over all offsets `c j − c i` (the zero self-offset included) equals
the exit radius over the other centres together with one far offset `(2R, 0)`. Both extra
offsets have capped exit time exactly `R`, the largest possible value. -/
private lemma exitRadius_option_eq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (c : ι → ℝ × ℝ) (i : ι) (R θ : ℝ) :
    exitRadius (fun o : Option {j // j ≠ i} => o.elim ((2 * R, 0) : ℝ × ℝ)
        fun j => c j.1 - c i) R θ =
      exitRadius (fun j => c j - c i) R θ := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      change _ ≤ exitTime (c j - c j) R θ
      rw [sub_self, exitTime_zero]
      exact (Finset.inf'_le _ (Finset.mem_univ none)).trans (exitTime_le _ _ _)
    · exact Finset.inf'_le (fun o : Option {j // j ≠ i} => exitTime (o.elim ((2 * R, 0) : ℝ × ℝ)
        fun j => c j.1 - c i) R θ) (Finset.mem_univ (some ⟨j, hj⟩))
  · refine Finset.le_inf' _ _ fun o _ => ?_
    cases o with
    | none =>
      change _ ≤ exitTime (2 * R, 0) R θ
      rw [exitTime_far]
      exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (exitTime_le _ _ _)
    | some j =>
      exact Finset.inf'_le (fun j => exitTime (c j - c i) R θ) (Finset.mem_univ j.1)

/-- **Area of a union of disks, in polar form.** Let `c i` be finitely many distinct centres in
the Euclidean plane and `0 < s < R`. The Lebesgue area of the union of the open `s`-disks about
the centres is the sum over `i` of the polar area of the strict nearest-centre cell of `c i`
inside its `s`-disk:
`∑ᵢ ∫_{(−π,π]} ∫_0^{min(s, ρᵢ θ)} r dr dθ`, with `ρᵢ = exitRadius (fun j ↦ c j − c i) R`.

Injectivity of `c` is used twice: distinct centres make the strict cells cover the union up to
the null bisectors, and it makes every offset `c j − c i` with `j ≠ i` nonzero, as
`volume_cell_eq_polar` requires. Without it a repeated centre would be counted twice. The bound
`s < R` makes the cutoff `R` invisible inside the `s`-disk. -/
theorem volume_diskUnion_eq_sum_polar {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ × ℝ)
    (hc : Function.Injective c) {R s : ℝ} (hs : 0 < s) (hsR : s < R) :
    volume {p : ℝ × ℝ | ∃ i, (p.1 - (c i).1) ^ 2 + (p.2 - (c i).2) ^ 2 < s ^ 2} =
      ∑ i, ENNReal.ofReal (∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ∫ r in (0 : ℝ)..min s (exitRadius (fun j => c j - c i) R θ), r) := by
  classical
  have hR : 0 < R := by linarith
  change volume {p : ℝ × ℝ | ∃ i, sqd p (c i) < s ^ 2} = _
  -- The strict nearest-centre cells inside the disks.
  set C : ι → Set (ℝ × ℝ) := fun i =>
    {p | sqd p (c i) < s ^ 2 ∧ ∀ j, j ≠ i → sqd p (c i) < sqd p (c j)} with hCdef
  have hCmeas : ∀ i, MeasurableSet (C i) := by
    intro i
    have : C i = {p | sqd p (c i) < s ^ 2} ∩
        ⋂ j, ⋂ (_ : j ≠ i), {p | sqd p (c i) < sqd p (c j)} := by
      ext p
      simp [hCdef]
    rw [this]
    exact (measurableSet_lt (continuous_sqd _).measurable measurable_const).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (continuous_sqd _).measurable (continuous_sqd _).measurable)
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i k hik
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨_, hp⟩ ⟨_, hq⟩
    have h1 := hp k (Ne.symm hik)
    have h2 := hq i hik
    linarith
  set N : Set (ℝ × ℝ) := ⋃ i, ⋃ j, ⋃ (_ : j ≠ i), {p | sqd p (c i) = sqd p (c j)} with hNdef
  have hN : volume N = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hji =>
      volume_bisector_eq_zero (hc.ne (Ne.symm hji))
  have hcover : {p : ℝ × ℝ | ∃ i, sqd p (c i) < s ^ 2} ⊆ (⋃ i, C i) ∪ N := by
    rintro p ⟨i, hi⟩
    obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => sqd p (c i))
      Finset.univ_nonempty
    have hi0 : sqd p (c i0) < s ^ 2 := (hmin i (Finset.mem_univ _)).trans_lt hi
    by_cases h : ∀ j, j ≠ i0 → sqd p (c i0) < sqd p (c j)
    · exact Or.inl (Set.mem_iUnion.2 ⟨i0, hi0, h⟩)
    · push Not at h
      obtain ⟨j, hj, hle⟩ := h
      refine Or.inr (Set.mem_iUnion.2 ⟨i0, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, ?_⟩⟩⟩)
      exact le_antisymm (hmin j (Finset.mem_univ _)) hle
  have hsub : (⋃ i, C i) ⊆ {p : ℝ × ℝ | ∃ i, sqd p (c i) < s ^ 2} := by
    intro p hp
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion.1 hp
    exact ⟨i, hi⟩
  -- Each cell is a translate of the cell of the origin.
  have hcell : ∀ i, volume (C i) = ENNReal.ofReal (∫ θ in Set.Ioc (-Real.pi) Real.pi,
      ∫ r in (0 : ℝ)..min s (exitRadius (fun j => c j - c i) R θ), r) := by
    intro i
    set d : Option {j // j ≠ i} → ℝ × ℝ := fun o => o.elim ((2 * R, 0) : ℝ × ℝ)
      fun j => c j.1 - c i with hddef
    have hd : ∀ o, d o ≠ 0 := by
      intro o
      cases o with
      | none =>
        intro h
        have := congrArg Prod.fst h
        simp only [hddef, Option.elim, Prod.fst_zero] at this
        linarith
      | some j => exact sub_ne_zero.2 (hc.ne j.2)
    have hpre : C i = (fun p => p + (-c i)) ⁻¹'
        {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < s ^ 2 ∧
          ∀ o, q.1 ^ 2 + q.2 ^ 2 < (q.1 - (d o).1) ^ 2 + (q.2 - (d o).2) ^ 2} := by
      ext p
      have key : (p + -c i).1 ^ 2 + (p + -c i).2 ^ 2 = sqd p (c i) := by
        simp only [sqd, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; ring
      have key2 : ∀ j : {j // j ≠ i}, ((p + -c i).1 - (d (some j)).1) ^ 2 +
          ((p + -c i).2 - (d (some j)).2) ^ 2 = sqd p (c j.1) := by
        intro j
        simp only [hddef, Option.elim, sqd, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
          Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
        ring
      simp only [hCdef, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨key ▸ h1, fun o => ?_⟩
        cases o with
        | none =>
          simp only [hddef, Option.elim, sub_zero]
          have : (p + -c i).1 ^ 2 < R ^ 2 := by
            nlinarith [sq_nonneg (p + -c i).2, key ▸ h1]
          have : (p + -c i).1 < R := by nlinarith
          nlinarith
        | some j => rw [key, key2]; exact h2 j.1 j.2
      · rintro ⟨h1, h2⟩
        refine ⟨key ▸ h1, fun j hj => ?_⟩
        have := h2 (some ⟨j, hj⟩)
        rwa [key, key2] at this
    rw [hpre, measure_preimage_add_right, volume_cell_eq_polar d hd hs hsR]
    simp_rw [hddef, exitRadius_option_eq]
  calc volume {p : ℝ × ℝ | ∃ i, sqd p (c i) < s ^ 2}
      = volume (⋃ i, C i) := by
        refine le_antisymm ?_ (measure_mono hsub)
        calc _ ≤ volume ((⋃ i, C i) ∪ N) := measure_mono hcover
          _ ≤ volume (⋃ i, C i) + volume N := measure_union_le _ _
          _ = volume (⋃ i, C i) := by rw [hN, add_zero]
    _ = ∑ i, volume (C i) := by rw [measure_iUnion hdisj hCmeas, tsum_fintype]
    _ = _ := Finset.sum_congr rfl fun i _ => hcell i

/-- **Area of a union of disks, real form.** The same identity as
`volume_diskUnion_eq_sum_polar` for the real-valued area `volume.real`, which is the form of
`B(s)` in `radialArea_hasDerivAt` (with `J = r` and angular Lebesgue measure on `(−π, π]`).
Each summand is nonnegative because the exit radius is nonnegative (`R > 0`). -/
theorem volume_real_diskUnion_eq_sum_polar {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ × ℝ) (hc : Function.Injective c) {R s : ℝ} (hs : 0 < s) (hsR : s < R) :
    (volume : Measure (ℝ × ℝ)).real
        {p : ℝ × ℝ | ∃ i, (p.1 - (c i).1) ^ 2 + (p.2 - (c i).2) ^ 2 < s ^ 2} =
      ∑ i, ∫ θ in Set.Ioc (-Real.pi) Real.pi,
        ∫ r in (0 : ℝ)..min s (exitRadius (fun j => c j - c i) R θ), r := by
  rw [measureReal_def, volume_diskUnion_eq_sum_polar c hc hs hsR,
    ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal ?_
  refine setIntegral_nonneg measurableSet_Ioc fun θ _ => ?_
  have h0 := (exitRadius_measurable_nonneg (fun j => c j - c i) (R := R) (by linarith)).2 θ
  exact intervalIntegral.integral_nonneg (le_min hs.le h0) fun r hr => hr.1

end RicciFlow.Geometry.Surface
