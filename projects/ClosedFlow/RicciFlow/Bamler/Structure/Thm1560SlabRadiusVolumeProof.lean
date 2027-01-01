/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitRadiusProof
import RicciFlow.Bamler.Structure.Lem1527EtaCutoff

/-! # The volume bounds of Lemma 15.27(a) for the slab radius, over three named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Lemma 15.27(a) (`Lem_eta_r_on_RR`(a),
l.4954–4958), proved in the source (l.4983) from Lemma 15.16, Lemma 15.9(b), Proposition 15.25
and Proposition 15.26.

`thm1560SlabRadiusVolume_of_children` proves `Thm1560SlabRadiusVolumeStatement n Δ`.

* **`Δ ≤ n + 2`.** The cover child `Thm1560SlabRadiusSublevelCoverStatement` (Proposition 15.26
  for the slab radius `r̃`) covers `{t < 0, r̃ ≤ r} ∩ P*(x₀; A, -T)` by `N ≤ C r^{-n-2+Δ-ε}`
  cells `P*(q; r)` centred in `P*(x₀; A, -T)`. The cell child
  `Thm1560PStarCellSliceVolumeStatement` (Lemma 15.9(b)) bounds `|P*(q; r) ∩ ℛ_t| ≤ C rⁿ` for
  `r ≤ 1`. A cell meets only the slices `t ∈ [t_q - r², t_q + r²]`. Finite subadditivity of
  the slice volume over the cells, which are open in `ℛ_t`
  (`sliceVolume_finite_subadditive`), then gives
  `|E_t| ≤ N C rⁿ ≤ C' r^{Δ-2-ε}` and `∫ |E_t| dt ≤ N · 2r² · C rⁿ ≤ C' r^{Δ-ε}` (proved here).
* **`Δ > n + 2`.** The child `Thm1560SlabRadiusLargeDeltaStatement` gives `r̃ = ∞` at every
  negative time, so the set is empty (proved here).

The exponents of the frozen statement are those of the source: `r^{-n-2+Δ-ε}` cells, each of
slice volume `≲ rⁿ` and time extent `2r²`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child: Proposition 15.26 for the slab radius** (Bamler III, `Prop_cover_sublevel_tdrrm`,
l.4931–4945), for `Δ ≤ n + 2`. For `r̃` selected along `φ ∘ ψ` (`Thm1560IsSlabWindowRadius`),
`x₀` at time `0`, `A, T ≥ 0` and `ε > 0`, there are `r̄, C` such that for `r ∈ (0, r̄]` at most
`C r^{-n-2+Δ-ε}` points of `P*(x₀; A, -T)` have cells `P*(q; r, -r², r²)` covering
`{t < 0, r̃ ≤ r} ∩ P*(x₀; A, -T)`.

*Why true.* This is `Thm1528FullSublevelCoverPoleStatement` (proved:
`thm1528FullSublevelCoverPole`) with the slab radius in place of the row radius. That proof
reads every row on its slab `[shiftStart, 0]`, which ends at the pole (`LimitRow.poleSolution`),
and applies the original-sequence cover
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover` to the
slab flows; its only use of the pole premise `IsGreatest (Z i).D.carrier (Z i).T` is to identify
the limit of the slab radii with the limit of the row radii
(`LimitRow.pole_min_curvatureRadius_le`). Here `r̃` is by definition the limit of the slab radii
(`selbrSlabRadius`, the curvature radius of the row read on `[shiftStart, 0]`), so that premise
is not needed; the cover is the source's for the subsequence `φ ∘ ψ` "that allows the definition
of `r̃`" (l.4934). The constants may here depend on all the data, which is weaker than the
source. -/
def Thm1560SlabRadiusSublevelCoverStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → Δ ≤ n + 2 →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times, ∃ rbar Cst : ℝ, 0 < rbar ∧ 0 ≤ Cst ∧
          ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
            ∃ c : Finset R.flow.SpaceTime,
              (c : Set R.flow.SpaceTime) ⊆ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase ∧
              (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
              ∀ z ∈ {z : R.flow.SpaceTime | (z.time : ℝ) < 0 ∧ Rad z ≤ (r : ℝ≥0∞)} ∩
                  R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
                ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
                  z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

variable (E) in
/-- **Child: Assumption 15.6 beyond the top codimension forces `r̃ = ∞`** (Bamler III,
`Aspt_working_ass`, l.4890; the source uses `Δ ≤ n + 2`, cf. the guard of
`Thm1528FullSublevelCoverPoleStatement`). If `n + 2 < Δ`, then under
`CanonicalSplittingRegularity n Δ` the slab radius is `∞` at every negative time.

*Why true.* For `n + 2 < Δ` both splitting indices `n + 3 - Δ` and `n + 1 - Δ` are `≤ 0`, so the
splitting alternative holds at every point (`isStronglySplit_of_nonpos`), and the assumption
says `r_Rm(p, T) ≥ ε r` at every point with `𝒩_p(r²) ≥ -Y` and window `[splittingStart, T]` in
the domain. If `n ≥ 2` this is false: on the round shrinking sphere `Sⁿ` on `[T - L, T]` the
Nash entropy is bounded below uniformly in the scale (by its shrinker entropy), while
`r_Rm(p, T) ≤ |Rm|(p, T)^{-1/2} < ∞` and `L` (hence `r`) is arbitrary; so the hypothesis is
vacuous. If `n = 1` the curvature of every row vanishes, every slab radius is `∞`
(as in `originalRadius_eq_top_of_dimension_le_one`), and so is their limit `r̃`. -/
def Thm1560SlabRadiusLargeDeltaStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → n + 2 < Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ z : R.flow.SpaceTime, (z.time : ℝ) < 0 → Rad z = ⊤

variable (E) in
/-- **Child: Lemma 15.9(b) on the regular part** (Bamler III, `Lem_limit_HK_bound`(b),
l.4652). For `x₀` at time `0` and `A, T ≥ 0` there is `C` such that for every
`q ∈ P*(x₀; A, -T)`, `r ∈ (0, 1]` and every time `t`, `|P*(q; r, -r², r²) ∩ ℛ_t|_{g_t} ≤ C rⁿ`.

*Why true.* `P*(x₀; A, -T) ⊆ P*(x₀; A, -(T + 2))` (`parabolicNeighborhood_mono`) and
`t_q - r² ≥ -T - 1 > -(T + 2)`, so Lemma 15.9(b) with `-(T + 2)` gives the bound on `ℛ*_t` with
`C = C(Y, A, T + 2)`: the P-star volume bound of Bamler I (Theorem 9.8) on the rows, with the
row Nash floor of `Prop_NN_variation_bound` (`thm1560RowNashFloorPStar`), passed to the limit
through the smooth convergence on `ℛ*`. On the limit `ℛ = ℛ*` (Bamler III `Cor_RRstar_RR`,
l.5264; Assumption 15.6 holds for `Δ = 1`, `canonicalSplittingRegularity_one`). -/
def Thm1560PStarCellSliceVolumeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0)
        (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times), ∃ Cv : ℝ, 0 ≤ Cv ∧
          ∀ q ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase, ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ 1 →
            ∀ (hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times) (t : ℝ),
              (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
                (((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
                  R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) ≤
                ENNReal.ofReal (Cv * (r : ℝ) ^ (Module.finrank ℝ E))

/-! ## Two small facts -/

/-- A set missing the slice `𝓜_t` has zero slice volume (finite subadditivity over no
pieces). -/
theorem thm1560_sliceVolume_eq_zero_of_inter_slice {I : Set ℝ} {𝓜 : Type u}
    [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (t : ℝ) (S : Set 𝓜)
    (h : S ∩ 𝓢.slice t = ∅) : 𝓢.sliceVolume t S = 0 := by
  refine le_antisymm ?_ bot_le
  have h0 := sliceVolume_finite_subadditive 𝓢 t (∅ : Finset 𝓜) (fun _ => ∅) S (by simp)
    (by rw [h]; exact empty_subset _)
  simpa using h0

theorem thm1560_rpow_mul_pow_eq {r : ℝ} (hr : 0 < r) (n k : ℕ) (e a : ℝ)
    (he : e + n + k = a) : r ^ e * (r ^ n * r ^ k) = r ^ a := by
  rw [← Real.rpow_natCast r n, ← Real.rpow_natCast r k, ← Real.rpow_add hr,
    ← Real.rpow_add hr, ← add_assoc, he]

/-! ## The assembly -/

/-- **`Thm1560SlabRadiusVolumeStatement` over the three children** (Bamler III,
`Lem_eta_r_on_RR`(a), l.4954–4958 and its proof, l.4983). -/
theorem thm1560SlabRadiusVolume_of_children {n Δ : ℕ}
    (hcov : Thm1560SlabRadiusSublevelCoverStatement.{u} E n Δ)
    (hbig : Thm1560SlabRadiusLargeDeltaStatement.{u} E n Δ)
    (hcell : Thm1560PStarCellSliceVolumeStatement.{u} E) :
    Thm1560SlabRadiusVolumeStatement.{u} E n Δ := by
  intro _ hn _ _ hΔ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x₀ hx₀ A Tm ε hε hbase
  classical
  let 𝓢 := thm1560Spacetime R.flow hI hIn hcompat
  by_cases hΔn : Δ ≤ n + 2
  swap
  · -- `Δ > n + 2`: the set is empty
    have htop := hbig hn hΔ (by omega) Y Z hlim φ R C hZ ψ Rad hRad
    have h0 : ∀ r : ℝ≥0, ∀ t : ℝ, 𝓢.sliceVolume t
        {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
          Rad x ≤ (r : ℝ≥0∞) ∧
          (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} = 0 := by
      intro r t
      refine thm1560_sliceVolume_eq_zero_of_inter_slice 𝓢 t _ ?_
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro x ⟨⟨hx0, -, hxr, -⟩, -⟩
      rw [htop _ hx0, top_le_iff] at hxr
      exact ENNReal.coe_ne_top hxr
    refine ⟨1, 0, one_pos, le_rfl, fun r _ _ => ⟨?_, fun t => ?_⟩⟩
    · exact ((lintegral_congr fun t => h0 r t).trans lintegral_zero).le.trans zero_le
    · exact (h0 r t).le.trans zero_le
  subst hn
  obtain ⟨rb, Cst, hrb, hCst, hcv⟩ :=
    hcov rfl hΔ hΔn Y Z hlim φ R C hZ ψ Rad hRad x₀ hx₀ A Tm ε hε hbase
  obtain ⟨Cv, hCv, hcl⟩ := hcell Y Z hlim φ R C hZ hI hIn hcompat x₀ hx₀ A Tm hbase
  refine ⟨min rb 1, 2 * Cst * Cv, lt_min hrb one_pos, by positivity, ?_⟩
  intro r hr0 hrle
  have hr : 0 < (r : ℝ) := hr0
  have hr1 : (r : ℝ) ≤ 1 := hrle.trans (min_le_right _ _)
  obtain ⟨c, hcP, hcard, hcover⟩ := hcv r ⟨hr, hrle.trans (min_le_left _ _)⟩
  have hsq : (((r ^ 2 : ℝ≥0)) : ℝ) = (r : ℝ) ^ 2 := NNReal.coe_pow r 2
  have hmem : ∀ q : R.flow.SpaceTime, (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times := by
    intro q
    have hq : (q.time : ℝ) ≤ 0 := (Set.ext_iff.mp hZ.2.1 _).1 q.time.2
    exact (Set.ext_iff.mp hZ.2.1 _).2 (show (q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ 0 by
      linarith [(r ^ 2 : ℝ≥0).coe_nonneg])
  let piece : R.flow.SpaceTime → Set R.flow.regularPart := fun q =>
    if hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times then
      ((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
        R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq
    else ∅
  have hpz : ∀ q, piece q = ((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
      R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) (hmem q) := fun q => dite_eq_left (hmem q)
  let E' : Set R.flow.regularPart :=
    {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
      Rad x ≤ (r : ℝ≥0∞) ∧ (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase}
  let B : ℝ := Cv * (r : ℝ) ^ (Module.finrank ℝ E)
  have hB : 0 ≤ B := mul_nonneg hCv (pow_nonneg hr.le _)
  have hpiece : ∀ q ∈ c, ∀ t : ℝ, 𝓢.sliceVolume t (piece q) ≤
      (Icc ((q.time : ℝ) - (r : ℝ) ^ 2) ((q.time : ℝ) + (r : ℝ) ^ 2)).indicator
        (fun _ => ENNReal.ofReal B) t := by
    intro q hq t
    by_cases ht : t ∈ Icc ((q.time : ℝ) - (r : ℝ) ^ 2) ((q.time : ℝ) + (r : ℝ) ^ 2)
    · rw [indicator_of_mem ht, hpz]
      exact hcl q (hcP hq) r hr0 hr1 (hmem q) t
    · rw [indicator_of_notMem ht]
      refine le_of_eq (thm1560_sliceVolume_eq_zero_of_inter_slice 𝓢 t _ ?_)
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro w ⟨hw, hwt⟩
      apply ht
      rw [hpz] at hw
      obtain ⟨hy, hu, -⟩ := hw
      have hwt' : (w.val.time : ℝ) = t := hwt
      have hy' : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ w.val.time := hy
      rw [hsq] at hy' hu
      exact ⟨hwt' ▸ hy', hwt' ▸ hu⟩
  have hopen : ∀ t, ∀ q ∈ c,
      IsOpen (((↑) : 𝓢.slice t → R.flow.regularPart) ⁻¹' piece q) := by
    intro t q _
    rw [hpz]
    exact isOpen_regular_slice_parabolicNeighborhood R.flow hI hIn hcompat q r (r ^ 2) (r ^ 2)
      (hmem q) t
  have hEcov : ∀ t, E' ∩ 𝓢.slice t ⊆ ⋃ q ∈ c, piece q := by
    rintro t w ⟨⟨hw0, -, hwr, hwP⟩, -⟩
    obtain ⟨q, hq, _hb, hwq⟩ := hcover w.val ⟨⟨hw0, hwr⟩, hwP⟩
    refine mem_iUnion₂.mpr ⟨q, hq, ?_⟩
    rw [hpz]
    exact hwq
  have hsum : ∀ t, 𝓢.sliceVolume t E' ≤ ∑ q ∈ c,
      (Icc ((q.time : ℝ) - (r : ℝ) ^ 2) ((q.time : ℝ) + (r : ℝ) ^ 2)).indicator
        (fun _ => ENNReal.ofReal B) t := fun t =>
    (sliceVolume_finite_subadditive 𝓢 t c piece E' (hopen t) (hEcov t)).trans
      (Finset.sum_le_sum fun q hq => hpiece q hq t)
  let e : ℝ := -(Module.finrank ℝ E : ℝ) - 2 + (Δ : ℝ) - ε
  have hcard' : (c.card : ℝ) ≤ Cst * (r : ℝ) ^ e := hcard
  constructor
  · refine (lintegral_mono hsum).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_finsetSum _ fun q _ => measurable_const.indicator measurableSet_Icc]
    have hterm : ∀ q ∈ c, (∫⁻ t, (Icc ((q.time : ℝ) - (r : ℝ) ^ 2)
        ((q.time : ℝ) + (r : ℝ) ^ 2)).indicator (fun _ => ENNReal.ofReal B) t) =
        ENNReal.ofReal (B * (2 * (r : ℝ) ^ 2)) := by
      intro q _
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul hB]
      congr 2
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (c.card : ℝ) * (B * (2 * (r : ℝ) ^ 2))
        ≤ Cst * (r : ℝ) ^ e * (B * (2 * (r : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = 2 * Cst * Cv * ((r : ℝ) ^ e * ((r : ℝ) ^ (Module.finrank ℝ E) * (r : ℝ) ^ 2)) := by
          ring
      _ = 2 * Cst * Cv * (r : ℝ) ^ ((Δ : ℝ) - ε) := by
          rw [thm1560_rpow_mul_pow_eq hr _ 2 e ((Δ : ℝ) - ε) (by simp only [e]; push_cast; ring)]
  · intro t
    refine (hsum t).trans ((Finset.sum_le_sum fun q _ => indicator_le_self _ _ t).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hX : 0 ≤ Cst * Cv * (r : ℝ) ^ ((Δ : ℝ) - 2 - ε) :=
      mul_nonneg (mul_nonneg hCst hCv) (Real.rpow_nonneg hr.le _)
    calc (c.card : ℝ) * B ≤ Cst * (r : ℝ) ^ e * B := mul_le_mul_of_nonneg_right hcard' hB
      _ = Cst * Cv * ((r : ℝ) ^ e * ((r : ℝ) ^ (Module.finrank ℝ E) * (r : ℝ) ^ 0)) := by
          simp only [B]; ring
      _ = Cst * Cv * (r : ℝ) ^ ((Δ : ℝ) - 2 - ε) := by
          rw [thm1560_rpow_mul_pow_eq hr _ 0 e ((Δ : ℝ) - 2 - ε)
            (by simp only [e]; push_cast; ring)]
      _ ≤ 2 * Cst * Cv * (r : ℝ) ^ ((Δ : ℝ) - 2 - ε) := by linarith

end RicciFlow.Bamler.Structure
