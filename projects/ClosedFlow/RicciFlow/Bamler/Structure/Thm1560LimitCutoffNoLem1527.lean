/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffWrapper

/-! # Lemma 15.27 on the limit at `Δ = 2` without the `Lem1527Statement` premise

Bamler III, arXiv:2009.03243v2, Lemma 15.16 (`Lem_tdrrm`, l.4741) and Lemma 15.27
(`Lem_eta_r_on_RR`, l.4952), as used in Claim 15.65 and in Theorem 15.50 (v).

`Thm1560LimitCutoffStatement` (`Thm1560BackwardNonSurvivorProof.lean`) carries a premise
`Lem1527Statement n Δ` that its proof does not use: `thm1560LimitCutoff_of_children` forwards
it to the radius child, `thm1560LimitRadius_of_children` forwards it to the volume child, and
`thm1560SlabRadiusVolume_of_children` discards it (`intro _ hn _ _ hΔ …`). The volume bound
comes from the slab-radius sublevel cover and Lemma 15.9(b) on the rows instead.

This file (add-only) restates the three nodes without that premise (primed names), copies the
three assembly proofs with the premise removed, and proves
`thm1560LimitCutoff'_of_chartTransfer`: the primed cutoff statement at `Δ = 2` over the single
open child `Thm1560RowBallChartTransferStatement`, wired as `thm1560LimitCutoff_of_chartTransfer`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statements without the `Lem1527Statement` premise -/

variable (E) in
/-- `Thm1560SlabRadiusVolumeStatement` without the unused `Lem1527Statement` premise. -/
def Thm1560SlabRadiusVolumeStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ (A Tm : ℝ≥0) (ε : ℝ), 0 < ε →
        ∀ hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times, ∃ rbar Cv : ℝ, 0 < rbar ∧ 0 ≤ Cv ∧
          ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ rbar →
            (∫⁻ t in R.times, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
                Rad x ≤ (r : ℝ≥0∞) ∧
                (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase}) ≤
              ENNReal.ofReal (Cv * (r : ℝ) ^ ((Δ : ℝ) - ε)) ∧
            ∀ t : ℝ, (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
              {x : R.flow.regularPart | ((x : R.flow.SpaceTime).time : ℝ) < 0 ∧ 0 < Rad x ∧
                Rad x ≤ (r : ℝ≥0∞) ∧
                (x : R.flow.SpaceTime) ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase} ≤
              ENNReal.ofReal (Cv * (r : ℝ) ^ ((Δ : ℝ) - 2 - ε))

variable (E) in
/-- `Thm1560LimitRadiusStatement` without the unused `Lem1527Statement` premise. -/
def Thm1560LimitRadiusStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
        ∃ Rad : R.flow.SpaceTime → ℝ≥0∞, Thm1560IsLimitRadius Z φ R C hI hIn hcompat Δ Rad

variable (E) in
/-- **Lemma 15.27 on the limit `R.flow`** (Bamler III, `Lem_eta_r_on_RR`, l.4952):
`Thm1560LimitCutoffStatement` without the unused `Lem1527Statement` premise. -/
def Thm1560LimitCutoffStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
        ∃ (C₀ : ℝ) (Rad : R.flow.SpaceTime → ℝ≥0∞) (η : ℝ → R.flow.regularPart → ℝ),
          0 < C₀ ∧ Thm1560IsLimitCutoff R hI hIn hcompat Δ C₀ Rad η

/-! ## The assemblies, copied with the premise removed -/

/-- `thm1560SlabRadiusVolume_of_children` without the `Lem1527Statement` premise. -/
theorem thm1560SlabRadiusVolume'_of_children {n Δ : ℕ}
    (hcov : Thm1560SlabRadiusSublevelCoverStatement.{u} E n Δ)
    (hbig : Thm1560SlabRadiusLargeDeltaStatement.{u} E n Δ)
    (hcell : Thm1560PStarCellSliceVolumeStatement.{u} E) :
    Thm1560SlabRadiusVolumeStatement'.{u} E n Δ := by
  intro _ hn _ hΔ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x₀ hx₀ A Tm ε hε hbase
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

/-- `thm1560LimitRadius_of_children` without the `Lem1527Statement` premise. -/
theorem thm1560LimitRadius'_of_children {n Δ : ℕ}
    (hpos : Thm1560SlabRadiusPosStatement.{u} E)
    (hcont : Thm1560SlabRadiusContinuousStatement.{u} E)
    (hlip : Thm1560SlabRadiusSliceLipschitzStatement.{u} E)
    (htime : Thm1560SlabRadiusTimeStatement.{u} E)
    (hunsc : Thm1560SlabRadiusUnscathedStatement.{u} E)
    (hsup : Thm1560SlabRadiusSuperlevelStatement.{u} E)
    (hvol : Thm1560SlabRadiusVolumeStatement'.{u} E n Δ) :
    Thm1560LimitRadiusStatement'.{u} E n Δ := by
  intro _ hn _ hΔ Y Z hlim φ R C hZ hI hIn hcompat
  obtain ⟨ψ, Rad, hRad⟩ := thm1560_exists_slabWindowRadius hlim hZ
  exact ⟨Rad, hpos Y Z hlim φ R C hZ ψ Rad hRad, hcont Y Z hlim φ R C hZ ψ Rad hRad,
    hlip Y Z hlim φ R C hZ ψ Rad hRad, htime Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad,
    hunsc Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad,
    hsup Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad,
    hvol hn hΔ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad⟩

/-- `thm1560LimitCutoff_of_children` without the `Lem1527Statement` premise. -/
theorem thm1560LimitCutoff'_of_children {n Δ : ℕ}
    (hrad : Thm1560LimitRadiusStatement'.{u} E n Δ)
    (hsm : Thm1560CutoffSmoothingStatement.{u})
    (htop : Thm1560RegularBeforePoleStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E) :
    Thm1560LimitCutoffStatement'.{u} E n Δ := by
  intro _ hn _ hCS Y Z hlim φ R C hZ hI hIn hcompat
  obtain ⟨Rad, hpos, hcont, hlip, ⟨Cn, hwl⟩, hunsc, hcpt, hvol⟩ :=
    hrad hn hCS Y Z hlim φ R C hZ hI hIn hcompat
  obtain ⟨C₀, hC₀, hsm'⟩ := hsm Cn
  have hη := hsm' R.flow hI hIn hcompat 0 (htop Y Z hlim φ R C hZ) Rad hcont hlip hwl
  choose! η hη using hη
  refine ⟨C₀, Rad, η, hC₀, thm1560LimitRadius_pos hstar hlim hZ hpos, hvol, fun r hr => ?_⟩
  obtain ⟨h01, hb1, hb2, hb3⟩ := hη r hr
  refine ⟨h01, hb1, hb2, hb3, ?_, ?_⟩
  · intro x₀ hx₀ A m hb t ht1 ht2
    let θ : ℝ≥0 := ⟨r / 2, by positivity⟩
    have hθ : 0 < θ := by
      change (0 : ℝ) < r / 2
      positivity
    have hK := hcpt x₀ hx₀ A m θ hθ hb t ht1 ht2
    have hRc : Continuous (fun z : (thm1560Spacetime R.flow hI hIn hcompat).slice t =>
        Rad z.val.val) := by
      refine hcont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) ?_
      intro z
      have hz : ((z.val.val.time : ℝ)) = t := z.2
      change ((z.val.val.time : ℝ)) < 0
      rw [hz]
      exact ht2
    refine ⟨closure {w : (thm1560Spacetime R.flow hI hIn hcompat).slice t | 0 < η r w.val ∧
      w.val.val ∈ R.flow.parabolicNeighborhood x₀ A m 0 hb}, ?_, ?_, subset_closure⟩
    · refine hK.of_isClosed_subset isClosed_closure (closure_mono ?_)
      intro z hz
      refine ⟨?_, hz.2⟩
      have hlt : ENNReal.ofReal (θ : ℝ) < ENNReal.ofReal r :=
        (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by change r / 2 < r; linarith)
      exact hlt.trans_le (hb1 _ hz.1).2
    · intro z hz
      exact closure_minimal (fun w hw => (hb1 _ hw.1).2)
        (isClosed_le continuous_const hRc) hz
  · intro γ W hmax hbelow
    obtain ⟨δ, hδ, hR⟩ := lem1527_worldline_entry (thm1560Spacetime R.flow hI hIn hcompat) 0
      (fun x => Rad x.val) hunsc γ W hmax hbelow r hr
    refine ⟨δ, hδ, fun t ht hlt => ?_⟩
    by_contra hne
    have hpos' : 0 < η r (γ t) := lt_of_le_of_ne (h01 _).1 (Ne.symm hne)
    obtain ⟨hT', hRr⟩ := hb1 _ hpos'
    exact absurd (hR t ht hlt hT') (not_lt.mpr hRr)

/-! ## The closed statement at `Δ = 2` -/

/-- **Lemma 15.27 on the limit `R.flow` at `Δ = 2`, without the `Lem1527Statement` premise**
(Bamler III, `Lem_eta_r_on_RR`, l.4952), over the row-ball chart transfer child. Same wiring as
`thm1560LimitCutoff_of_chartTransfer`. -/
theorem thm1560LimitCutoff'_of_chartTransfer {n : ℕ}
    (htr : Thm1560RowBallChartTransferStatement.{u} E) :
    Thm1560LimitCutoffStatement'.{u} E n 2 :=
  thm1560LimitCutoff'_of_children
    (thm1560LimitRadius'_of_children thm1560SlabRadiusPos thm1560SlabRadiusContinuous
      (thm1560SlabRadiusSliceLipschitz_of_continuous thm1560SlabRadiusContinuous)
      (thm1560SlabRadiusTime_of_continuous thm1560SlabRadiusContinuous)
      thm1560SlabRadiusUnscathed
      (thm1560SlabRadiusSuperlevel_of_volume (thm1560SlabRadiusSuperlevelVolume_closed htr))
      (thm1560SlabRadiusVolume'_of_children (thm1560SlabRadiusSublevelCover n 2)
        thm1560SlabRadiusLargeDelta_two
        (thm1560PStarCellSliceVolume_of_lowerBound nashSmallScaleLowerBound'_all)))
    thm1560CutoffSmoothing
    (thm1560RegularBeforePole_of_lowerBound nashSmallScaleLowerBound'_all)
    (limitRowRegularStar_of_lowerBound E nashSmallScaleLowerBound'_all)

end RicciFlow.Bamler.Structure
