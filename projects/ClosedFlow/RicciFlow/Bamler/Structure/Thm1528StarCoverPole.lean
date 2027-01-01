/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverPole
import RicciFlow.Bamler.Structure.Thm1528WindowChildrenClosed

/-! # Theorem 15.28(a) with centres in `𝒮*`, for rows ending at their pole

`Thm1528CoverStatement` puts the centres in `𝒮`, which needs the radius transfer
(`LimitRowWindowRadiusTransferStatement`, i.e. `ℛ ⊆ ℛ*`). For a consumer of the cover inside
the proof of `ℛ ⊆ ℛ*` (Bamler III `Thm_NN_in_limit` (c) via `Thm_SS_dimension_bound_limit`
(b)) that dependence is circular. This file states the sibling with centres in
`𝒮* = {r̃_Rm = 0}` and proves it for rows ending at their pole, unconditionally: Proposition
15.26 at the pole (`thm1528FullSublevelCoverPole`) on the subsequence of `Lem_tdrrm` (a)
(`thm1528RadiusSelection`), then recentring at points of `𝒮*`. -/

noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal NNReal Topology

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Proposition 15.26 on the window, rows ending at their pole** (`Δ ≤ n + 2`). -/
def Thm1528SublevelCoverPoleStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → Δ ≤ n + 2 →
  ∀ (Y : ℝ) (A Tm : ℝ≥0) (ε : ℝ), 0 < ε → ∃ rbar Cst : ℝ, 0 < rbar ∧ 0 ≤ Cst ∧
  ∀ (Z : ℕ → LimitRow.{u} E Y), (∀ i, IsGreatest (Z i).D.carrier (Z i).T) →
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
      a < -(Tm : ℝ) →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ hbase : (x₀.time : ℝ) - Tm ∈ R.times,
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
        ∃ c : Finset R.flow.SpaceTime,
          (c : Set R.flow.SpaceTime) ⊆ thm1528Sublevel rad a r ∩
            R.flow.parabolicNeighborhood x₀ A Tm 0 hbase ∧
          (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
          ∀ z ∈ thm1528Sublevel rad a r ∩ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
              z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

variable (E) in
/-- **Theorem 15.28(a), centres in `𝒮*`, rows ending at their pole** (`Δ ≤ n + 2`). As
`Thm1528CoverStatement` with the pole premise, and with the centres in
`𝒮* ∩ P*(x_∞; A, -T)` (`thm1528Star`) instead of `𝒮 ∩ 𝒮* ∩ P*(x_∞; A, -T)`. -/
def Thm1528StarCoverPoleStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → Δ ≤ n + 2 →
  ∀ (Y : ℝ) (A Tm : ℝ≥0) (ε : ℝ), 0 < ε → ∃ rbar Cst : ℝ, 0 < rbar ∧ 0 ≤ Cst ∧
  ∀ (Z : ℕ → LimitRow.{u} E Y), (∀ i, IsGreatest (Z i).D.carrier (Z i).T) →
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
      a < -(Tm : ℝ) →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
      ∀ hbase : (x₀.time : ℝ) - Tm ∈ R.times,
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
        ∃ c : Finset R.flow.SpaceTime,
          (c : Set R.flow.SpaceTime) ⊆ thm1528Star rad a ∩
            R.flow.parabolicNeighborhood x₀ A Tm 0 hbase ∧
          (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
          ∀ z ∈ thm1528Star rad a ∩ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
              z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Proposition 15.26 on the window, at the pole**: Proposition 15.26 at the pole on the
subsequence of `Lem_tdrrm` (a), whose radius agrees with every window radius. -/
theorem thm1528SublevelCoverPole (n Δ : ℕ) : Thm1528SublevelCoverPoleStatement.{u} E n Δ := by
  intro _ hn hΔ hΔn Y A Tm ε hε
  obtain ⟨rb, Cs, hrb, hCs, h⟩ := thm1528FullSublevelCoverPole.{u} (E := E) n Δ hn hΔ hΔn
    Y A Tm ε hε
  refine ⟨rb, Cs, hrb, hCs, ?_⟩
  intro Z hTZ hlim φ R C hZ a M hlt hS rad hrad haT x₀ hx₀ hbase r hr
  obtain ⟨ψ, C', -, hZ', rad', hrad', hagree⟩ :=
    thm1528RadiusExtension_of_selection thm1528RadiusSelection Y Z hlim φ R C hZ
  obtain ⟨c, hcsub, hcard, hcov⟩ := h Z hTZ hlim (φ ∘ ψ) R C' hZ' rad' hrad' x₀ hx₀ hbase r hr
  have hwin : ∀ z ∈ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase, (z.time : ℝ) < 0 →
      (z.time : ℝ) ∈ Ioo a 0 := by
    rintro z ⟨hzl, -, -⟩ hz0
    have hzl' : (x₀.time : ℝ) - Tm ≤ (z.time : ℝ) := hzl
    rw [hx₀] at hzl'
    exact ⟨by linarith, hz0⟩
  refine ⟨c, ?_, hcard, ?_⟩
  · intro q hq
    obtain ⟨⟨hq0, hqr⟩, hqP⟩ := hcsub hq
    have hqw := hwin q hqP hq0
    refine ⟨⟨hqw, ?_⟩, hqP⟩
    rw [hagree a M hlt hS rad hrad q hqw]
    exact hqr
  · rintro z ⟨⟨hzw, hzr⟩, hzP⟩
    refine hcov z ⟨⟨hzw.2, ?_⟩, hzP⟩
    rw [← hagree a M hlt hS rad hrad z hzw]
    exact hzr

/-- **Theorem 15.28(a), centres in `𝒮*`, at the pole, over Proposition 15.26 on the window.**
Apply Proposition 15.26 at `r / 3` and recentre each `P*(q; r/3)` meeting `𝒮* ∩ P*` at one of
its points (`parabolicNeighborhood_subset_of_overlap_of_le`). No radius transfer is used. -/
theorem thm1528StarCoverPole_of_sublevel {n Δ : ℕ}
    (hsub : Thm1528SublevelCoverPoleStatement.{u} E n Δ) :
    Thm1528StarCoverPoleStatement.{u} E n Δ := by
  intro _ hn hΔ hΔn Y A Tm ε hε
  obtain ⟨rb, Cs, hrb, hCs, h⟩ := hsub hn hΔ hΔn Y A Tm ε hε
  refine ⟨3 * rb, Cs / (3 : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε), by positivity,
    div_nonneg hCs (by positivity), ?_⟩
  intro Z hTZ hlim φ R C hZ a M hlt hS rad hrad haT x₀ hx₀ hbase r hr
  classical
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => (Set.ext_iff.mp hZ.2.1 x).2 hx
  have hle : ∀ w : R.flow.SpaceTime, (w.time : ℝ) ≤ 0 := fun w =>
    (Set.ext_iff.mp hZ.2.1 _).1 w.time.2
  have hr0 : 0 < (r : ℝ) := hr.1
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = (r : ℝ) / 3 := ⟨r / 3, by push_cast; ring⟩
  have hs0 : 0 < s := by rw [← NNReal.coe_pos, hs]; positivity
  obtain ⟨c, -, hcard, hcov⟩ := h Z hTZ hlim φ R C hZ a M hlt hS rad hrad haT x₀ hx₀ hbase s
    ⟨by rw [hs]; positivity, by rw [hs]; linarith [hr.2]⟩
  let P := R.flow.parabolicNeighborhood x₀ A Tm 0 hbase
  let T : R.flow.SpaceTime → Set R.flow.SpaceTime := fun q =>
    {y | y ∈ thm1528Star rad a ∩ P ∧ ∃ hb : (q.time : ℝ) - (s ^ 2 : ℝ≥0) ∈ R.times,
      y ∈ R.flow.parabolicNeighborhood q s (s ^ 2) (s ^ 2) hb}
  let f : R.flow.SpaceTime → R.flow.SpaceTime := fun q =>
    if hq : (T q).Nonempty then hq.some else q
  have hf : ∀ q, (T q).Nonempty → f q ∈ T q := fun q hq => by
    simp only [f, hq, ↓reduceDIte]
    exact hq.some_mem
  refine ⟨(c.filter fun q => (T q).Nonempty).image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact (hf q (Finset.mem_filter.mp hq).2).1
  · have h1 : (((c.filter fun q => (T q).Nonempty).image f).card : ℝ) ≤ c.card := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
    refine h1.trans (hcard.trans (le_of_eq ?_))
    rw [hs, Real.div_rpow hr0.le (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  · intro z hz
    obtain ⟨⟨hzt, hz0⟩, hzP⟩ := hz
    have hzs : z ∈ thm1528Sublevel rad a s ∩ P := ⟨⟨hzt, by rw [hz0]; exact bot_le⟩, hzP⟩
    obtain ⟨q, hqc, hb, hzq⟩ := hcov z hzs
    have hqT : (T q).Nonempty := ⟨z, ⟨⟨hzt, hz0⟩, hzP⟩, hb, hzq⟩
    obtain ⟨-, _hb', hfq⟩ := hf q hqT
    refine ⟨f q, Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hqc, hqT⟩),
      hmem _ (by linarith [hle (f q), (r ^ 2 : ℝ≥0).coe_nonneg]), ?_⟩
    refine parabolicNeighborhood_subset_of_overlap_of_le R.flow q (f q) s s (s ^ 2) (s ^ 2)
      (s ^ 2) (s ^ 2) r (r ^ 2) (r ^ 2) ?_ ?_ ?_ hb
      (hmem _ (by linarith [hle (f q), (s ^ 2 : ℝ≥0).coe_nonneg])) _
      ⟨f q, hfq, mem_parabolicNeighborhood_self R.flow (f q) s (s ^ 2) (s ^ 2) hs0 _⟩ hzq
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hs]
      nlinarith [sq_nonneg (r : ℝ)]
    · rw [← NNReal.coe_le_coe]
      push_cast
      rw [hs]
      nlinarith [sq_nonneg (r : ℝ)]

/-- **Theorem 15.28(a), centres in `𝒮*`, rows ending at their pole: unconditional.** -/
theorem thm1528StarCoverPole (n Δ : ℕ) : Thm1528StarCoverPoleStatement.{u} E n Δ :=
  thm1528StarCoverPole_of_sublevel (thm1528SublevelCoverPole n Δ)

/-- **Theorem 15.28(a), centres in `𝒮*`, rows ending at their pole, `Δ = 1`**, with the working
assumption discharged (`canonicalSplittingRegularity_one`): a space-time cover of
`𝒮* ∩ P*(x_∞; A, -T)` by at most `C r^{-n-1-ε}` neighbourhoods `P*(q; r)` centred in `𝒮*`.
Bamler III `Thm_SS_dimension_bound_limit` (a) at `Δ = 1`; it rests on no open assumption, so it
may feed (b) for almost every time (l.4996) without a cycle through Sections 16 and 17. -/
theorem thm1528StarCoverPoleOne [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hn : Module.finrank ℝ E = n) (Y : ℝ) (A Tm : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ rbar Cst : ℝ, 0 < rbar ∧ 0 ≤ Cst ∧
    ∀ (Z : ℕ → LimitRow.{u} E Y), (∀ i, IsGreatest (Z i).D.carrier (Z i).T) →
      Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
      ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
        (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
          (Iic (0 : ℝ))),
        IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
        (∀ j, (Z (φ (j + M))).shiftStart < a) →
        Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
        ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
        a < -(Tm : ℝ) →
        ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
        ∀ hbase : (x₀.time : ℝ) - Tm ∈ R.times,
        ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
          ∃ c : Finset R.flow.SpaceTime,
            (c : Set R.flow.SpaceTime) ⊆ thm1528Star rad a ∩
              R.flow.parabolicNeighborhood x₀ A Tm 0 hbase ∧
            (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-(n : ℝ) - 2 + ((1 : ℕ) : ℝ) - ε) ∧
            ∀ z ∈ thm1528Star rad a ∩ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
              ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
                z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb :=
  thm1528StarCoverPole.{u} (E := E) n 1 hn (canonicalSplittingRegularity_one n) (by omega)
    Y A Tm ε hε

variable (E) in
/-- **Child (Lane B; `Lem_tdrrm` (b) / Claim 15.17(a), direction (i)): `r̃_Rm = 0` off the
smooth set.** At a window time, a point of `R` whose window point is not in the smooth set of the
window correspondence (`𝒮*` of the window) has radius zero, for every window radius.

*Why true.* Contrapositive: if `rad z > 0` then the row curvature radii have a positive limit
along every window sequence converging to `z`, so the rows have bounded curvature on uniform
parabolic neighbourhoods, and Bamler II, Theorem 9.31 (chart realization of `𝔽`-convergence
under curvature bounds) gives smooth convergence near `z`, i.e. `z ∈ smoothSet`. -/
def LimitRowWindowStarRadiusZeroStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      ∀ (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
          (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial),
      ∀ rad : R.flow.SpaceTime → ℝ≥0∞, IsThm1528Radius Z φ R C M a rad →
      ∀ (z : R.flow.SpaceTime) (hsw : (z.time : ℝ) ∈ Ioo a 0),
        limitRowWindowPoint Z φ R M a z.time.2 hsw z.point ∉
          smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0)
            hS.ordConnected_times hIn hS.regularPartsCompatible' →
        rad z = 0

end RicciFlow.Bamler.Structure
