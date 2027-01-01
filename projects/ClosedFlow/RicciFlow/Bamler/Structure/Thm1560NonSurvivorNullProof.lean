/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SurvivorTransportProof
import RicciFlow.Bamler.Structure.Thm1560WindowNullProof

/-! # Non-survivors carry no kernel mass (Claim 15.65), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, l.5520–5572): "`ℛ_{t₁} ∖ S₁` and `ℛ_{t₂} ∖ S₂` have measure
zero" (l.5537–5571). This file proves the frozen child `Thm1560NonSurvivorNullStatement`
(`Thm1560NashConstancyProof.lean`) over Theorem 15.28(a),(b) inputs already named in the project
and one new child, the backward cutoff argument.

## Proof

Write `s₁ = 𝔱(z) - τ`, `s₂ = s' - τ`, `ν₁ = ν_{z;s₁}`, `S₁ ⊆ ℛ_{s₁}` the survivors until `s₂`.

* **Backward case `s' ≤ 𝔱(z)`.** This is the cutoff argument of the source
  (`Thm1560BackwardNonSurvivorNullStatement`, the new child).
* **Forward case `𝔱(z) < s'`.** Put `z' = z(s')`, `ν₂ = ν_{z';s₂}` and `S₂ ⊆ ℛ_{s₂}` the survivors
  back until `s₁`. This is the source's `eq_int_t1_int_t2`:
  1. `ν₂(ℛ_{s₂} ∖ S₂) = 0` by the backward case at `z'` (`z'` survives back until `𝔱(z)`);
  2. `ν₂(𝒮_{s₂}) = 0` (Theorem 15.28(b), `thm1528SingularSlice_isMeasureZero`), so by
     subadditivity `ν₂(S₂) = 1`;
  3. `ν₁(S₁) = ν₂(S₂)` (`thm1560SurvivorTransport` with `g = 1`, which is proved);
  4. `S₁` is open in its slice (`thm1560_isOpen_surv`, flow-box charts), so it is measurable and
     `ν₁(S₁ᶜ) = 1 - ν₁(S₁) = 0`. Since `ℛ_{s₁} ∖ S₁ ⊆ S₁ᶜ`, the claim follows.

## Results

* `thm1560_isOpen_surv`: the survivors between two negative times form an open set.
* `Thm1560BackwardNonSurvivorNullStatement`: the new child (backward non-survivors are null).
* `thm1560NonSurvivorNull_of_children`: the frozen statement over `Thm1528CoverStatement`,
  `Thm1528RadiusSelectionStatement` and the backward child.
* `thm1560NonSurvivorNull_of_leaves`: the same with Theorem 15.28(a) replaced by its deeper
  children (`thm1528Cover_of_full_selection_transfer`).

## Faithfulness notes

* The frozen statement is the source's conclusion in both directions; the source proves the
  backward one by the cutoff and the forward one by `eq_int_t1_int_t2`, as here.
* Only the forward case uses `ν(ℛ_s) = 1`, and only on the slice `s₂` of the later base point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The survivors are open -/

section Open

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **The survivors between two negative times are open in their slice.** For `I = (-∞, 0]`,
`σ₁, σ₂ < 0`, the points of `ℛ_{σ₁}` surviving until `σ₂` form an open subset of `𝒳_{σ₁}`:
around a survivor `y`, the flow-box chart (`thm1560_exists_flowBox`) over a time interval
containing `σ₁`, `σ₂` has an open slice image (left-accumulation time) of survivors. -/
theorem thm1560_isOpen_surv (hI0 : I = Iic 0) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {σ₁ σ₂ : ℝ} (h₁ : σ₁ ∈ I) (h10 : σ₁ < 0) (h20 : σ₂ < 0) :
    IsOpen (thm1560Surv F hI hIn hcompat h₁ σ₂) := by
  set 𝓢 := thm1560Spacetime F hI hIn hcompat with h𝓢
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ I := fun s h => by rw [hI0]; exact h
  have hIl : ∀ t ∈ I, ∃ s ∈ I, s < t := fun t ht => by
    rw [hI0] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hnhds : ∀ s : ℝ, s < 0 → I ∈ 𝓝 s := fun s h => by rw [hI0]; exact Iic_mem_nhds h
  have hacc₁ : IsLeftAccumulationTime I σ₁ := isLeftAccumulationTime_of_leftOpen hI hIl h₁
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  set w := thm1560SurvReg F hI hIn hcompat (⟨y, hy⟩ : thm1560Surv F hI hIn hcompat h₁ σ₂)
    with hwdef
  have hw2 : σ₂ ∈ 𝓢.survivalTimes w := thm1560_survReg_mem F hI hIn hcompat ⟨y, hy⟩
  have hw1 : σ₁ ∈ 𝓢.survivalTimes w := 𝓢.time_mem_survivalTimes w
  have hm : min σ₁ σ₂ ∈ 𝓢.survivalTimes w := by
    rcases min_choice σ₁ σ₂ with h | h <;> rw [h] <;> assumption
  have hM : max σ₁ σ₂ ∈ 𝓢.survivalTimes w := by
    rcases max_choice σ₁ σ₂ with h | h <;> rw [h] <;> assumption
  have hm0 : min σ₁ σ₂ < 0 := lt_of_le_of_lt (min_le_left _ _) h10
  have hM0 : max σ₁ σ₂ < 0 := max_lt h10 h20
  have hNm : 𝓢.survivalTimes w ∈ 𝓝 (min σ₁ σ₂) := by
    have h := thm1560_survivalTimes_mem_nhdsWithin hm
    rwa [nhdsWithin_eq_nhds.2 (hnhds _ hm0)] at h
  have hNM : 𝓢.survivalTimes w ∈ 𝓝 (max σ₁ σ₂) := by
    have h := thm1560_survivalTimes_mem_nhdsWithin hM
    rwa [nhdsWithin_eq_nhds.2 (hnhds _ hM0)] at h
  obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.1 hNm
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 (inter_mem hNM (Iio_mem_nhds hM0))
  have hlo := hεb (show min σ₁ σ₂ - ε / 2 ∈ Metric.ball (min σ₁ σ₂) ε by
    rw [Real.ball_eq_Ioo]; constructor <;> linarith)
  have hhi := hδb (show max σ₁ σ₂ + δ / 2 ∈ Metric.ball (max σ₁ σ₂) δ by
    rw [Real.ball_eq_Ioo]; constructor <;> linarith)
  set lo := min σ₁ σ₂ - ε / 2 with hlodef
  set hi := max σ₁ σ₂ + δ / 2 with hhidef
  have hlo1 : lo < σ₁ := by linarith [min_le_left σ₁ σ₂]
  have hlo2 : lo < σ₂ := by linarith [min_le_right σ₁ σ₂]
  have hhi1 : σ₁ < hi := by linarith [le_max_left σ₁ σ₂]
  have hhi2 : σ₂ < hi := by linarith [le_max_right σ₁ σ₂]
  have hhi0 : hi < 0 := hhi.2
  have hJI : Ioo lo hi ⊆ I := fun r hr => hmem r (by linarith [hr.2])
  obtain ⟨c, base, hct, hbt, hbs, hcs, q₀, hq₀⟩ :=
    thm1560_exists_flowBox hI hIn hcompat w hJI hlo hhi.1
  have hJ₁ : σ₁ ∈ Ioo lo hi := ⟨hlo1, hhi1⟩
  have hJ₂ : σ₂ ∈ Ioo lo hi := ⟨hlo2, hhi2⟩
  have hc₁ : σ₁ ∈ c.times := hct ▸ hJ₁
  have hbase : ∀ q, c.toSpaceTime (q, ⟨σ₁, hc₁⟩) = (base q : F.SpaceTime) := by
    intro q
    rw [hcs]
    have h := 𝓢.survivalPoint_time (base q)
    have ht' : 𝓢.time (base q) = σ₁ := hbt q
    rw [ht'] at h
    rw [h]
  refine ⟨range (c.slice ⟨σ₁, hc₁⟩), ?_,
    (c.isOpenEmbedding_slice_of_leftAccumulation ⟨σ₁, hc₁⟩ hacc₁).isOpen_range, q₀, ?_⟩
  · rintro _ ⟨p, rfl⟩
    have hmp : (⟨⟨σ₁, h₁⟩, c.slice ⟨σ₁, hc₁⟩ p⟩ : F.SpaceTime) ∈ F.regularPart := by
      have h := hbase p
      change (⟨⟨σ₁, h₁⟩, c.slice ⟨σ₁, hc₁⟩ p⟩ : F.SpaceTime) = _ at h
      rw [h]
      exact (base p).2
    refine ⟨hmp, ?_⟩
    have hb : (⟨_, hmp⟩ : F.regularPart) = base p := Subtype.ext (hbase p)
    rw [hb]
    exact hbs p hJ₂
  · exact thm1560_point_eq_of_mk_eq ((hbase q₀).trans (congrArg Subtype.val hq₀))

end Open

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The backward child -/

variable (E) in
/-- **Child: backward non-survivors carry no `ν`-mass** (Bamler III, proof of Claim 15.65,
l.5549–5570). In the setting of `Thm1560NonSurvivorNullStatement`, if `z ∈ ℛ` survives until
an **earlier or equal** time `s' ≤ 𝔱(z)` and `𝔱(z) - τ`, `s' - τ` lie in `(a, 0)`, then the points
of `ℛ_{𝔱(z) - τ}` which do not survive back until `s' - τ` are `ν_{z; 𝔱(z) - τ}`-null.

*Why true.* This is the source's cutoff argument on the later slice `t₂ = 𝔱(z) - τ`, with
`t₁ = s' - τ`, `γ` the worldline of `z` on `[t₁ + τ, t₂ + τ]` and
`K(γ(𝔱(y) + τ); y) = (4πτ)^{-n/2} e^{-f(y)}`, so `ν_{z;t₂} = (4πτ)^{-n/2} e^{-f} dg_{t₂}` on
`ℛ_{t₂}` (Bamler II, Theorem 9.12(f)). By `eq_K_dt_invariant` (`Thm1560KernelIdentity`)
`∂_𝔱 f = 0`, and by `Ric = 0` (`Thm1560RicciFlatOn`) `∂_𝔱 dg = 0` on `ℛ_{(a,0)}`. For `F < ∞`,
`{f ≤ F} ⊂ P*(x_∞; A, t₂)` for large `A` (Lemma 15.12-type kernel bounds), and Lemma 15.27(a),(b)
(`Lem1527Statement`, with `Δ ≥ 3`) give `∫_{t₁}^{t₂} ∫_{{f ≤ F}} |∂_𝔱 η_r| dg_t dt ≤ C* r^{.5}`.
Every backward worldline from `ℛ_{t₂} ∖ S₂` leaves `{η_r > 0}` before it ceases to exist
(Lemma 15.27(b6)), so by integrating `∂_𝔱(e^{-f} η_r)` along worldlines (Fubini in flow-box
charts) the `e^{-f} dg`-mass of `{f ≤ F} ∩ (ℛ_{t₂} ∖ S₂)` is `lim_{r → 0}` of a quantity
bounded by `e^{-min f} C* r^{.5}`, hence zero; let `F → ∞`. The case `s' = 𝔱(z)` is trivial
(every point survives until its own time). -/
def Thm1560BackwardNonSurvivorNullStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  Lem1527Statement.{u, u} n Δ → CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → Thm1560KernelIdentity R.flow a →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
        (z : R.flow.regularPart) (τ s' : ℝ) (hτ : 0 < τ),
        s' ∈ (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes z →
        a < ((z : R.flow.SpaceTime).time : ℝ) - τ → a < s' - τ →
        ((z : R.flow.SpaceTime).time : ℝ) < 0 → s' < 0 →
        s' ≤ ((z : R.flow.SpaceTime).time : ℝ) →
        ∀ hs : ((z : R.flow.SpaceTime).time : ℝ) - τ ∈ R.times,
          thm1560NashMeasure R.flow z hτ hs
            (regularSlice R.flow ⟨_, hs⟩ \ thm1560Survivors R.flow hI hIn hcompat z τ s' hs) = 0

/-! ## The headline -/

/-- **Non-survivors carry no `ν`-mass (`Thm1560NonSurvivorNullStatement`), over its children.**
Backward case: `Thm1560BackwardNonSurvivorNullStatement`. Forward case, `z' = z(s')`: the
survivors `S₂` of `ℛ_{s' - τ}` back until `𝔱(z) - τ` have full `ν_{z'}`-mass (backward case at
`z'` and `ν(𝒮_{s' - τ}) = 0`, `thm1528SingularSlice_isMeasureZero`), the survivor transport
with `g = 1` (`thm1560SurvivorTransport`) gives `ν_z(S₁) = ν_{z'}(S₂) = 1`, and `S₁` is open
(`thm1560_isOpen_surv`), so its complement is `ν_z`-null. -/
theorem thm1560NonSurvivorNull_of_children {n Δ : ℕ}
    (hcov : Thm1528CoverStatement.{u} E n Δ) (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (hback : Thm1560BackwardNonSurvivorNullStatement.{u} E n Δ) :
    Thm1560NonSurvivorNullStatement.{u} E n Δ := by
  intro _ hn _ hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK hI hIn hcompat z τ s' hτ
    hsz hza hsa hz0 hs0 hs
  rcases le_or_gt s' ((z : R.flow.SpaceTime).time : ℝ) with hle | hgt
  · exact hback hn hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK hI hIn hcompat z τ s' hτ
      hsz hza hsa hz0 hs0 hle hs
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat with h𝓢
  have hI0 : R.times = Iic 0 := hZ.2.1
  set z' := 𝓢.survivalPoint z s' with hz'def
  have hsurv := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_survivalPoint hsz
  have hz't : ((z' : R.flow.SpaceTime).time : ℝ) = s' := 𝓢.time_survivalPoint hsz
  have hback' : ((z : R.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes z' := by
    obtain ⟨γ, hγ, hγx, hγw⟩ := hsurv
    refine ⟨z, γ, ?_, ?_, hγx⟩
    · change 𝓢.IsWorldlineOn γ
        (uIcc ((z' : R.flow.SpaceTime).time : ℝ) (z : R.flow.SpaceTime).time)
      rw [hz't, uIcc_comm]
      exact hγ
    · change γ ((z' : R.flow.SpaceTime).time : ℝ) = _
      rw [hz't]
      exact hγw
  have hs' : ((z' : R.flow.SpaceTime).time : ℝ) - τ ∈ R.times := by
    exact (Set.ext_iff.1 hI0 _).2 (mem_Iic.2 (by linarith))
  set ν₁ := thm1560NashMeasure R.flow z hτ hs with hν₁
  set ν₂ := thm1560NashMeasure R.flow z' hτ hs' with hν₂
  set S₁ := thm1560Survivors R.flow hI hIn hcompat z τ s' hs with hS₁
  set S₂ := thm1560Survivors R.flow hI hIn hcompat z' τ ((z : R.flow.SpaceTime).time : ℝ) hs'
    with hS₂
  have hP₁ : IsProbabilityMeasure ν₁ := by
    rw [hν₁, thm1560NashMeasure]; infer_instance
  have hP₂ : IsProbabilityMeasure ν₂ := by
    rw [hν₂, thm1560NashMeasure]; infer_instance
  -- backward non-survivors from `z'`
  have hN₂ : ν₂ (regularSlice R.flow ⟨_, hs'⟩ \ S₂) = 0 :=
    hback hn hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK hI hIn hcompat z' τ
      ((z : R.flow.SpaceTime).time : ℝ) hτ hback' (by rw [hz't]; exact hsa) hza
      (by rw [hz't]; exact hs0) hz0 (by rw [hz't]; exact hgt.le) hs'
  -- the singular slice is null
  have hsing : ν₂ {y | (⟨⟨_, hs'⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} = 0 := by
    have hts : (⟨((z' : R.flow.SpaceTime).time : ℝ) - τ, hs'⟩ : R.times) <
        (z' : R.flow.SpaceTime).time := by
      change ((z' : R.flow.SpaceTime).time : ℝ) - τ < (z' : R.flow.SpaceTime).time
      linarith
    exact thm1528SingularSlice_isMeasureZero hcov hsel hn hCS h3 hlim hZ
      ⟨_, hs'⟩ (by change ((z' : R.flow.SpaceTime).time : ℝ) - τ < 0; linarith) _ hts
      (z' : R.flow.SpaceTime).point
  -- full mass of `S₂`
  have hS₂one : ν₂ S₂ = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = ν₂ univ := measure_univ.symm
      _ ≤ ν₂ ((regularSlice R.flow ⟨_, hs'⟩ \ S₂ ∪
            {y | (⟨⟨_, hs'⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}) ∪ S₂) := by
          refine measure_mono fun y _ => ?_
          by_cases hy : y ∈ S₂
          · exact Or.inr hy
          · by_cases hr : (⟨⟨_, hs'⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart
            · exact Or.inl (Or.inl ⟨hr, hy⟩)
            · exact Or.inl (Or.inr hr)
      _ ≤ ν₂ (regularSlice R.flow ⟨_, hs'⟩ \ S₂ ∪
            {y | (⟨⟨_, hs'⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}) + ν₂ S₂ :=
          measure_union_le _ _
      _ ≤ (ν₂ (regularSlice R.flow ⟨_, hs'⟩ \ S₂) +
            ν₂ {y | (⟨⟨_, hs'⟩, y⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart}) + ν₂ S₂ := by
          gcongr
          exact measure_union_le _ _
      _ = ν₂ S₂ := by rw [hN₂, hsing, zero_add, zero_add]
  -- transport with `g = 1`
  have hT := thm1560SurvivorTransport.{u} hn hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK
    hI hIn hcompat z τ s' hτ hsz hza hsa hz0 hs0 (fun _ => (1 : ℝ)) hs hs'
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hT
  have hS₁one : ν₁ S₁ = 1 := by
    have h : ν₁.real S₁ = 1 := by
      rw [hT, measureReal_def, hS₂one, ENNReal.toReal_one]
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
    exact h
  -- `S₁` is open, hence measurable
  have hX : MeasurableSet S₁ :=
    (thm1560_isOpen_surv hI0 hI hIn hcompat hs (by linarith) (by linarith)).measurableSet
  refine measure_mono_null (fun y hy => hy.2) ?_
  exact (prob_compl_eq_zero_iff hX).2 hS₁one

/-- **`Thm1560NonSurvivorNullStatement` over the deepest named Theorem 15.28 children**:
Theorem 15.28(a) is `thm1528Cover_of_full_selection_transfer`. -/
theorem thm1560NonSurvivorNull_of_leaves {n Δ : ℕ}
    (hfull : Thm1528FullSublevelCoverStatement.{u} E n Δ)
    (hsel : Thm1528RadiusSelectionStatement.{u} E)
    (htr : LimitRowWindowRadiusTransferStatement.{u} E)
    (hback : Thm1560BackwardNonSurvivorNullStatement.{u} E n Δ) :
    Thm1560NonSurvivorNullStatement.{u} E n Δ :=
  thm1560NonSurvivorNull_of_children (thm1528Cover_of_full_selection_transfer hfull hsel htr)
    hsel hback

end RicciFlow.Bamler.Structure
