/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverPole
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusVolumeProof

/-! # Proposition 15.26 for the slab radius (`Thm1560SlabRadiusSublevelCoverStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4945), for the radius `r̃` selected along `φ ∘ ψ`
(`Thm1560IsSlabWindowRadius`).

`thm1560SlabRadiusSublevelCover` proves `Thm1560SlabRadiusSublevelCoverStatement n Δ` with no
open children. The proof is that of `thm1528FullSublevelCoverPole` (the transport of the
original-sequence lemma
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover` to the
rows read on their slabs `[shiftStart, 0]`), with one change in the radius step:

* the slab radius `selbrSlabRadius Z R i x s` is *equal* to the curvature radius of the pole
  source `(Z i).poleSolution` at `(x, s)` (`selbrSlabRadius_eq_poleSolution`: both are `r_Rm`
  of the metric `t ↦ g_{Tᵢ + t}` on `[shiftStart, 0]`, the second after the model change, which
  does not change the radius, `curvatureRadius_modelChanged`);
* so the window clause `SelbrWindowConv` of `r̃` gives the convergence of the source radii to
  `r̃ z` directly, and the pole premise `IsGreatest (Z i).D.carrier (Z i).T` of
  `thm1528FullSublevelCoverPole`, used there only to compare slab and row radii, is not needed.

The general step `thm1560SlabSublevelCover_of_windowConv` is stated for any limit `(φ, C)` and is
applied to the subsequence `φ ∘ ψ` with the reindexed correspondence
(`isLimitRowSlabLimit_subseq`). Here the constants are chosen after all the data.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The slab radius is the radius of the pole source**: both are `r_Rm` of the translated
metric `t ↦ g_{Tᵢ + t}` on `[shiftStart, 0]`; the model change does not change it. -/
theorem selbrSlabRadius_eq_poleSolution [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (i : ℕ)
    (x : (Z i).M) (s : ℝ) :
    selbrSlabRadius Z R i x s =
      curvatureRadius (Z i).poleSolution (x : ModelChanged E (Z i).M) s := by
  rw [LimitRow.poleSolution, curvatureRadius_modelChanged]
  rfl

/-- **Proposition 15.26 from the window clause of the slab radius**, for a limit `(φ, C)`:
if along every window family converging to `z` the slab radii converge to `rad z`, then the
sublevel set `{t < 0, rad ≤ r} ∩ P*(x₀; A, -T)` is covered by `≤ C r^{-n-2+Δ-ε}` cells centred
in it. The proof of `thm1528FullSublevelCoverPole`, with the radius step through
`selbrSlabRadius_eq_poleSolution`. -/
theorem thm1560SlabSublevelCover_of_windowConv [NeZero (Module.finrank ℝ E)] {Δ : ℕ}
    (hΔ : CanonicalSplittingRegularity.{u} (Module.finrank ℝ E) Δ)
    (hΔn : Δ ≤ Module.finrank ℝ E + 2) {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y)
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (hZ : IsLimitRowSlabLimit Z φ R C) (rad : R.flow.SpaceTime → ℝ≥0∞)
    (hrad : ∀ (z : R.flow.SpaceTime) (a : ℝ) (M : ℕ), (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ X : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime,
        (R.flow.restrictSpaceTimeEquiv inter_subset_right (X none)).val = z →
        (limitRowWindowCorrespondence Z φ R C M a).PointConvergesWithin
          (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) →
        Tendsto (fun k => selbrSlabRadius Z R (φ (k + M)) (X (some k)).point.val
          ((X (some k)).time : ℝ)) atTop (𝓝 (rad z)))
    (x₀ : R.flow.SpaceTime) (hx₀ : (x₀.time : ℝ) = 0) (A Tm : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (hbase : (x₀.time : ℝ) - (Tm : ℝ) ∈ R.times) :
    ∃ rbar Cst : ℝ, 0 < rbar ∧ 0 ≤ Cst ∧
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) rbar →
        ∃ c : Finset R.flow.SpaceTime,
          (c : Set R.flow.SpaceTime) ⊆ R.flow.parabolicNeighborhood x₀ A Tm 0 hbase ∧
          (c.card : ℝ) ≤ Cst * (r : ℝ) ^ (-(Module.finrank ℝ E : ℝ) - 2 + (Δ : ℝ) - ε) ∧
          ∀ z ∈ {z : R.flow.SpaceTime | (z.time : ℝ) < 0 ∧ rad z ≤ (r : ℝ≥0∞)} ∩
              R.flow.parabolicNeighborhood x₀ A Tm 0 hbase,
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ R.times,
              z ∈ R.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb := by
  obtain ⟨r₀, C₀, hcover⟩ := hΔ.exists_continuous_eventual_originalRadius_sublevel_cover
  let q : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
    ((Y, ⟨1, mem_Ioi.mpr one_pos⟩), (A, Tm), ⟨ε, hε⟩)
  obtain ⟨hr₀, hC₀, hq⟩ := hcover q
  refine ⟨r₀ q, C₀ q, hr₀.1, (zero_lt_one.trans hC₀).le, ?_⟩
  intro r hr
  obtain ⟨hφ, hRt, -, hRb, hsing, -, -, hconv⟩ := id hZ
  obtain ⟨_, hsub⟩ := hsing
  obtain ⟨⟨t₀, ht₀⟩, p₀⟩ := x₀
  change t₀ = 0 at hx₀
  subst hx₀
  have hTinf : IsGreatest R.times 0 := ⟨ht₀, fun t ht => by rw [hRt] at ht; exact ht⟩
  have hI : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hHinf : R.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
    (hRb (Iic 0) subset_rfl).concentrated
  have hstart : Tendsto (fun i => (Z (φ i)).shiftStart) atTop atBot :=
    (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hφ.tendsto_atTop
  have hanchor : ∀ᶠ i in atTop, (0 : ℝ) - 1 ∈ (Z (φ i)).poleInterval.carrier :=
    Eventually.of_forall fun i => ⟨(Z (φ i)).thm1528Pole_shiftStart_lt_neg_one.le, by norm_num⟩
  have hN : ∀ᶠ i in atTop, -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy
      (Z (φ i)).poleSolution.base.metric
      ((Z (φ i)).shiftKernel : KernelFunction (ModelChanged E (Z (φ i)).M)) (0 - 1) 0
      ((Z (φ i)).p : ModelChanged E (Z (φ i)).M) :=
    Eventually.of_forall fun i => (Z (φ i)).pole_entropy
  have key := @hq (fun i => ModelChanged E (Z (φ i)).M) _ _ _ _ _ _
    (fun i => (Z (φ i)).poleInterval) (fun i => (Z (φ i)).poleSolution)
    (fun _ => ordConnected_Icc) (fun i => (Z (φ i)).pole_regular)
    (fun i => (Z (φ i)).pole_isRicciFlowOn)
    (fun i => ((Z (φ i)).shiftKernel : KernelFunction (ModelChanged E (Z (φ i)).M)))
    (fun i => (Z (φ i)).pole_isEvolvingHeatKernelOn) 0 (fun i => (Z (φ i)).isGreatest_pole)
    (fun i => ((Z (φ i)).p : ModelChanged E (Z (φ i)).M)) hanchor hN R.times R.flow hTinf p₀
    hI hHinf (thm1528_poleKernel_support R hTinf hsub p₀)
  -- the source family and the transport
  let Sd : Option ℕ → Set ℝ := fun o => o.elim R.times (fun i => (Z (φ i)).poleInterval.carrier)
  let G : ∀ o, MetricFlow.{u} (Sd o) := fun o => match o with
    | none => R.flow
    | some i => (Z (φ i)).poleFlow
  let e : ∀ o, AEFlowIsometry (G o) ((limitRowFamily Z φ R o).flow) := fun o => match o with
    | none => thm1528PoleAERefl R.flow
    | some i => (Z (φ i)).poleAEFlowIsometry
  have hSI : ∀ o, Sd o = (limitRowFamily Z φ R o).times := by
    intro o
    cases o <;> rfl
  obtain ⟨C', hC'd, hC'p⟩ := thm1528Pole_exists_transport C R.times hRt e hSI
  let νG : ∀ o, (G o).ConjugateHeatFlow := fun o => match o with
    | none => R.flow.conjugateHeatKernelOfGreatest hTinf p₀
    | some i => (Z (φ i)).poleConjugate
  have hνR : R.conjugate = R.flow.conjugateHeatKernelOfGreatest hTinf p₀ :=
    thm1528_conjugate_eq_poleKernel R hTinf hsub p₀
  have hcomp : ∀ o, (e o).iso.mapConjugateHeatFlow ((νG o).restrict _ (e o).subset_left) =
      ((limitRowFamily Z φ R o).conjugate).restrict _ (e o).subset_right := by
    intro o
    cases o with
    | none =>
      change (thm1528PoleAERefl R.flow).iso.mapConjugateHeatFlow
          ((R.flow.conjugateHeatKernelOfGreatest hTinf p₀).restrict _ subset_rfl) =
        R.conjugate.restrict _ subset_rfl
      rw [hνR]
      exact thm1528PoleAERefl_map R.flow _
    | some k => exact (Z (φ k)).poleAEFlowIsometry_map
  have hdist : ∀ a b : ℝ, Icc a b ⊆ R.times →
      (∀ᶠ i in atTop, Icc a b ⊆ (Z (φ i)).poleInterval.carrier) ∧
      Tendsto (fun i => (C'.restrictTime (inter_subset_left : R.times ∩ Icc a b ⊆ R.times)
        ).fDistanceWithin (some i) none (νG (some i)) (νG none) ∅) atTop (𝓝 0) := by
    intro a b hab
    have hab' : Icc a b ⊆ Iic (0 : ℝ) := hRt ▸ hab
    refine ⟨?_, hC'd (fun o => (limitRowFamily Z φ R o).conjugate) νG hcomp a b ?_⟩
    · filter_upwards [hstart.eventually_lt_atBot a] with k hk
      intro t ht
      exact ⟨(hk.trans_le ht.1).le, hab' ht⟩
    · have h := (hconv a b hab').2.2
      simpa only [empty_inter] using h
  have hR : ∀ z : R.flow.SpaceTime, (z.time : ℝ) < 0 →
      ∀ (t : ∀ i, (Z (φ i)).poleInterval.carrier) (x : ∀ i, ModelChanged E (Z (φ i)).M),
        C'.PointConvergesWithin
          (fun o => match o with | none => z.time | some i => t i)
          (fun o => match o with | none => z.point | some i => x i) ∅ →
        Tendsto (fun i => curvatureRadius (Z (φ i)).poleSolution (x i) (t i)) atTop
          (𝓝 (rad z)) := by
    intro z hz t x hpt
    have htt : Tendsto (fun i => ((t i : ℝ))) atTop (𝓝 (z.time : ℝ)) := hpt.1
    have hza : (z.time : ℝ) ∈ Ioo ((z.time : ℝ) - 1) 0 := ⟨by linarith, hz⟩
    obtain ⟨N₁, hN₁⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ ((z.time : ℝ) - 1)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (htt.eventually (isOpen_Ioo.mem_nhds hza))
    set a : ℝ := (z.time : ℝ) - 1 with ha
    set M : ℕ := max N₁ N₂ with hM
    obtain ⟨hlt, hS⟩ := hN₁ M (le_max_left _ _)
    have htW : ∀ i, M ≤ i → (t i : ℝ) ∈ Ioo a 0 :=
      fun i hi => hN₂ i ((le_max_right _ _).trans hi)
    have htE : ∀ i, M ≤ i → (t i : ℝ) ∈ Ioo (Z (φ i)).shiftStart 0 := fun i hi => by
      have h1 := hlt (i - M)
      rw [Nat.sub_add_cancel hi] at h1
      exact ⟨h1.trans (htW i hi).1, (htW i hi).2⟩
    let y : ∀ o, (limitRowFamily Z φ R o).flow.SpaceTime := fun o => match o with
      | none => z
      | some i => if h : (t i : ℝ) ∈ Ioo (Z (φ i)).shiftStart 0 then
          thm1528PoleAEImage (e (some i)) ⟨t i, x i⟩ h
        else Classical.choice (Z (φ i)).slabPair_spaceTime_nonempty
    have hy : ∀ i (hi : M ≤ i),
        y (some i) = thm1528PoleAEImage (e (some i)) ⟨t i, x i⟩ (htE i hi) :=
      fun i hi => dite_eq_left (htE i hi)
    have hC : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ :=
      hC'p _ _ ∅ hpt y ⟨z.time.2, rfl⟩
        (eventually_atTop.mpr ⟨M, fun i hi => ⟨htE i hi, hy i hi⟩⟩)
    have hCM := (Correspondence.pointConvergesWithin_reindex_add_iff C (fun o => (y o).time)
      (fun o => (y o).point) M).mpr hC
    have hmem : ∀ o : Option ℕ, ((y (o.map (fun k => k + M))).time : ℝ) ∈ Ioo a 0 := by
      intro o
      cases o with
      | none => exact hza
      | some k =>
        change ((y (some (k + M))).time : ℝ) ∈ Ioo a 0
        rw [hy _ (Nat.le_add_left M k)]
        exact htW _ (Nat.le_add_left M k)
    have hWin := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z φ R M)
      (C.reindex (Option.map (fun k => k + M))) (Ioo a 0)
      (fun o => (y (o.map (fun k => k + M))).time) hmem
      (fun o => (y (o.map (fun k => k + M))).point) ∅ hCM
    let W : ∀ o, (limitRowWindow Z φ R M a o).flow.SpaceTime := fun o =>
      ⟨⟨((y (o.map (fun k => k + M))).time : ℝ),
        ⟨⟨(limitRowTail Z φ R M o).subset (y (o.map (fun k => k + M))).time.2, hmem o⟩,
          (y (o.map (fun k => k + M))).time.2⟩⟩, (y (o.map (fun k => k + M))).point⟩
    have hR1 := hrad z a M hlt hS W rfl hWin
    apply (tendsto_add_atTop_iff_nat M).mp
    refine hR1.congr fun k => ?_
    change selbrSlabRadius Z R (φ (k + M))
      ((y (some (k + M))).point.val : (Z (φ (k + M))).M) ((y (some (k + M))).time : ℝ) = _
    rw [hy _ (Nat.le_add_left M k)]
    exact selbrSlabRadius_eq_poleSolution Z R _ _ _
  have hpast : (0 : ℝ) - (Tm : ℝ) - ((⟨ε, hε⟩ : Ioi (0 : ℝ)) : ℝ) ^ 2 ∈ R.times := by
    rw [hRt, mem_Iic]
    have := Tm.coe_nonneg
    change (0 : ℝ) - Tm - ε ^ 2 ≤ 0
    nlinarith [sq_nonneg ε]
  have hk : ((Module.finrank ℝ E + 2 - Δ : ℕ) : ℤ) = (Module.finrank ℝ E : ℤ) + 2 - Δ := by
    omega
  obtain ⟨c, hcQ, hcard, hcov⟩ := key C' hdist rad hR hpast r hr _ hk hbase
  refine ⟨c, fun w hw => (hcQ hw).2, ?_, hcov⟩
  have hkR : ((Module.finrank ℝ E + 2 - Δ : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) + 2 - Δ := by
    rw [Nat.cast_sub hΔn]
    push_cast
    ring
  rw [show -(Module.finrank ℝ E : ℝ) - 2 + (Δ : ℝ) - ε =
    -((Module.finrank ℝ E + 2 - Δ : ℕ) : ℝ) - ε by rw [hkR]; ring]
  exact hcard

/-- **`Thm1560SlabRadiusSublevelCoverStatement`** (Bamler III, `Prop_cover_sublevel_tdrrm`,
l.4931–4945, for the slab radius `r̃` of `φ ∘ ψ`): `thm1560SlabSublevelCover_of_windowConv`
for the subsequence `φ ∘ ψ` with the reindexed correspondence, whose window clause is the
defining property `Thm1560IsSlabWindowRadius` of `r̃`. -/
theorem thm1560SlabRadiusSublevelCover (n Δ : ℕ) :
    Thm1560SlabRadiusSublevelCoverStatement.{u} E n Δ := by
  intro _ hn hΔ hΔn Y Z hlim φ R C hZ ψ Rad hRad x₀ hx₀ A Tm ε hε hbase
  subst hn
  exact thm1560SlabSublevelCover_of_windowConv hΔ hΔn Z hlim (φ ∘ ψ) R
    (thm1528SubseqCorrespondence Z φ R C ψ) (isLimitRowSlabLimit_subseq hZ hRad.1) Rad
    (fun z => hRad.2 z) x₀ hx₀ A Tm ε hε hbase

end RicciFlow.Bamler.Structure
