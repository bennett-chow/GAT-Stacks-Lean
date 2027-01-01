/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528NullEveryOfCover
import RicciFlow.Bamler.Structure.LimitRowWindowStarCoverGood

/-! # Theorem 15.28(b) for almost every time at `Δ = 1`: one parabolic piece

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28(b) (l.4996) for almost
every time, from (a) at `Δ = 1` (l.4991–4995) and `Lem_nu_Pstar_bound` (l.4668–4673).

* `thm1528NullSliceAE_piece`: for a radius `rad'` of a subsequence of the truncated rows
  (`truncRows`, which end at their poles), the set `𝒮*(rad') ∩ P*(x_∞; A, -T)` has
  `ν_{x_∞;s}`-null slices for almost every `s ∈ [-T, v]`, `v < 0`. Theorem 15.28(a) at the pole,
  `Δ = 1` (`thm1528StarCoverPoleOne`, `ε = 1/2`), the pole mass bound
  (`limitRowPoleParabolicMass`) and the almost-everywhere branch of
  `radius_zero_local_nullity_of_sublevel_covers` (`η = 1/2 < 1 = Δ`).

No `Thm1528CoverStatement`, radius transfer or `ℛ ⊆ ℛ*` statement is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal NNReal Topology

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **One piece of Theorem 15.28(b), almost every time, `Δ = 1`.** For a radius `rad'` of a
subsequence `φ ∘ ψ` of the truncated rows, almost every slice `s ∈ [-T, v]` (`v < 0`) of
`𝒮*(rad') ∩ P*(x_∞; A, -T)` is `ν_{x_∞;s}`-null. -/
theorem thm1528NullSliceAE_piece [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hn : Module.finrank ℝ E = n) {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {rad' : R.flow.SpaceTime → ℝ≥0∞}
    (hrad' : Thm1528IsFullRadius (truncRows Z) (φ ∘ ψ) R
      (thm1528SubseqCorrespondence (truncRows Z) φ R C ψ) rad')
    (a : ℝ) (x₀ : R.flow.SpaceTime) (hx₀ : (x₀.time : ℝ) = 0) (Tm : ℝ≥0)
    (haT : a < -(Tm : ℝ)) (hbase : (x₀.time : ℝ) - Tm ∈ R.times) (A : ℕ) {v : ℝ}
    (huv : -(Tm : ℝ) ≤ v) (hv : v < 0) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
      ∀ s : R.times, (s : ℝ) ∈ Icc (-(Tm : ℝ)) v → (s : ℝ) ∈ G →
        (R.conjugate.probability s : Measure (R.flow.Slice s))
          {y | (⟨s, y⟩ : R.flow.SpaceTime) ∈
              R.flow.parabolicNeighborhood x₀ (A : ℝ≥0) Tm 0 hbase ∧
            (⟨s, y⟩ : R.flow.SpaceTime) ∈ thm1528Star rad' a} = 0 := by
  classical
  have hZt : IsLimitRowSlabLimit (truncRows Z) φ R C := hZ
  have hZ' := isLimitRowSlabLimit_subseq hZt hψ
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' a
  obtain ⟨hlt', hS'⟩ := hN N le_rfl
  have hmem : ∀ x : ℝ, x ≤ 0 → x ∈ R.times := fun x hx => (Set.ext_iff.mp hZ.2.1 x).2 hx
  have hI : OrdConnected R.times := by rw [hZ.2.1]; exact ordConnected_Iic
  let U : Set R.flow.SpaceTime := R.flow.parabolicNeighborhood x₀ (A : ℝ≥0) Tm 0 hbase
  let ρ : R.flow.SpaceTime → ℝ≥0∞ := fun z => if z ∈ thm1528Star rad' a then 0 else ⊤
  have hρle : ∀ (z : R.flow.SpaceTime) (r : ℝ≥0),
      ρ z ≤ (r : ℝ≥0∞) ↔ z ∈ thm1528Star rad' a := by
    intro z r
    by_cases hz : z ∈ thm1528Star rad' a <;> simp [ρ, hz]
  have hρ0 : ∀ z : R.flow.SpaceTime, ρ z = 0 ↔ z ∈ thm1528Star rad' a := by
    intro z
    by_cases hz : z ∈ thm1528Star rad' a <;> simp [ρ, hz]
  obtain ⟨Cm, hCm, hm⟩ := limitRowPoleParabolicMass hlim hZ (a := -(Tm : ℝ) - 1)
    (u := -(Tm : ℝ)) (v := v) (σ := 1) (by linarith) huv hv one_pos
  obtain ⟨rb, Cs, hrb, hCs, hc⟩ := thm1528StarCoverPoleOne.{u} (E := E) hn Y (A : ℝ≥0) Tm
    (1 / 2) (by norm_num)
  have hUt : ∀ z ∈ U, -(Tm : ℝ) - 1 + 1 ≤ (z.time : ℝ) := by
    intro z hz
    obtain ⟨hzl, -, -⟩ := hz
    have : (x₀.time : ℝ) - Tm ≤ (z.time : ℝ) := hzl
    rw [hx₀] at this
    linarith
  obtain ⟨G, hG, hGc, hGnull⟩ := (radius_zero_local_nullity_of_sublevel_covers R.flow
    R.conjugate (n := n) (Δ := 1) (u := -(Tm : ℝ)) (v := v) hI
    (hmem _ (by linarith [Tm.coe_nonneg])) one_pos hrb hCs hCm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ρ U
    (fun q hq s hs r hr => by
      obtain ⟨hb, hle⟩ := hm q (hUt q hq) s hs r hr
      exact ⟨hb, by rwa [hn] at hle⟩)
    hUt
    (fun r hr => by
      obtain ⟨c, hcsub, hcard, hcov'⟩ := hc (truncRows Z)
        (fun j => (Z j).isGreatest_truncate) hlim (φ ∘ ψ) R _ hZ' a N hlt' hS' rad'
        (hrad' a N hlt' hS') haT x₀ hx₀ hbase r hr
      refine ⟨c, ?_, hcard, ?_⟩
      · intro q hq
        obtain ⟨hqstar, hqP⟩ := hcsub hq
        exact ⟨hqP, (hρle q r).2 hqstar⟩
      · intro z hz hzr
        exact hcov' z ⟨(hρle z r).1 hzr, hz⟩)).1
  refine ⟨G, hG, hGc, fun s hs hsG => ?_⟩
  have h := hGnull s hs hsG
  have heq : {y : R.flow.Slice s | (⟨s, y⟩ : R.flow.SpaceTime) ∈ U ∧
      ρ (⟨s, y⟩ : R.flow.SpaceTime) = 0} =
      {y | (⟨s, y⟩ : R.flow.SpaceTime) ∈ U ∧ (⟨s, y⟩ : R.flow.SpaceTime) ∈ thm1528Star rad' a} := by
    ext y
    exact and_congr_right fun _ => hρ0 _
  rwa [heq] at h

end RicciFlow.Bamler.Structure
