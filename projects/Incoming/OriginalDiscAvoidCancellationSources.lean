/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAvoidCancellation
import OriginalDiscIsoCompactSources

/-! # One normalized section on a full-measure open -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

open _root_.MeasureTheory

/-- One real combination works for every measure absolutely
continuous with respect to the reference. Its normalized squared
norm has the same local formula on every projective chart. -/
def nativeDiscFullSectionContract : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) {β L : Type*} [Fintype β] [Fintype L]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1), Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {N : ℕ}, 0 < N → ∀ (g : L → A) (hg : ∀ r, g r ∈ 𝒜 N)
      {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
      nativeDiscLocalValues m ε →
    ∀ (Ω : TopologicalSpace.Opens Y) [MeasurableSpace Ω] [BorelSpace Ω]
      (μ : Measure Ω) [SFinite μ], (∀ y, y ∈ Ω ↔ ∃ r, i (m y) ∈ Proj.basicOpen 𝒜 (g r)) →
    ∃ (a : L → ℝ) (q : Y → ℝ) (C : ℝ), 0 < C ∧ Continuous q ∧
      (∀ ν : Measure Ω, ν ≪ μ → ∀ᵐ x ∂ν, 0 < q x.val) ∧
      ∀ y, q y ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < q y → y ∈ Ω) ∧
        ∀ (b : β) (h : i (m y) ∈ Proj.basicOpen 𝒜 (v b)),
          let F := fun r => nativeDiscProjValue 𝒜 i (m y) (ε y) (hv b) h (hg r)
          let z := fun k => nativeDiscProjValue 𝒜 i (m y) (ε y) (hv b) h (hv k)
          0 < ∑ k, ‖z k‖ ^ 2 ∧
          q y = ‖∑ r, (a r : ℂ) * F r‖ ^ 2 / (C * (∑ k, ‖z k‖ ^ 2) ^ N)

open private disc_weight_change from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscProjNorm

private lemma single_weight_change {β L : Type*} [Fintype β] [Fintype L]
    (F G : L → ℂ) (z w : β → ℂ) (a : L → ℝ) (u : ℂ) (N : ℕ)
    (hu : u ≠ 0) (hf : ∀ r, F r = u ^ N * G r) (hz : ∀ k, z k = u * w k) :
    ‖∑ r, (a r : ℂ) * F r‖ ^ 2 / (∑ k, ‖z k‖ ^ 2) ^ N =
      ‖∑ r, (a r : ℂ) * G r‖ ^ 2 / (∑ k, ‖w k‖ ^ 2) ^ N := by
  let B := fun (H : L → ℂ) (_ _ : Unit) => ∑ r, (a r : ℂ) * H r
  have hb (i j) : B F i j = u ^ N * B G i j := by
    unfold B
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hf, mul_left_comm]
  simpa only [B, Fintype.sum_unique] using disc_weight_change (B F) (B G) z w u N hu hb hz

/-- First prove the transition and continuity laws for every
coefficient vector. This lets the selection ignore the choice of frame. -/
theorem native_disc_full_section : nativeDiscFullSectionContract 𝒜 := by
  intro M i β L _ _ v hv ha N hn g hg Y _ _ m ε _ hm Ω _ _ μ _ ho
  choose b hb using fun y => (native_disc_proj_cover 𝒜 v hv ha).1 (i (m y))
  let F := fun y r => nativeDiscProjValue 𝒜 i (m y) (ε y) (hv (b y)) (hb y) (hg r)
  let z := fun y k => nativeDiscProjValue 𝒜 i (m y) (ε y) (hv (b y)) (hb y) (hv k)
  let Q := fun (a : L → ℝ) y =>
    ‖∑ r, (a r : ℂ) * F y r‖ ^ 2 / (∑ k, ‖z y k‖ ^ 2) ^ N
  have hf (y r) : F y r ≠ 0 ↔ i (m y) ∈ Proj.basicOpen 𝒜 (g r) :=
    (native_disc_row_value 𝒜 i (m y) (ε y) (hv (b y)) (hb y) (hg r) hn).1
  have hz (y k) : z y k ≠ 0 ↔ i (m y) ∈ Proj.basicOpen 𝒜 (v k) :=
    (native_disc_row_value 𝒜 i (m y) (ε y) (hv (b y)) (hb y) (hv k) Nat.one_pos).1
  have ht (y) : 0 < ∑ k, ‖z y k‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨b y, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr ((hz y _).mpr (hb y))) 2⟩
  have he (a : L → ℝ) (y) (j : β) (h : i (m y) ∈ Proj.basicOpen 𝒜 (v j)) :
      let G := fun r => nativeDiscProjValue 𝒜 i (m y) (ε y) (hv j) h (hg r)
      let w := fun k => nativeDiscProjValue 𝒜 i (m y) (ε y) (hv j) h (hv k)
      0 < ∑ k, ‖w k‖ ^ 2 ∧ Q a y = ‖∑ r, (a r : ℂ) * G r‖ ^ 2 / (∑ k, ‖w k‖ ^ 2) ^ N := by
    intro G w
    have hw : w j ≠ 0 := (native_disc_row_value 𝒜 i (m y) (ε y) (hv j) h
      (hv j) Nat.one_pos).1.mpr h
    refine ⟨Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hw) 2⟩, ?_⟩
    apply single_weight_change (F y) G (z y) w a (z y j) N ((hz y j).mpr h)
    · exact fun r => (native_disc_row_value 𝒜 i (m y) (ε y) (hv (b y))
        (hb y) (hg r) hn).2 (hv j) h
    intro k
    simpa only [pow_one] using (native_disc_row_value 𝒜 i (m y) (ε y) (hv (b y))
      (hb y) (hv k) Nat.one_pos).2 (hv j) h
  have hc (a) : Continuous (Q a) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let j := b y
    let U := i ⁻¹ᵁ Proj.basicOpen 𝒜 (v j)
    obtain ⟨E, hd, hr⟩ := hm.2 U y (hb y)
    let G := fun r => i.app (Proj.basicOpen 𝒜 (v j))
      (Proj.awayToSection 𝒜 (v j) (Away.isLocalizationElem (hv j) (hg r)))
    let w := fun k => i.app (Proj.basicOpen 𝒜 (v j))
      (Proj.awayToSection 𝒜 (v j) (Away.isLocalizationElem (hv j) (hv k)))
    let s := fun x => ∑ r, (a r : ℂ) * E x (G r)
    let t := fun x => ∑ k, ‖E x (w k)‖ ^ 2
    have hs : ContinuousAt s y :=
      tendsto_finsetSum _ fun r _ => (continuousAt_const.mul (hd (G r))).tendsto
    have hd' : ContinuousAt t y :=
      tendsto_finsetSum _ fun k _ => ((hd (w k)).norm.pow 2).tendsto
    have hq (x) (hx : m x ∈ U) : 0 < t x ∧ Q a x = ‖s x‖ ^ 2 / t x ^ N := by
      simp only [t, s, hr x hx]
      exact he a x j hx
    apply ((hs.norm.pow 2).div (hd'.pow N)
      (pow_pos (hq y (hb y)).1 N).ne').congr_of_eventuallyEq
    filter_upwards [hm.1.continuousAt.eventually (U.isOpen.mem_nhds (hb y))] with x hx
    exact (hq x hx).2
  have hpos (a y) : 0 < Q a y ↔ ∑ r, (a r : ℂ) * F y r ≠ 0 := by
    unfold Q
    rw [lt_div_iff₀ (pow_pos (ht y) N), zero_mul]
    exact ⟨fun h heq => by simp [heq] at h, fun h => pow_pos (norm_pos_iff.mpr h) 2⟩
  have hm' (a : L → ℝ) : MeasurableSet {x : Ω | ∑ r, (a r : ℂ) * F x.val r = 0} := by
    have heq : {x : Ω | ∑ r, (a r : ℂ) * F x.val r = 0} = {x : Ω | Q a x.val ≤ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, ← not_lt, hpos, not_not]
    rw [heq]
    exact (isClosed_le ((hc a).comp continuous_subtype_val) continuous_const).measurableSet
  have hn' (x : Ω) : ∃ r, F x.val r ≠ 0 := by
    obtain ⟨r, hr⟩ := (ho x.val).mp x.property
    exact ⟨r, (hf x.val r).mpr hr⟩
  obtain ⟨a, hgood⟩ := native_disc_avoid_cancellation μ (fun x => F x.val) hn' hm'
  obtain ⟨D, hD⟩ := (isCompact_range (hc a)).bddAbove
  let C := |D| + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨a, fun y => Q a y / C, C, hC, (hc a).div_const C, ?_, ?_⟩
  · intro ν hν
    filter_upwards [hgood.filter_mono hν.ae_le] with x hx
    exact div_pos ((hpos a x.val).mpr hx) hC
  intro y
  have hle : Q a y ≤ C :=
    (hD (Set.mem_range_self y)).trans ((le_abs_self D).trans (lt_add_one _).le)
  have hnq : 0 ≤ Q a y := div_nonneg (sq_nonneg _) (pow_pos (ht y) N).le
  refine ⟨⟨div_nonneg hnq hC.le, (div_le_one hC).mpr hle⟩, ?_, ?_⟩
  · intro h
    rw [lt_div_iff₀ hC, zero_mul, hpos] at h
    apply (ho y).mpr
    by_contra! h'
    have heq (r) : F y r = 0 := not_ne_iff.mp (mt (hf y r).mp (h' r))
    exact h (by simp [heq])
  intro j hj G w
  refine ⟨(he a y j hj).1, ?_⟩
  change Q a y / C = _
  rw [(he a y j hj).2, div_div, mul_comm _ C]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_full_section))

end DifferentialGeometry.PDE.RicciFlow
end
