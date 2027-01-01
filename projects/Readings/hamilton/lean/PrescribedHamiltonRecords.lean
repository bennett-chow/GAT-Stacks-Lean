/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic

/-! # First hitting times in the original Hamilton blow-up package

This companion uses the August library at geometry 8bd406e35c and Lean 4.29.0.
The book prescribes levels of the running scalar maximum. We choose the earliest time
of each level and construct the same HamiltonBlowupPointSelection used by the paper.
-/

set_option autoImplicit false

namespace HamiltonPaperRecords

open Filter Set
open scoped Topology

/-- On a compact spacetime slab the level set has a point with least time.
Every earlier value is strictly smaller than the level. -/
private theorem first_hit_on_slab {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {F : ℝ × M → ℝ} {V L : ℝ} (hV : 0 ≤ V)
    (hc : ContinuousOn F (Icc 0 V ×ˢ univ)) (hstart : ∀ x : M, F (0, x) < L)
    {z : M} (hend : L < F (V, z)) :
    ∃ (t : ℝ) (p : M), 0 < t ∧ t ≤ V ∧ F (t, p) = L ∧
      (∀ x : M, F (t, x) ≤ L) ∧ ∀ u ∈ Ico 0 t, ∀ x : M, F (u, x) < L := by
  let G := fun q : Icc 0 V × M => F (q.1.1, q.2)
  have hG : Continuous G :=
    hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.2, mem_univ _⟩)
  let S := {q : Icc 0 V × M | G q = L}
  have hclosed : IsClosed S := isClosed_eq hG continuous_const
  have hcurve {u : ℝ} (hu : u ≤ V) (x : M) :
      ContinuousOn (fun r => F (r, x)) (Icc 0 u) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨⟨hr.1, hr.2.trans hu⟩, mem_univ _⟩)
  obtain ⟨w, hw, hwL⟩ := intermediate_value_Icc hV (hcurve le_rfl z)
    ⟨(hstart z).le, hend.le⟩
  have hne : S.Nonempty := ⟨(⟨w, hw⟩, z), hwL⟩
  obtain ⟨q, hq, hleast⟩ := hclosed.isCompact.exists_isMinOn hne
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have hqL : F ((q.1 : ℝ), q.2) = L := hq
  have hpos : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.2.1 (by
    intro he
    exact (hstart q.2).ne (by simpa only [← he] using hqL))
  have hearly {u : ℝ} (hu : u ∈ Ico 0 (q.1 : ℝ)) (x : M) : F (u, x) < L := by
    by_contra! h
    obtain ⟨w, hw, hwL⟩ := intermediate_value_Icc hu.1 (hcurve (hu.2.le.trans q.1.2.2) x)
      ⟨(hstart x).le, h⟩
    have hmin : (q.1 : ℝ) ≤ w :=
      hleast (show (⟨w, hw.1, hw.2.trans (hu.2.le.trans q.1.2.2)⟩, x) ∈ S from hwL)
    exact (not_lt_of_ge hmin) (hw.2.trans_lt hu.2)
  refine ⟨q.1, q.2, hpos, q.1.2.2, hqL, ?_, fun _ hu x => hearly hu x⟩
  intro x
  by_contra! hmore
  obtain ⟨w, hw, hwL⟩ := intermediate_value_Ioo hpos.le (hcurve q.1.2.2 x) ⟨hstart x, hmore⟩
  exact (hearly ⟨hw.1.le, hw.2⟩ x).ne hwL

end HamiltonPaperRecords

namespace HamiltonPaperRecords

open Filter Set
open scoped Topology

private theorem first_record_sequence {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {F : ℝ × M → ℝ} {T : ℝ}
    (hcont : ∀ V < T, ContinuousOn F (Icc 0 V ×ˢ univ))
    (hunb : ∀ C : ℝ, ∃ v ∈ Ico 0 T, ∃ x : M, C < F (v, x))
    {L : ℕ → ℝ} (hinc : StrictMono L) (hL : Tendsto L atTop atTop)
    (hstart : ∀ x : M, F (0, x) < L 0) :
    ∃ (t : ℕ → ℝ) (p : ℕ → M), StrictMono t ∧ Tendsto t atTop (𝓝 T) ∧
      ∀ i, t i ∈ Ioo 0 T ∧ F (t i, p i) = L i ∧ (∀ x : M, F (t i, x) ≤ L i) ∧
        ∀ u ∈ Ico 0 (t i), ∀ x : M, F (u, x) < L i := by
  have hselect (i : ℕ) : ∃ (t : ℝ) (p : M), t ∈ Ioo 0 T ∧ F (t, p) = L i ∧
      (∀ x : M, F (t, x) ≤ L i) ∧ ∀ u ∈ Ico 0 t, ∀ x : M, F (u, x) < L i := by
    obtain ⟨v, hv, z, hz⟩ := hunb (L i)
    obtain ⟨t, p, ht0, htv, hp, hmax, hprev⟩ := first_hit_on_slab hv.1 (hcont v hv.2)
      (fun x => (hstart x).trans_le (hinc.monotone (Nat.zero_le i))) hz
    exact ⟨t, p, ⟨ht0, htv.trans_lt hv.2⟩, hp, hmax, hprev⟩
  choose t p ht hmark hmax hprev using hselect
  have hmono : StrictMono t := by
    intro i j hij
    by_contra! hji
    rcases hji.eq_or_lt with he | hlt
    · have h := hmax i (p j)
      rw [← he, hmark j] at h
      exact (hinc hij).not_ge h
    · have h := hprev i (t j) ⟨(ht j).1.le, hlt⟩ (p j)
      rw [hmark j] at h
      exact (hinc hij).not_gt h
  have htime : Tendsto t atTop (𝓝 T) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 0) (b := a)).prod
        (isCompact_univ (X := M))).image_of_continuousOn (hcont a ha) |>.bddAbove
      filter_upwards [hL.eventually (eventually_gt_atTop B)] with i hi
      by_contra! hti
      have hb : F (t i, p i) ≤ B :=
        hB ⟨(t i, p i), ⟨⟨(ht i).1.le, hti⟩, mem_univ _⟩, rfl⟩
      rw [hmark i] at hb
      exact hi.not_ge hb
    · intro a ha
      exact Eventually.of_forall fun i => (ht i).2.trans ha
  exact ⟨t, p, hmono, htime, fun i => ⟨ht i, hmark i, hmax i, hprev i⟩⟩

end HamiltonPaperRecords

namespace HamiltonPaperRecords

open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci
open DifferentialGeometry.Geometry.Curvature
open Filter Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M]

/-- First hits at prescribed scalar levels supply the original August Hamilton blow-up
package, with the exact requested scales, increasing marked times, and a strict earlier bound. -/
theorem first_hits_supply_hamilton_selection {T : ℝ} (hT : 0 < T)
    {g₀ : SmoothRiemannianMetric I M} (P : HamiltonFiniteTimeFlow (I := I) (M := M) g₀)
    (hD : P.D = RealTimeInterval.closedOpen 0 T hT)
    (hunb : hamiltonScalarBlowup (I := I) P)
    {L : ℕ → ℝ} (hinc : StrictMono L) (hL : Tendsto L atTop atTop) (hpos : 0 < L 0)
    (hstart : ∀ x : M, hamiltonScalar (I := I) P 0 x < L 0) :
    ∃ Q : HamiltonBlowup M, hamiltonBlowupPointSelection (I := I) P Q ∧
      (∀ i, hamiltonBlowupScale (I := I) P Q i = L i) ∧
      StrictMono Q.time ∧ Tendsto Q.time atTop (𝓝 T) ∧
      ∀ i u, u ∈ Ico 0 (Q.time i) → ∀ x : M, hamiltonScalar (I := I) P u x < L i := by
  let F := fun z : ℝ × M => hamiltonScalar (I := I) P z.1 z.2
  have hcont (V : ℝ) (hV : V < T) : ContinuousOn F (Icc 0 V ×ˢ univ) :=
    hamilton_scalar_slab_continuous_on (I := I) hT P hD V hV
  have hvalues (C : ℝ) : ∃ v ∈ Ico 0 T, ∃ x : M, C < F (v, x) := by
    obtain ⟨v, x, hv, hx⟩ := hunb C
    rw [hD] at hv
    exact ⟨v, hv, x, hx⟩
  obtain ⟨t, p, hmono, htT, hrecord⟩ := first_record_sequence hcont hvalues hinc hL hstart
  let Q : HamiltonBlowup M := ⟨p, t⟩
  have hscale (i : ℕ) : hamiltonBlowupScale (I := I) P Q i = L i := (hrecord i).2.1
  have hLpos (i : ℕ) : 0 < L i := hpos.trans_le (hinc.monotone (Nat.zero_le i))
  refine ⟨Q, ?_, hscale, hmono, htT, fun i u hu x => (hrecord i).2.2.2 u hu x⟩
  refine ⟨fun i => (hscale i).symm ▸ hLpos i, fun i => (hrecord i).1.1, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hD]
    exact ⟨(hrecord i).1.1.le, (hrecord i).1.2⟩
  · intro C
    have hprod : Tendsto (fun i => t i * L i) atTop atTop := htT.pos_mul_atTop hT hL
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hprod.eventually_ge_atTop C)
    exact ⟨N, fun i hi => by rw [hscale, mul_comm]; exact hN i hi⟩
  · intro i
    change (hamiltonBlowupScale (I := I) P Q i)⁻¹ *
      F (t i + 0 / hamiltonBlowupScale (I := I) P Q i, p i) = 1
    rw [hscale, zero_div, add_zero, (hrecord i).2.1, inv_mul_cancel₀ (hLpos i).ne']
  · intro i s x hl hr
    rw [hscale] at hl
    change -(L i * t i) ≤ s at hl
    have hl' : -(t i) ≤ s / L i := (le_div_iff₀ (hLpos i)).mpr (by nlinarith [hl])
    have hr' : s / L i ≤ 0 := div_nonpos_of_nonpos_of_nonneg hr (hLpos i).le
    have hu : t i + s / L i ∈ Icc 0 (t i) := ⟨by linarith, by linarith⟩
    have hbound : F (t i + s / L i, x) ≤ L i := by
      rcases hu.2.eq_or_lt with he | hlt
      · rw [he]
        exact (hrecord i).2.2.1 x
      · exact ((hrecord i).2.2.2 _ ⟨hu.1, hlt⟩ x).le
    change (hamiltonBlowupScale (I := I) P Q i)⁻¹ *
      F (t i + s / hamiltonBlowupScale (I := I) P Q i, x) ≤ 1
    rw [hscale, mul_comm, ← div_eq_mul_inv]
    exact (div_le_one (hLpos i)).2 hbound

end HamiltonPaperRecords
