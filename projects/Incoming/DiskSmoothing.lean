/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import AxisSmoothingInputs

/-! # The smoothing envelope for the prescribed crossing equations -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential

open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "vol" => riemannianVolumeMeasure II G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold

local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

open Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem fill_slots {m : ℕ} (I : Finset ι) (j : ι → Fin m) (inj : Set.InjOn j (I : Set ι)) :
    ∃ e : Fin m ↪ (ι ⊕ Fin m), ∀ i k, e k = Sum.inl i ↔ i ∈ I ∧ j i = k := by
  classical
  let f := fun k : Fin m =>
    if h : ∃ i ∈ I, j i = k then Sum.inl h.choose else Sum.inr k
  have left (i k) : f k = Sum.inl i ↔ i ∈ I ∧ j i = k := by
    unfold f
    split
    next h =>
      rw [Sum.inl.injEq]
      constructor
      · rintro rfl
        exact h.choose_spec
      · rintro ⟨hi, hk⟩
        exact inj h.choose_spec.1 hi (h.choose_spec.2.trans hk.symm)
    next h => exact iff_of_false (by simp) (fun H => h ⟨i, H⟩)
  have right (k l) (he : f k = Sum.inr l) : k = l := by
    unfold f at he
    split at he
    · contradiction
    · exact Sum.inr.inj he
  refine ⟨⟨f, ?_⟩, left⟩
  intro k l h
  cases e : f l with
  | inr i => exact (right k i (h.trans e)).trans (right l i e).symm
  | inl i => exact ((left i k).mp (h.trans e)).2.symm.trans ((left i l).mp e).2

private theorem number_disks {Z : Type*} [MeasurableSpace Z] {m : ℕ}
    {μ : Measure Z} {A : Type*} [Fintype A] (n : A → ℕ) (φ : A → (Fin m → ℂ) → Z)
    (bound : μ ≤ ∑ i, n i • (polydiskArea (Fin m)).map (φ i)) :
    ∃ (N : ℕ) (k : Fin N → A), μ ≤ ∑ i, (polydiskArea (Fin m)).map (φ (k i)) := by
  let T := Σ i, Fin (n i)
  let e := (Fintype.equivFin T).symm
  let ν := fun i => (polydiskArea (Fin m)).map (φ i)
  refine ⟨Fintype.card T, fun j => (e j).1, bound.trans_eq ?_⟩
  change (∑ i, n i • ν i) = ∑ j, ν (e j).1
  rw [Equiv.sum_comp e (fun t : T => ν t.1), Fintype.sum_sigma]
  simp

/-- Fill unused coordinates with separate dummy factors of exponent zero,
never dropping a nonzero discrepancy. Absorb the chart constants by
finite repetition before invoking the joint crossing estimate. -/
theorem disk_smoothing {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ : Measure Z) (m : ℕ) (t : Z → ι → ℝ)
    (a : ι → ℝ) (b : Z → ℝ) (δ : ℕ → ℝ) (ct : ∀ i, Continuous fun x => t x i)
    (ha : ∀ i, -1 < a i) (cb : Continuous b) (hb : ∀ x, 0 < b x)
    (hδ : ∀ j, δ j ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    (localData : ∀ x, SectionDisk μ t m x) :
    HasKltSmoothing μ (fun j x => b x * ∏ i, (t x i + δ j) ^ a i)
      (fun x => b x * ∏ i, t x i ^ a i) := by
  classical
  unfold SectionDisk at localData
  choose W φ n s j u op mem meas dom cont inj yes no using localData
  obtain ⟨T, cov⟩ := isCompact_univ.elim_finite_subcover W op
    (fun x _ => mem_iUnion.mpr ⟨x, mem x⟩)
  have bound : μ ≤ ∑ i : T, n i • (polydiskArea (Fin m)).map (φ i) := by
    apply Measure.le_iff.mpr
    intro D hD
    rw [Measure.finsetSum_apply]
    have sub : D ⊆ ⋃ i : T, D ∩ W i := by
      intro x hx
      obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (cov (mem_univ x))
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx, hi'⟩
    refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Measure.restrict_apply hD]
    exact dom i D
  obtain ⟨N, k, cover⟩ := number_disks (fun i : T => n i) (fun i => φ i) bound
  let p := fun l => (k l).val
  let e := Fintype.equivFin (ι ⊕ Fin m)
  let α := Sum.elim a (fun _ : Fin m => (0 : ℝ))
  let r := Sum.elim (fun i x => t x i) (fun (_ : Fin m) (_ : Z) => (1 : ℝ))
  have aok (i) : -1 < α i := by cases i with
    | inl i => exact ha i
    | inr _ => exact neg_one_lt_zero
  have cok (i) : Continuous (r i) := by cases i with
    | inl i => exact ct i
    | inr _ => exact continuous_const
  choose g hg using fun l => fill_slots (s (p l)) (j (p l)) (inj (p l))
  let K := closedBall (0 : Fin m → ℂ) 1
  have make (l i) : ∃ w : (Fin m → ℂ) → ℝ, ContinuousOn w K ∧ (∀ z ∈ K, 0 < w z) ∧
      (α (g l i) = 0 ∨ ∀ z ∈ K, r (g l i) (φ (p l) z) = w z * ‖z i‖ ^ 2) := by
    cases h : g l i with
    | inr _ => exact ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, Or.inl rfl⟩
    | inl v =>
      obtain ⟨hv, hi⟩ := (hg l v i).mp h
      have y := yes (p l) v hv
      refine ⟨u (p l) v, y.1, fun z hz => (y.2 z hz).1, Or.inr ?_⟩
      rw [← hi]
      exact fun z hz => (y.2 z hz).2
  choose w cw hw eq using make
  have outside (l v) (out : v ∉ range (g l)) (z) (hz : z ∈ K) :
      0 < r v (φ (p l) z) := by
    cases v with
    | inr _ => exact one_pos
    | inl v =>
      apply no (p l) v _ z hz
      exact fun hv => out ⟨j (p l) v, (hg l _ _).mpr ⟨hv, rfl⟩⟩
  have env := spatial_smoothing_sections μ (fun l => φ (p l)) (fun l => meas (p l))
    cover b (α ∘ e.symm) (r ∘ e.symm) cb hb (fun i => aok (e.symm i))
    (fun i => cok (e.symm i)) (fun l => (g l).trans e.toEmbedding) w hδ lim
    (fun l => cont (p l)) cw hw
    (by simpa only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.comp_apply,
      Equiv.symm_apply_apply] using eq)
    (by
      intro l v hv z hz
      refine outside l (e.symm v) ?_ z hz
      rintro ⟨i, hi⟩
      exact hv ⟨i, (congrArg e hi).trans (e.apply_symm_apply v)⟩)
  have factors (x : Z) (c : ℝ) :
      (∏ i, ((r ∘ e.symm) i x + c) ^ (α ∘ e.symm) i) =
        ∏ i, (t x i + c) ^ a i := by
    rw [← Equiv.prod_comp e (fun i => ((r ∘ e.symm) i x + c) ^ (α ∘ e.symm) i)]
    simp [Fintype.prod_sum_type, r, α]
  have zero (x : Z) : (∏ i, (r ∘ e.symm) i x ^ (α ∘ e.symm) i) =
      ∏ i, t x i ^ a i := by simpa only [add_zero] using factors x 0
  simpa only [factors, zero] using env

end MMPCheck.Projective
end
