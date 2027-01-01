/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A cutoff for the Gaussian logarithmic estimates

We check steps of the cutoff argument, including the selection of cylinders.
The compactness, regularity and curvature estimates are geometric inputs.
-/

open Filter MeasureTheory
open scoped Topology

namespace RicciFlow.MeanCurvature

-- BEGIN READER cutoff_drop
theorem cutoff_drop (m v : ℕ → ℝ) (c : ℝ) (hc : 9 / 10 ≤ c)
    (hm : Tendsto m atTop (𝓝 c)) (hv : Tendsto v atTop (𝓝 (c / 2))) :
    ∀ᶠ n in atTop, 1 / 4 < m n * v n := by
  exact (hm.mul hv).eventually (lt_mem_nhds (by nlinarith : (1 : ℝ) / 4 < c * (c / 2)))
-- END READER cutoff_drop

-- BEGIN READER cutoff_planes
theorem cutoff_planes (s m : ℝ) (hs : s ≤ 11 / 10) (hm : 9 / 10 ≤ m) :
    4 / 5 * s ≤ m ∧ s / 2 < m := by
  constructor <;> linarith
-- END READER cutoff_planes

-- BEGIN READER cutoff_defect
theorem cutoff_defect (E D G c L : ℝ) (hc : 0 < c)
    (witness : 1 / L < 2 * E + 2 * D) (drift : D ≤ 1 / (4 * L))
    (weight : c * E ≤ G) : c / (4 * L) < G := by
  have h : 1 / (4 * L) < E := by
    rw [show 1 / (4 * L) = (1 / L) / 4 by ring] at drift ⊢
    linarith
  calc
    _ = c * (1 / (4 * L)) := by ring
    _ < c * E := mul_lt_mul_of_pos_left h hc
    _ ≤ G := weight
-- END READER cutoff_defect

-- BEGIN READER cutoff_drift
theorem cutoff_drift {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w E H : X → ℝ) (d : ℝ)
    (hw : Integrable w μ) (he : Integrable (fun x => w x * (E x) ^ 2) μ)
    (hh : Integrable (fun x => (H x) ^ 2) μ)
    (weight : ∀ᵐ x ∂μ, 0 ≤ w x ∧ 2 * w x ≤ 1)
    (drift : ∀ᵐ x ∂μ, 0 ≤ E x ∧ E x ≤ H x + d) :
    (∫ x, w x * (E x) ^ 2 ∂μ) ≤
      (∫ x, (H x) ^ 2 ∂μ) + 2 * d ^ 2 * ∫ x, w x ∂μ := by
  rw [← integral_const_mul, ← integral_add hh (hw.const_mul (2 * d ^ 2))]
  refine integral_mono_ae he (hh.add (hw.const_mul (2 * d ^ 2))) ?_
  filter_upwards [weight, drift] with x hx dx
  have hsq : (E x) ^ 2 ≤ 2 * ((H x) ^ 2 + d ^ 2) := calc
    _ ≤ (H x + d) ^ 2 := pow_le_pow_left₀ dx.1 dx.2 2
    _ ≤ _ := by nlinarith [sq_nonneg (H x - d)]
  change w x * (E x) ^ 2 ≤ (H x) ^ 2 + 2 * d ^ 2 * w x
  nlinarith [mul_le_mul_of_nonneg_left hsq hx.1,
    mul_le_mul_of_nonneg_right hx.2 (sq_nonneg (H x))]
-- END READER cutoff_drift

-- BEGIN READER cutoff_ordinary
theorem cutoff_ordinary (h L A V B C : ℝ)
    (hh : 0 < h) (large : 2 * h ≤ L) (margin : 8 * A * h ^ 5 ≤ L ^ 2)
    (mass : V ≤ 2 * L ^ 2 * h ^ 2 * A)
    (drift : B ≤ C + 2 * (h / L ^ 2) ^ 2 * V)
    (lower : 1 / h < B) :
    1 / L < C := by
  have hL : 0 < L := by linarith
  have h1 : 1 / L ≤ 1 / (2 * h) := one_div_le_one_div_of_le (by linarith) large
  have h2 : 2 * (h / L ^ 2) ^ 2 * V ≤ 1 / (2 * h) := calc
    _ ≤ 2 * (h / L ^ 2) ^ 2 * (2 * L ^ 2 * h ^ 2 * A) :=
      mul_le_mul_of_nonneg_left mass (by positivity)
    _ ≤ _ := by
      field_simp
      linarith
  linarith [show 1 / h = 1 / (2 * h) + 1 / (2 * h) by ring]
-- END READER cutoff_ordinary

-- BEGIN READER cutoff_closed
theorem cutoff_closed {X : Type*} [TopologicalSpace X] (f g : X → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed (closure {x | g x ≠ 0} ∩ {x | f x ≤ g x}) := by
  exact isClosed_closure.inter (isClosed_le hf hg)
-- END READER cutoff_closed

-- BEGIN READER cutoff_outside
theorem cutoff_outside {X : Type*} [TopologicalSpace X] (f g : X → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    closure {x | max (f x) (g x) ≠ 0} \
      (closure {x | g x ≠ 0} ∩ {x | f x ≤ g x}) ⊆ closure {x | f x ≠ 0} := by
  intro x hx
  have inc : {x | max (f x) (g x) ≠ 0} ⊆
      {x | f x ≠ 0} ∪ ({x | g x ≠ 0} ∩ {x | f x ≤ g x}) := by
    intro y hy
    change max (f y) (g y) ≠ 0 at hy
    rcases le_total (f y) (g y) with h | h
    · rw [max_eq_right h] at hy
      exact Or.inr ⟨hy, h⟩
    · rw [max_eq_left h] at hy
      exact Or.inl hy
  have h := closure_mono inc hx.1
  rw [closure_union] at h
  apply h.resolve_right
  intro mem
  exact hx.2 ⟨closure_mono Set.inter_subset_left mem,
    closure_minimal Set.inter_subset_right (isClosed_le hf hg) mem⟩
-- END READER cutoff_outside

-- BEGIN READER cutoff_nested
theorem cutoff_nested {X : Type*} [TopologicalSpace X] (f g : X → ℝ)
    (hg : ∀ x, g x ≤ 1) :
    closure {x | max (f x) (g x) ≠ 1} ⊆ closure {x | f x ≠ 1} := by
  apply closure_mono
  intro x hx eq
  change f x = 1 at eq
  exact hx (by rw [eq, max_eq_left (hg x)])
-- END READER cutoff_nested

/-- Start with the largest remaining radius and delete every intersecting small cylinder. -/
-- BEGIN READER cutoff_greedy
theorem cutoff_greedy {ι : Type*} (R : ι → ℝ) (N : ι → Set ι)
    (self : ∀ i, i ∈ N i) (sym : ∀ i j, j ∈ N i → i ∈ N j) (s : Finset ι) :
    ∃ S : Set ι, S ⊆ ↑s ∧ (∀ i ∈ S, ∀ j ∈ S, j ∈ N i → i = j) ∧
      ∀ i ∈ s, ∃ j ∈ S, j ∈ N i ∧ R i ≤ R j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · exact ⟨∅, by simp [he]⟩
    obtain ⟨a, ha, big⟩ := s.exists_max_image R hn
    let t := s.filter fun i => i ∉ N a
    have sub : t ⊂ s :=
      (Finset.ssubset_iff_of_subset (Finset.filter_subset _ s)).mpr
        ⟨a, ha, fun h => (Finset.mem_filter.mp h).2 (self a)⟩
    obtain ⟨S, hS, dis, cover⟩ := ih t sub
    have away : ∀ i ∈ S, i ∉ N a := fun i hi => (Finset.mem_filter.mp (hS hi)).2
    refine ⟨insert a S, Set.insert_subset ha (hS.trans (Finset.coe_subset.mpr sub.1)), ?_, ?_⟩
    · rintro i (rfl | hi) j (rfl | hj) h
      · rfl
      · exact (away _ hj h).elim
      · exact (away _ hi (sym _ _ h)).elim
      · exact dis _ hi _ hj h
    · intro i hi
      by_cases h : i ∈ N a
      · exact ⟨a, Set.mem_insert _ _, sym _ _ h, big i hi⟩
      · obtain ⟨j, hj, near, ge⟩ := cover i (Finset.mem_filter.mpr ⟨hi, h⟩)
        exact ⟨j, Set.mem_insert_of_mem _ hj, near, ge⟩
-- END READER cutoff_greedy

/-- Finite overlap of the small cylinders suffices. No largest radius is needed. -/
-- BEGIN READER cutoff_choice
theorem cutoff_choice {ι : Type*} (R : ι → ℝ) (N : ι → Set ι)
    (self : ∀ i, i ∈ N i) (sym : ∀ i j, j ∈ N i → i ∈ N j)
    (fin : ∀ i, (N i).Finite) :
    ∃ S : Set ι, (∀ i ∈ S, ∀ j ∈ S, j ∈ N i → i = j) ∧
      ∀ i, ∃ j ∈ S, j ∈ N i ∧ R i ≤ R j := by
  classical
  let A (i : ι) : Set (ι → Fin 2) := {w |
    (w i = 1 → ∀ j ∈ N i, w j = 1 → i = j) ∧
    ∃ j ∈ N i, w j = 1 ∧ R i ≤ R j}
  have closed : ∀ i, IsClosed (A i) := by
    intro i
    let : Finite (N i) := (fin i).to_subtype
    let f : (ι → Fin 2) → (N i → Fin 2) := fun w j => w j
    have cont : Continuous f := continuous_pi fun j => continuous_apply j.val
    have eq : A i = f ⁻¹' (f '' A i) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
      rintro w ⟨v, ⟨hv, j, hj, ej, ge⟩, he⟩
      have agree : ∀ k ∈ N i, v k = w k := fun k hk => congrFun he ⟨k, hk⟩
      exact ⟨fun hi k hk wk => hv ((agree i (self i)).trans hi) k hk
        ((agree k hk).trans wk), j, hj, (agree j hj).symm.trans ej, ge⟩
    rw [eq]
    exact (Set.toFinite _).isClosed.preimage cont
  have finite : ∀ s : Finset ι, (⋂ i ∈ s, A i).Nonempty := by
    intro s
    obtain ⟨S, _, dis, cover⟩ := cutoff_greedy R N self sym s
    let w : ι → Fin 2 := fun i => if i ∈ S then 1 else 0
    have on : ∀ i, w i = 1 ↔ i ∈ S := by
      intro i
      by_cases hi : i ∈ S <;> simp [w, hi]
    refine ⟨w, Set.mem_iInter₂.mpr fun i hi => ?_⟩
    obtain ⟨j, hj, near, ge⟩ := cover i hi
    exact ⟨fun wi k hk wk => dis i ((on i).mp wi) k ((on k).mp wk) hk,
      j, near, (on j).mpr hj, ge⟩
  obtain ⟨w, hw⟩ := CompactSpace.iInter_nonempty closed finite
  have h : ∀ i, w ∈ A i := Set.mem_iInter.mp hw
  refine ⟨{i | w i = 1}, fun i hi j hj near => (h i).1 hi j near hj, fun i => ?_⟩
  obtain ⟨j, near, hj, ge⟩ := (h i).2
  exact ⟨j, hj, near, ge⟩
-- END READER cutoff_choice

-- BEGIN READER cutoff_plateau
theorem cutoff_plateau {X : Type*} [MetricSpace X] (p q z : X) (r R : ℝ)
    (h : r ≤ 2 * R) (hp : dist p z ≤ r / 1000) (hq : dist q z ≤ R / 1000)
    (hR : 0 < R) : dist p q < R / 10 := by
  linarith [dist_triangle p z q, dist_comm q z]
-- END READER cutoff_plateau

-- BEGIN READER cutoff_transition
theorem cutoff_transition {X : Type*} [TopologicalSpace X] (η : X → ℝ)
    (Y : Set X) (closed : IsClosed Y) (G : X → ℝ) (pinched : Set X)
    (slow : ∀ x ∈ Y, |G x| ≤ 1 / 8)
    (safe : ∀ x ∈ closure {x | η x ≠ 1}, x ∈ pinched ∨ 1 / 4 < G x) :
    closure (Y ∩ {x | 0 < η x ∧ η x < 1}) ⊆ pinched := by
  intro x hx
  have hy := closure_minimal Set.inter_subset_left closed hx
  have hs : x ∈ closure {x | η x ≠ 1} :=
    closure_mono (fun _ h => ne_of_lt h.2.2) hx
  exact (safe x hs).resolve_right (by linarith [(abs_le.mp (slow x hy)).2])
-- END READER cutoff_transition

-- BEGIN READER cutoff_speed
theorem cutoff_speed (β r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (h : r ≤ 2 * R) (hb : β ≤ 1) :
    1 / R ≤ 2 / r ∧ β / R ^ 2 ≤ 4 / r ^ 2 := by
  constructor
  · field_simp
    linarith
  · have hs := pow_le_pow_left₀ hr.le h 2
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg r)]
-- END READER cutoff_speed

-- BEGIN READER cutoff_lags
theorem cutoff_lags (τ u v w : ℝ) (ht : 0 < τ) (small : 8 * w ≤ τ)
    (hu : |u - τ| ≤ 2 * w) (hv : |v - τ| ≤ 2 * w) :
    τ / 2 ≤ u ∧ u ≤ 2 * τ ∧ v / 2 ≤ u ∧ u ≤ 2 * v := by
  obtain ⟨a, b⟩ := abs_le.mp hu
  obtain ⟨c, d⟩ := abs_le.mp hv
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
-- END READER cutoff_lags

-- BEGIN READER cutoff_radius
theorem cutoff_radius (R B r m δ u : ℝ) (hb : 0 ≤ B) (hu : 0 < u)
    (low : R ≤ B ^ 2 * m) (high : m ≤ 11 / 10 * r) (small : r ≤ δ * u) :
    R / u ≤ 11 / 10 * B ^ 2 * δ := by
  apply (div_le_iff₀ hu).mpr
  have h : m ≤ 11 / 10 * (δ * u) := by linarith
  linarith [mul_le_mul_of_nonneg_left h (pow_nonneg hb 2)]
-- END READER cutoff_radius

-- BEGIN READER cutoff_volume
theorem cutoff_volume (R β u B : ℝ) (hR : 0 < R) (hb : 0 < β) (hu : 0 < u) :
    R ^ 4 / β / u ^ 2 * (β / R ^ 2 + B ^ 2 / (R * u)) =
    (β + B ^ 2 * (R / u)) * (R ^ 2 / β / u ^ 2) := by
  field_simp
-- END READER cutoff_volume

-- BEGIN READER cutoff_disjoint
theorem cutoff_disjoint {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset ι) (E : X → ℝ) (C : ι → Set X) (he : Integrable E μ)
    (pos : ∀ x, 0 ≤ E x) (meas : ∀ i ∈ s, MeasurableSet (C i))
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j)) :
    ∑ i ∈ s, ∫ x in C i, E x ∂μ ≤ ∫ x, E x ∂μ := by
  rw [← integral_biUnion_finset s meas (fun i hi j hj => sep i hi j hj)
    (fun _ _ => he.integrableOn)]
  exact setIntegral_le_integral he (Eventually.of_forall pos)
-- END READER cutoff_disjoint

-- BEGIN READER cutoff_log
theorem cutoff_log (x : ℝ) (h : 2 ≤ x) :
    Real.log (4 * x) ≤ 3 * Real.log x := by
  have hx : 0 < x := by linarith
  rw [Real.log_mul (by norm_num) hx.ne', show (4 : ℝ) = 2 * 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_le_log (by norm_num) h]
-- END READER cutoff_log

-- BEGIN READER cutoff_change
theorem cutoff_change (a b u v K : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (h : |u - v| ≤ K) :
    |((1 - a) * u + a * v) - ((1 - b) * u + b * v)| ≤ K := by
  rw [show (1 - a) * u + a * v - ((1 - b) * u + b * v) =
    (b - a) * (u - v) by ring, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans h
-- END READER cutoff_change

-- BEGIN READER cutoff_chain
theorem cutoff_chain (f : ℕ → ℝ) (n : ℕ) (b : ℝ)
    (step : ∀ k < n, f (k + 1) ≤ f k ∨ b ≤ f k) :
    min (f n) b ≤ f 0 := by
  induction n with
  | zero => exact min_le_left _ _
  | succ n ih =>
    refine le_trans ?_ (ih (fun k hk => step k (by omega)))
    apply le_min
    · exact (step n (by omega)).elim
        (fun h => (min_le_left _ _).trans h) (fun h => (min_le_right _ _).trans h)
    · exact min_le_right _ _
-- END READER cutoff_chain

end RicciFlow.MeanCurvature
