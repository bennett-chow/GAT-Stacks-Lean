/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteParameterDerivatives
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Actual causal endpoint derivatives and compact finite-jet bounds -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
namespace MeasureTheory
variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite-smooth function vanishing on a closed lower time half-space
has every actual derivative through its regularity order zero there,
including the boundary time. -/
theorem iteratedFDeriv_eq_zero_of_time_le
    {U : Set (ℝ × E)} (hU : IsOpen U) {f : ℝ × E → F} {m : ℕ}
    (hf : ContDiffOn ℝ m f U) {s : ℝ}
    (hz : ∀ u ∈ U, u.1 ≤ s → f u = 0)
    {u : ℝ × E} (hu : u ∈ U) (hus : u.1 ≤ s) {k : ℕ} (hk : k ≤ m) :
    iteratedFDeriv ℝ k f u = 0 := by
  let S := (Iic s ×ˢ (univ : Set E)) ∩ U
  have hS : UniqueDiffOn ℝ S := ((uniqueDiffOn_Iic s).prod uniqueDiffOn_univ).inter hU
  have huS : u ∈ S := ⟨⟨hus, mem_univ _⟩, hu⟩
  have he : EqOn f (0 : (ℝ × E) → F) S := fun x hx => hz x hx.2 hx.1.1
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hS
    ((hf.contDiffAt (hU.mem_nhds hu)).of_le (by exact_mod_cast hk)) huS,
    iteratedFDerivWithin_congr he huS k]
  simp

/-- The analogous actual derivative vanishing on an upper time half-space
retains the equal-time face for the earlier endpoint of a causal kernel. -/
theorem iteratedFDeriv_eq_zero_of_time_ge
    {U : Set (ℝ × E)} (hU : IsOpen U) {f : ℝ × E → F} {m : ℕ}
    (hf : ContDiffOn ℝ m f U) {s : ℝ}
    (hz : ∀ u ∈ U, s ≤ u.1 → f u = 0)
    {u : ℝ × E} (hu : u ∈ U) (hus : s ≤ u.1) {k : ℕ} (hk : k ≤ m) :
    iteratedFDeriv ℝ k f u = 0 := by
  let S := (Ici s ×ˢ (univ : Set E)) ∩ U
  have hS : UniqueDiffOn ℝ S := ((uniqueDiffOn_Ici s).prod uniqueDiffOn_univ).inter hU
  have huS : u ∈ S := ⟨⟨hus, mem_univ _⟩, hu⟩
  have he : EqOn f (0 : (ℝ × E) → F) S := fun x hx => hz x hx.2 hx.1.1
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hS
    ((hf.contDiffAt (hU.mem_nhds hu)).of_le (by exact_mod_cast hk)) huS,
    iteratedFDerivWithin_congr he huS k]
  simp

/-- Joint endpoint derivatives vanish on the closed causal half-space.
This includes all mixed time and spatial derivatives on its diagonal face. -/
theorem iteratedFDeriv_eq_zero_of_later_le_earlier
    {U : Set ((ℝ × E) × (ℝ × E))} (hU : IsOpen U)
    {f : (ℝ × E) × (ℝ × E) → F} {m : ℕ} (hf : ContDiffOn ℝ m f U)
    (hz : ∀ u ∈ U, u.1.1 ≤ u.2.1 → f u = 0)
    {u : (ℝ × E) × (ℝ × E)} (hu : u ∈ U) (hus : u.1.1 ≤ u.2.1)
    {k : ℕ} (hk : k ≤ m) : iteratedFDeriv ℝ k f u = 0 := by
  let C : Set ((ℝ × E) × (ℝ × E)) := {w | w.1.1 ≤ w.2.1}
  have hC : Convex ℝ C := by
    intro x hx y hy a b ha hb _
    change a * x.1.1 + b * y.1.1 ≤ a * x.2.1 + b * y.2.1
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hCi : (interior C).Nonempty := by
    refine ⟨((0, 0), (1, 0)), mem_interior.mpr ?_⟩
    refine ⟨{w : (ℝ × E) × (ℝ × E) | w.1.1 < w.2.1},
      (fun w hw => show w.1.1 ≤ w.2.1 from le_of_lt hw),
      isOpen_lt (continuous_fst.fst) (continuous_snd.fst), ?_⟩
    norm_num
  let S := C ∩ U
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_convex hC hCi).inter hU
  have huS : u ∈ S := ⟨hus, hu⟩
  have he : EqOn f (0 : ((ℝ × E) × (ℝ × E)) → F) S := fun x hx => hz x hx.2 hx.1
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hS
    ((hf.contDiffAt (hU.mem_nhds hu)).of_le (by exact_mod_cast hk)) huS,
    iteratedFDerivWithin_congr he huS k]
  simp

variable [TopologicalSpace Y] [CompactSpace Y]

/-- Jointly continuous actual finite derivatives have one common bound on
a compact coordinate set times a compact sample space. Neither set need
be nonempty, and no extra derivative beyond the selected order is required. -/
theorem exists_compact_finite_endpoint_jet_bound
    {U K : Set E} {f : E → Y → F} {m : ℕ}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hc : ∀ k ≤ m, ContinuousOn
      (fun w : E × Y => iteratedFDeriv ℝ k (fun v => f v w.2) w.1) (U ×ˢ univ)) :
    ∃ A ≥ 0, ∀ k ≤ m, ∀ u ∈ K, ∀ y,
      ‖iteratedFDeriv ℝ k (fun v => f v y) u‖ ≤ A := by
  classical
  have hb (k : Fin (m + 1)) : ∃ A : ℝ, ∀ u ∈ K, ∀ y,
      ‖iteratedFDeriv ℝ k.val (fun v => f v y) u‖ ≤ A := by
    obtain ⟨A, hA⟩ :=
      (hK.prod (isCompact_univ : IsCompact (univ : Set Y))).exists_bound_of_continuousOn
      ((hc k.val (by omega)).mono (prod_mono hKU Subset.rfl))
    exact ⟨A, fun u hu y => hA (u, y) ⟨hu, mem_univ _⟩⟩
  choose B hB using hb
  let A := ∑ k : Fin (m + 1), max (B k) 0
  refine ⟨A, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro k hk u hu y
  let j : Fin (m + 1) := ⟨k, by omega⟩
  exact (hB j u hu y).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ j)))

/-- Causality and actual finite regularity turn the compact derivative bound
into a causal bound at the later endpoint, with no independent jet data. -/
theorem exists_causal_later_endpoint_jet_bound
    {U K : Set (ℝ × E)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (σ : Y → ℝ) {f : (ℝ × E) → Y → F} {m : ℕ}
    (hf : ∀ y, ContDiffOn ℝ m (fun v => f v y) U)
    (hc : ∀ k ≤ m, ContinuousOn
      (fun w : (ℝ × E) × Y => iteratedFDeriv ℝ k (fun v => f v w.2) w.1) (U ×ˢ univ))
    (hz : ∀ u ∈ U, ∀ y, u.1 ≤ σ y → f u y = 0) :
    ∃ A ≥ 0, ∀ k ≤ m, ∀ u ∈ K, ∀ y,
      ‖iteratedFDeriv ℝ k (fun v => f v y) u‖ ≤ A * (if σ y < u.1 then 1 else 0) := by
  obtain ⟨A, hA, hb⟩ := exists_compact_finite_endpoint_jet_bound hK hKU hc
  refine ⟨A, hA, ?_⟩
  intro k hk u hu y
  split_ifs with ht
  · simpa only [mul_one] using hb k hk u hu y
  · rw [iteratedFDeriv_eq_zero_of_time_le hU (hf y)
      (fun v hv ht => hz v hv y ht) (hKU hu) (le_of_not_gt ht) hk, norm_zero, mul_zero]

/-- The same causal derivative bound holds at the earlier endpoint,
including zero of every actual derivative at the diagonal. -/
theorem exists_causal_earlier_endpoint_jet_bound
    {U K : Set (ℝ × E)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (σ : Y → ℝ) {f : (ℝ × E) → Y → F} {m : ℕ}
    (hf : ∀ y, ContDiffOn ℝ m (fun v => f v y) U)
    (hc : ∀ k ≤ m, ContinuousOn
      (fun w : (ℝ × E) × Y => iteratedFDeriv ℝ k (fun v => f v w.2) w.1) (U ×ˢ univ))
    (hz : ∀ u ∈ U, ∀ y, σ y ≤ u.1 → f u y = 0) :
    ∃ A ≥ 0, ∀ k ≤ m, ∀ u ∈ K, ∀ y,
      ‖iteratedFDeriv ℝ k (fun v => f v y) u‖ ≤ A * (if u.1 < σ y then 1 else 0) := by
  obtain ⟨A, hA, hb⟩ := exists_compact_finite_endpoint_jet_bound hK hKU hc
  refine ⟨A, hA, ?_⟩
  intro k hk u hu y
  split_ifs with ht
  · simpa only [mul_one] using hb k hk u hu y
  · rw [iteratedFDeriv_eq_zero_of_time_ge hU (hf y)
      (fun v hv ht => hz v hv y ht) (hKU hu) (le_of_not_gt ht) hk, norm_zero, mul_zero]

end MeasureTheory
