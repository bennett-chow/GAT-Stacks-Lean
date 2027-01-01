/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.FiniteJets

/-! # Algebra for finite-order coordinate estimates -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint.JetBoundAlong

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {p : Cart → D} {n : ℕ}
local notation "L∞" => comap (norm : Cart → ℝ) atTop

theorem const (v : F) : JetBoundAlong p n (fun _ => v) := by
  apply of_orders
  intro i _
  cases i with
  | zero => exact (PolynomialSize.const v).of_le (.of_forall fun _ => by simp)
  | succ i => exact (PolynomialSize.const (0 : ℝ)).of_le (.of_forall fun _ => by
      simp [iteratedFDeriv_succ_const])

theorem clm {u : D → F} (hu : JetBoundAlong p n u) (A : F →L[ℝ] G)
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u (p x)) : JetBoundAlong p n (A ∘ u) := by
  apply of_orders
  intro j hj
  apply (PolynomialSize.const A).of_product (hu.order j hj)
  exact hs.mono fun _ hx => A.norm_iteratedFDeriv_comp_left hx (by simp)

/-- Local Leibniz inequality for a fixed continuous bilinear pairing. -/
theorem norm_bilinear_at {u : D → E} {v : D → F} (B : E →L[ℝ] F →L[ℝ] G)
    {z : D} (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => B (u y) (v y)) z‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i u z‖ * ‖iteratedFDeriv ℝ (j - i) v z‖ := by
  obtain ⟨s, hsz, hus⟩ := hu.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨t, htz, hvt⟩ := hv.contDiffOn (m := (j : ℕ∞ω)) (by simp) (by simp)
  let U := interior s ∩ interior t
  have hU : IsOpen U := isOpen_interior.inter isOpen_interior
  have hz : z ∈ U := ⟨mem_interior_iff_mem_nhds.mpr hsz, mem_interior_iff_mem_nhds.mpr htz⟩
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hus.mono (show U ⊆ s from inter_subset_left.trans interior_subset))
    (hvt.mono (show U ⊆ t from inter_subset_right.trans interior_subset)) hU.uniqueDiffOn hz le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hz] using h

theorem bilinear {u : D → E} {v : D → F} (hu : JetBoundAlong p n u)
    (hv : JetBoundAlong p n v) (B : E →L[ℝ] F →L[ℝ] G)
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u (p x) ∧ ContDiffAt ℝ ∞ v (p x)) :
    JetBoundAlong p n (fun x => B (u x) (v x)) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a + b + 1, ?_⟩
  filter_upwards [ha, hb, hs, tendsto_comap.eventually_ge_atTop (‖B‖ * 2 ^ n)]
    with x hx hy hxy hr
  intro j hj
  apply (norm_bilinear_at B hxy.1 hxy.2 j).trans
  calc
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖x‖ ^ a * ‖x‖ ^ b := by
      gcongr with i hi
      · exact hx i (by have := Finset.mem_range.mp hi; omega)
      · exact hy _ (by omega)
    _ = (‖B‖ * 2 ^ j) * (‖x‖ ^ a * ‖x‖ ^ b) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hc : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [hc]; ring
    _ ≤ ‖x‖ * (‖x‖ ^ a * ‖x‖ ^ b) := by
      gcongr
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
        (norm_nonneg _)).trans hr
    _ = _ := by ring

theorem finset_sum {ι : Type*} (s : Finset ι) {u : ι → D → F}
    (hs : ∀ i ∈ s, ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (u i) (p x))
    (hu : ∀ i ∈ s, JetBoundAlong p n (u i)) : JetBoundAlong p n (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const (0 : F)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hss (j) (hj : j ∈ s) := hs j (Finset.mem_insert_of_mem hj)
    apply (hu i (Finset.mem_insert_self ..)).add
      (ih hss fun j hj => hu j (Finset.mem_insert_of_mem hj))
    filter_upwards [hs i (Finset.mem_insert_self ..), (eventually_all_finset s).mpr hss]
      with x hx hxs
    refine ⟨hx, ?_⟩
    have he : (∑ j ∈ s, u j) = (fun y => ∑ j ∈ s, u j y) := by ext; simp
    rw [he]
    exact ContDiffAt.sum fun j hj => hxs j hj

/-- Reassemble a finite-dimensional field from a fixed separating family of scalar components. -/
theorem of_components {ι : Type*} [Finite ι] {u : D → F}
    (A : ι → F →L[ℝ] ℝ) (hA : ∀ v : F, (∀ i, A i v = 0) → v = 0)
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u (p x))
    (hu : ∀ i, JetBoundAlong p n (A i ∘ u)) : JetBoundAlong p n u := by
  classical
  let _ := Fintype.ofFinite ι
  let L := ContinuousLinearMap.pi A
  have hinj : L.toLinearMap.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    exact hA v fun i => congrFun hv i
  let K := L.toLinearMap.leftInverse.toContinuousLinearMap
  let B (i : ι) := K.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
  have he : u = ∑ i, (B i) ∘ ((A i) ∘ u) := by
    funext y
    simp only [Finset.sum_apply, Function.comp_apply]
    change _ = ∑ i, K (Pi.single i (A i (u y)))
    have hsum : (∑ i, Pi.single i (A i (u y))) = L (u y) := by
      ext i
      simp [L]
    rw [← map_sum, hsum]
    exact (L.toLinearMap.leftInverse_apply_of_inj hinj (u y)).symm
  rw [he]
  apply finset_sum
  · intro i _
    exact hs.mono fun x hx => (B i).contDiff.contDiffAt.comp _ ((A i).contDiff.contDiffAt.comp _ hx)
  · intro i _
    exact (hu i).clm (B i) (hs.mono fun x hx => (A i).contDiff.contDiffAt.comp _ hx)

end BryantBlueprint.JetBoundAlong
