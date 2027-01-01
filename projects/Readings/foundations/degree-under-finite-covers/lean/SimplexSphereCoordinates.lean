/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import DifferentialGeometry.Topology.Homotopy.OpenCollapse
import DifferentialGeometry.Topology.Simplex.RelativeHomology

/-! # The open simplex in logarithmic coordinates -/

open BigOperators Real Metric

noncomputable section

namespace RicciFlow.Topology.SimplexSphereCoordinates

/-- The first coordinate is distinguished; the other n weights have indices in Fin n. -/
abbrev Interior (n : ℕ) :=
  {p : ℝ × (Fin n → ℝ) // 0 < p.1 ∧ (∀ i, 0 < p.2 i) ∧ p.1 + ∑ i, p.2 i = 1}

def scale {n : ℕ} (x : Fin n → ℝ) : ℝ := 1 + ∑ i, exp (x i)

private theorem scale_pos {n : ℕ} (x : Fin n → ℝ) : 0 < scale x := by
  unfold scale
  positivity

def weights {n : ℕ} (x : Fin n → ℝ) : Interior n := by
  refine ⟨(1 / scale x, fun i => exp (x i) / scale x), one_div_pos.mpr (scale_pos x),
    fun i => div_pos (exp_pos _) (scale_pos x), ?_⟩
  change 1 / scale x + ∑ i, exp (x i) / scale x = 1
  rw [← Finset.sum_div, ← add_div, ← scale, div_self (scale_pos x).ne']

def logRatios {n : ℕ} (p : Interior n) (i : Fin n) : ℝ := log (p.val.2 i / p.val.1)

-- BEGIN READER ratios_of_weights
theorem ratios_of_weights {n : ℕ} (x : Fin n → ℝ) : logRatios (weights x) = x := by
  funext i
  change log ((exp (x i) / scale x) / (1 / scale x)) = x i
  rw [div_div_div_cancel_right₀ (scale_pos x).ne', div_one, log_exp]
-- END READER ratios_of_weights

-- BEGIN READER weights_of_ratios
theorem weights_of_ratios {n : ℕ} (p : Interior n) : weights (logRatios p) = p := by
  have h (i : Fin n) : exp (logRatios p i) = p.val.2 i / p.val.1 :=
    exp_log (div_pos (p.property.2.1 i) p.property.1)
  have hs : scale (logRatios p) = 1 / p.val.1 := by
    unfold scale
    simp_rw [h]
    rw [← Finset.sum_div]
    calc
      1 + (∑ i, p.val.2 i) / p.val.1 = (p.val.1 + ∑ i, p.val.2 i) / p.val.1 := by
        rw [add_div, div_self p.property.1.ne']
      _ = 1 / p.val.1 := by rw [p.property.2.2]
  apply Subtype.ext
  apply Prod.ext
  · change 1 / scale (logRatios p) = p.val.1
    rw [hs, one_div_one_div]
  · funext i
    change exp (logRatios p i) / scale (logRatios p) = p.val.2 i
    rw [h, hs, div_div_div_cancel_right₀ p.property.1.ne', div_one]
-- END READER weights_of_ratios

def interior_coordinates (n : ℕ) : Interior n ≃ₜ (Fin n → ℝ) where
  toFun := logRatios
  invFun := weights
  left_inv := weights_of_ratios
  right_inv := ratios_of_weights
  continuous_toFun := by
    apply continuous_pi
    intro i
    have a : Continuous (fun p : Interior n => p.val.2 i) :=
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    have b : Continuous (fun p : Interior n => p.val.1) :=
      continuous_fst.comp continuous_subtype_val
    exact (a.div b (fun p => p.property.1.ne')).log
      (fun p => (div_pos (p.property.2.1 i) p.property.1).ne')
  continuous_invFun := by
    have h : Continuous (scale (n := n)) := by
      unfold scale
      fun_prop
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_const.div h (fun x => (scale_pos x).ne')
    · exact continuous_pi (fun i => ((continuous_exp.comp (continuous_apply i)).div h
        (fun x => (scale_pos x).ne')))
-- BEGIN READER homeomorphism_with_ratios
theorem homeomorphism_with_ratios (n : ℕ) :
    ∃ e : Interior n ≃ₜ (Fin n → ℝ), (∀ p, e p = logRatios p) ∧
      (∀ x, e.symm x = weights x) := by
  exact ⟨interior_coordinates n, fun _ => rfl, fun _ => rfl⟩
-- END READER homeomorphism_with_ratios

-- BEGIN READER compactified_simplex
theorem compactified_simplex (n : ℕ) :
    Nonempty (OnePoint (Interior n) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  refine ⟨(interior_coordinates n).onePointCongr.trans (onePointEquivSphereOfFinrankEq ?_)⟩
  simp
-- END READER compactified_simplex

-- BEGIN READER meridian_circle
theorem meridian_circle (r : ℝ) :
    (2 * r / (1 + r ^ 2)) ^ 2 + ((r ^ 2 - 1) / (1 + r ^ 2)) ^ 2 = 1 := by
  have h : 0 < 1 + r ^ 2 := by positivity
  field_simp
  ring
-- END READER meridian_circle



-- BEGIN READER weights_away_from_faces
theorem weights_away_from_faces {n : ℕ} (x : Fin n → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hx : ∀ i, |x i| ≤ A) :
    let floor := exp (-A) / (1 + n * exp A)
    0 < floor ∧ floor ≤ (weights x).val.1 ∧ ∀ i, floor ≤ (weights x).val.2 i := by
  have hd : scale x ≤ 1 + n * exp A := by
    unfold scale
    apply add_le_add_right
    calc
      ∑ i, exp (x i) ≤ ∑ _ : Fin n, exp A := by
        exact Finset.sum_le_sum fun i _ => exp_le_exp.mpr (abs_le.mp (hx i)).2
      _ = n * exp A := by simp
  dsimp only
  refine ⟨by positivity, ?_, ?_⟩
  · exact div_le_div₀ (by norm_num) (exp_le_one_iff.mpr (neg_nonpos.mpr hA)) (scale_pos x) hd
  · intro i
    exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (abs_le.mp (hx i)).1) (scale_pos x) hd
-- END READER weights_away_from_faces


open Convexity.StdSimplex DifferentialGeometry.Simplex DifferentialGeometry.Topology

private def joinWeights {n : ℕ} (p : Interior n) : openCell (Fin (n + 1)) := by
  let t : Fin (n + 1) → ℝ := Fin.cons p.val.1 p.val.2
  have h (i : Fin (n + 1)) : 0 < t i := by
    cases i using Fin.cases with
    | zero => exact p.property.1
    | succ j => exact p.property.2.1 j
  exact ⟨⟨t, fun i => (h i).le, by rw [Fin.sum_univ_succ]; exact p.property.2.2⟩, h⟩

private def splitWeights {n : ℕ} (x : openCell (Fin (n + 1))) : Interior n :=
  ⟨(x.val.val 0, fun i => x.val.val i.succ), x.property 0,
    fun i => x.property i.succ, (Fin.sum_univ_succ x.val.val).symm.trans x.val.property.2⟩

private def splitHomeo (n : ℕ) : openCell (Fin (n + 1)) ≃ₜ Interior n where
  toFun := splitWeights
  invFun := joinWeights
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)
    · exact continuous_pi (fun i => (continuous_apply i.succ).comp
        (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_fst.comp continuous_subtype_val
    | succ j => exact (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)

-- BEGIN READER closed_simplex_quotient
theorem closed_simplex_quotient (n : ℕ) [NeZero n] :
    ∃ f : coordinateSet ℝ (Fin (n + 1)) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      _root_.Topology.IsQuotientMap f ∧ ∀ x y,
        f x = f y ↔ x = y ∨ (x ∈ boundary (Fin (n + 1)) ∧ y ∈ boundary (Fin (n + 1))) := by
  classical
  let U := openCell (Fin (n + 1))
  have hu : IsOpen U := isOpen_openCell
  have hb : Uᶜ = boundary (Fin (n + 1)) := by
    simp only [U, openCell_eq_compl_boundary, compl_compl]
  have hne : Uᶜ.Nonempty := by
    let t : Fin (n + 1) → ℝ := Fin.cons 1 (fun _ => 0)
    let v : coordinateSet ℝ (Fin (n + 1)) :=
      ⟨t, fun i => by cases i using Fin.cases <;> simp [t],
        by simp [t, Fin.sum_univ_succ]⟩
    refine ⟨v, ?_⟩
    intro hp
    have h := hp (Fin.succ (0 : Fin n))
    exact (lt_irrefl (0 : ℝ)) h
  let e := ((splitHomeo n).trans (interior_coordinates n)).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (ι := Fin (n + 1)) (by simp))
  let := hu.locallyCompactSpace
  have q := (continuous_openCollapse U hu).isClosedMap.isQuotientMap
    (continuous_openCollapse U hu) (openCollapse_surjective U hne)
  refine ⟨e ∘ openCollapse U, e.isQuotientMap.comp q, ?_⟩
  intro x y
  have convertMem (p : coordinateSet ℝ (Fin (n + 1))) :
      p ∈ boundary (Fin (n + 1)) ↔ p ∉ U := by rw [← hb]; rfl
  simp only [Function.comp_apply, e.injective.eq_iff, convertMem]
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · simp [openCollapse, hx, hy]
  · have hn : x ≠ y := fun h => hy (h ▸ hx)
    simp [openCollapse, hx, hy, hn]
  · have hn : x ≠ y := fun h => hx (h ▸ hy)
    simp [openCollapse, hx, hy, hn]
  · simp [openCollapse, hx, hy]
-- END READER closed_simplex_quotient


end RicciFlow.Topology.SimplexSphereCoordinates
