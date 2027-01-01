import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Margulis
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! The small-displacement theorem and an example with two parabolic motions.
Run at differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f. -/

namespace RicciFlowStacksProject.MargulisDisplacement

open DifferentialGeometry Matrix
open scoped Matrix

abbrev H3 := Hyperboloid (EuclideanSpace ℝ (Fin 3))

-- BEGIN READER short_displacement_three
theorem short_displacement_three :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ (Γ : Subgroup (H3 ≃ᵢ H3)) [DiscreteTopology Γ] (x : H3),
        let L := Subgroup.closure {g : Γ | dist ((g : H3 ≃ᵢ H3) x) x < ε}
        ∃ H : Subgroup L, Group.IsNilpotent H ∧
          ENat.card (L ⧸ H) ≤ (N : ℕ∞) := by
  exact Hyperboloid.margulis_lemma
-- END READER short_displacement_three

-- BEGIN READER near_identity_nilpotent
theorem near_identity_nilpotent (A : Type*) [SeminormedRing A] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Γ : Subgroup Aˣ) [DiscreteTopology Γ],
      Group.IsNilpotent
        (Subgroup.closure {g : Γ | ‖((g : Aˣ) : A) - 1‖ < δ}) := by
  exact Units.zassenhaus_lemma
-- END READER near_identity_nilpotent

open scoped commutatorElement

/-- Distance from the identity tested in both directions. -/
def defect {R : Type*} [NormedRing R] (u : Rˣ) : ℝ :=
  max ‖(u : R) - 1‖ ‖(↑u⁻¹ : R) - 1‖

private theorem one_direction {R : Type*} [NormedRing R] [NormOneClass R]
    (u v : Rˣ) (hu : defect u ≤ 1/8) (hv : defect v ≤ 1/8) :
    ‖(↑⁅u, v⁆ : R) - 1‖ ≤ (81/256) * min (defect u) (defect v) := by
  have left (w : Rˣ) : ‖(w : R) - 1‖ ≤ defect w := le_max_left _ _
  have inv (w : Rˣ) (hw : defect w ≤ 1/8) : ‖(↑w⁻¹ : R)‖ ≤ 9/8 := by
    calc
      _ = ‖((↑w⁻¹ : R) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖(↑w⁻¹ : R) - 1‖ + ‖(1 : R)‖ := norm_add_le _ _
      _ ≤ 9/8 := by
        rw [norm_one]
        have hw' : ‖(↑w⁻¹ : R) - 1‖ ≤ 1/8 := (le_max_right _ _).trans hw
        linarith
  have hcomm : ‖(u : R) * v - (v : R) * u‖ ≤ 2 * defect u * defect v := by
    calc
      _ = ‖((u : R) - 1) * ((v : R) - 1) - ((v : R) - 1) * ((u : R) - 1)‖ := by
        congr 1
        simp only [sub_one_mul, mul_sub_one]
        abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ defect u * defect v + defect v * defect u := by
        apply add_le_add
        · exact (norm_mul_le _ _).trans (mul_le_mul (left u) (left v) (norm_nonneg _) ((norm_nonneg _).trans (left u)))
        · exact (norm_mul_le _ _).trans (mul_le_mul (left v) (left u) (norm_nonneg _) ((norm_nonneg _).trans (left v)))
      _ = _ := by ring
  have un : 0 ≤ defect u := (norm_nonneg _).trans (left u)
  have vn : 0 ≤ defect v := (norm_nonneg _).trans (left v)
  have hprod : ‖(↑⁅u, v⁆ : R) - 1‖ ≤ (2 * defect u * defect v) * (9/8) * (9/8) := by
    calc
      _ = ‖(((u : R) * v - (v : R) * u) * ↑u⁻¹) * ↑v⁻¹‖ := by
        simp [commutatorElement_def, sub_mul, mul_assoc]
      _ ≤ _ := norm_mul_le _ _
      _ ≤ _ := mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hcomm (inv u hu)
          (norm_nonneg _) ((norm_nonneg _).trans hcomm))) (inv v hv)
            (norm_nonneg _) (by positivity)
  rcases le_total (defect u) (defect v) with h|h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg un (sub_nonneg.mpr hv)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg vn (sub_nonneg.mpr hu)]

-- BEGIN READER symmetric_commutator_bound
theorem symmetric_commutator_bound {R : Type*} [NormedRing R] [NormOneClass R]
    (u v : Rˣ) (hu : defect u ≤ 1/8) (hv : defect v ≤ 1/8) :
    defect ⁅u, v⁆ ≤ (81/256) * min (defect u) (defect v) := by
  apply max_le (one_direction u v hu hv)
  have h : ⁅u,v⁆⁻¹ = ⁅v,u⁆ := by simp [commutatorElement_def, mul_assoc]
  rw [h, min_comm]
  exact one_direction v u hv hu
-- END READER symmetric_commutator_bound

def commutators {G : Type*} [Group G] (u v : G) : ℕ → G
  | 0 => v
  | n + 1 => ⁅u, commutators u v n⁆

-- BEGIN READER decay_of_commutators
theorem decay_of_commutators {R : Type*} [NormedRing R] [NormOneClass R]
    (u v : Rˣ) (hu : defect u ≤ 1/8) (hv : defect v ≤ 1/8) (n : ℕ) :
    defect (commutators u v n) ≤ (1/2 : ℝ)^n * defect v := by
  have vn : 0 ≤ defect v := (norm_nonneg _).trans (le_max_left _ _)
  induction n with
  | zero => simp [commutators]
  | succ n ih =>
    have hn : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have small : defect (commutators u v n) ≤ 1/8 := by
      exact ih.trans ((mul_le_of_le_one_left vn hn).trans hv)
    have cn : 0 ≤ defect (commutators u v n) := (norm_nonneg _).trans (le_max_left _ _)
    calc
      _ ≤ _ := symmetric_commutator_bound u (commutators u v n) hu small
      _ ≤ (81/256) * defect (commutators u v n) := by gcongr; apply min_le_right
      _ ≤ (1/2) * ((1/2 : ℝ)^n * defect v) := mul_le_mul (by norm_num) ih cn (by norm_num)
      _ = _ := by rw [pow_succ]; ring
-- END READER decay_of_commutators

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Horizontal parabolic in the upper half-plane. -/
def shear (a : ℝ) : Mat2 := !![1, a; 0, 1]

/-- An inverse matrix whenever the determinant is one. -/
def adj (M : Mat2) : Mat2 := !![M 1 1, -M 0 1; -M 1 0, M 0 0]

def start (b : ℝ) : Mat2 := !![1, 0; b, 1]

def step (a : ℝ) (M : Mat2) : Mat2 := shear a * M * shear (-a) * adj M

def iterate (a b : ℝ) : ℕ → Mat2
  | 0 => start b
  | n + 1 => step a (iterate a b n)

-- BEGIN READER inverse_on_det_one
theorem inverse_on_det_one (M : Mat2) (h : M.det = 1) :
    M * adj M = 1 ∧ adj M * M = 1 := by
  rw [Matrix.det_fin_two] at h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [adj, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
-- END READER inverse_on_det_one

-- BEGIN READER det_iterate
theorem det_iterate (a b : ℝ) (n : ℕ) : (iterate a b n).det = 1 := by
  induction n with
  | zero => simp [iterate, start, Matrix.det_fin_two]
  | succ n ih =>
    have ha (t : ℝ) : (shear t).det = 1 := by simp [shear, Matrix.det_fin_two]
    have hj (M : Mat2) : (adj M).det = M.det := by
      simp [adj, Matrix.det_fin_two]
      ring
    simp [iterate, step, Matrix.det_mul, ha, hj, ih]
-- END READER det_iterate

-- BEGIN READER lower_left
theorem lower_left (a : ℝ) (M : Mat2) :
    step a M 1 0 = a * (M 1 0) ^ 2 := by
  simp only [step, Matrix.mul_apply, Fin.sum_univ_two]
  simp [shear, adj]
  ring
-- END READER lower_left

-- BEGIN READER exact_entry
theorem exact_entry (a b : ℝ) (ha : a ≠ 0) (n : ℕ) :
    iterate a b n 1 0 = (a * b) ^ (2 ^ n) / a := by
  induction n with
  | zero => simp [iterate, start, ha]
  | succ n ih =>
    rw [iterate, lower_left, ih, Nat.pow_succ, pow_mul]
    field_simp
-- END READER exact_entry

-- BEGIN READER nontrivial_commutators
theorem nontrivial_commutators (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    iterate a b n ≠ 1 ∧ iterate a b n ≠ -1 := by
  have h : 0 < iterate a b n 1 0 := by
    rw [exact_entry a b ha.ne' n]
    positivity
  constructor <;> intro e <;> rw [e] at h <;> norm_num [Matrix.one_apply] at h
-- END READER nontrivial_commutators

open scoped Matrix.Norms.Operator

def detOneUnit (m : Mat2) (h : m.det = 1) : Mat2ˣ where
  val := m
  inv := adj m
  val_inv := (inverse_on_det_one m h).1
  inv_val := (inverse_on_det_one m h).2

def shearUnit (a : ℝ) : Mat2ˣ :=
  detOneUnit (shear a) (by simp [shear, Matrix.det_fin_two])

def startUnit (b : ℝ) : Mat2ˣ :=
  detOneUnit (start b) (by simp [start, Matrix.det_fin_two])

private theorem adj_shear (a : ℝ) : adj (shear a) = shear (-a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj, shear]

private theorem adj_start (b : ℝ) : adj (start b) = start (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj, start]

private theorem shear_norm (a : ℝ) : ‖shear a - 1‖ = |a| := by
  rw [Matrix.linfty_opNorm_def, Finset.univ_fin2]
  simp [shear, Matrix.one_apply, Real.norm_eq_abs]

private theorem start_norm (b : ℝ) : ‖start b - 1‖ = |b| := by
  rw [Matrix.linfty_opNorm_def, Finset.univ_fin2]
  simp [start, Matrix.one_apply, Real.norm_eq_abs]

-- BEGIN READER defects_of_shears
theorem defects_of_shears (a b : ℝ) :
    defect (shearUnit a) = |a| ∧ defect (startUnit b) = |b| := by
  change max ‖shear a - 1‖ ‖adj (shear a) - 1‖ = |a| ∧
    max ‖start b - 1‖ ‖adj (start b) - 1‖ = |b|
  simp [adj_shear, adj_start, shear_norm, start_norm]
-- END READER defects_of_shears

private theorem unit_iterate (a b : ℝ) (n : ℕ) :
    commutators (shearUnit a) (startUnit b) n =
      detOneUnit (iterate a b n) (det_iterate a b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Units.ext
    simp only [commutators, ih, commutatorElement_def, Units.val_mul]
    change shear a * iterate a b n * adj (shear a) * adj (iterate a b n) = step a (iterate a b n)
    rw [adj_shear, step]

-- BEGIN READER arbitrarily_small_nonidentity
theorem arbitrarily_small_nonidentity (a b : ℝ)
    (ha : a ∈ Set.Ioc 0 (1/8 : ℝ)) (hb : b ∈ Set.Ioc 0 (1/8 : ℝ))
    (η : ℝ) (hη : 0 < η) :
    ∃ u ∈ Subgroup.closure ({shearUnit a, startUnit b} : Set Mat2ˣ),
      defect u < η ∧ (u : Mat2) ≠ 1 ∧ (u : Mat2) ≠ -1 := by
  have hAB := defects_of_shears a b
  rw [abs_of_pos ha.1, abs_of_pos hb.1] at hAB
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hη hb.1) (by norm_num : (1/2 : ℝ) < 1)
  let L := Subgroup.closure ({shearUnit a, startUnit b} : Set Mat2ˣ)
  have hA : shearUnit a ∈ L := Subgroup.subset_closure (by simp)
  have hB : startUnit b ∈ L := Subgroup.subset_closure (by simp)
  have inside (k : ℕ) : commutators (shearUnit a) (startUnit b) k ∈ L := by
    induction k with
    | zero => exact hB
    | succ k hk =>
      exact L.mul_mem (L.mul_mem (L.mul_mem hA hk) (L.inv_mem hA)) (L.inv_mem hk)
  refine ⟨_, inside n, ?_, ?_⟩
  · have small := decay_of_commutators (shearUnit a) (startUnit b)
        (hAB.1.le.trans ha.2) (hAB.2.le.trans hb.2) n
    rw [hAB.2] at small
    exact small.trans_lt ((lt_div_iff₀ hb.1).mp hn)
  · rw [unit_iterate]
    exact nontrivial_commutators a b ha.1 hb.1 n
-- END READER arbitrarily_small_nonidentity

-- BEGIN READER nondiscrete_subgroup
theorem nondiscrete_subgroup (a b : ℝ)
    (ha : a ∈ Set.Ioc 0 (1/8 : ℝ)) (hb : b ∈ Set.Ioc 0 (1/8 : ℝ)) :
    ¬ DiscreteTopology (Subgroup.closure ({shearUnit a, startUnit b} : Set Mat2ˣ)) := by
  let L := Subgroup.closure ({shearUnit a, startUnit b} : Set Mat2ˣ)
  intro discrete
  let : DiscreteTopology L := discrete
  let f : L → Mat2 × Mat2ᵐᵒᵖ := fun u => Units.embedProduct Mat2 (u : Mat2ˣ)
  have hf : Topology.IsEmbedding f :=
    Units.isEmbedding_embedProduct.comp Topology.IsEmbedding.subtypeVal
  obtain ⟨V,hV,hpre⟩ := hf.isInducing.isOpen_iff.mp (isOpen_discrete ({1} : Set L))
  have hone : f 1 ∈ V := by
    change (1 : L) ∈ f ⁻¹' V
    rw [hpre]
    exact Set.mem_singleton _
  obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp hV (f 1) hone
  obtain ⟨u,hu,hsmall,hne,_⟩ := arbitrarily_small_nonidentity a b ha hb η hη
  let g : L := ⟨u, hu⟩
  have hmem : f g ∈ Metric.ball (f 1) η := by
    rw [Metric.mem_ball, Prod.dist_eq]
    change max (dist (u : Mat2) 1)
      (dist (MulOpposite.op (↑u⁻¹ : Mat2)) (MulOpposite.op (1 : Mat2))) < η
    rwa [MulOpposite.dist_op, dist_eq_norm, dist_eq_norm]
  have h : g ∈ ({1} : Set L) := by rw [← hpre]; exact hball hmem
  have h1 : g = 1 := Set.mem_singleton_iff.mp h
  exact hne (congrArg (fun z : L => ((z : Mat2ˣ) : Mat2)) h1)
-- END READER nondiscrete_subgroup

private theorem image_height (M : Mat2) (h : M.det = 1) :
    (detOneUnit M h • UpperHalfPlane.I).im =
      1 / ((M 1 0)^2 + (M 1 1)^2) := by
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |M.det| * UpperHalfPlane.I.im /
    Complex.normSq ((M 1 0 : ℂ) * Complex.I + (M 1 1 : ℂ)) = _
  simp [h, UpperHalfPlane.I_im, Complex.normSq_apply, pow_two, add_comm]

-- BEGIN READER endpoint_heights
theorem endpoint_heights (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let A := shearUnit a
    let B := startUnit b
    let p := UpperHalfPlane.I
    ((A * B) • p).im = 1/(1 + b^2) ∧
    ((B * A) • p).im = 1/((1 + a*b)^2 + b^2) ∧
    ((B * A) • p).im < ((A * B) • p).im := by
  let U := shear a * start b
  let V := start b * shear a
  have hU : U.det = 1 := by simp [U, shear, start, Matrix.det_fin_two]
  have hV : V.det = 1 := by simp [V, shear, start, Matrix.det_fin_two, mul_comm]
  have hu : shearUnit a * startUnit b = detOneUnit U hU := Units.ext rfl
  have hv : startUnit b * shearUnit a = detOneUnit V hV := Units.ext rfl
  dsimp only
  rw [hu, hv, image_height U hU, image_height V hV]
  simp only [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  simp [shear, start, add_comm, mul_comm]
  have hab : 0 < a*b := mul_pos ha hb
  have hd : 1+b^2 < (1+a*b)^2+b^2 := by nlinarith [sq_nonneg (a*b)]
  rw [← one_div, ← one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [hd]
-- END READER endpoint_heights

end RicciFlowStacksProject.MargulisDisplacement

#print axioms RicciFlowStacksProject.MargulisDisplacement.short_displacement_three
#print axioms RicciFlowStacksProject.MargulisDisplacement.near_identity_nilpotent
#print axioms RicciFlowStacksProject.MargulisDisplacement.inverse_on_det_one
#print axioms RicciFlowStacksProject.MargulisDisplacement.det_iterate
#print axioms RicciFlowStacksProject.MargulisDisplacement.lower_left
#print axioms RicciFlowStacksProject.MargulisDisplacement.exact_entry
#print axioms RicciFlowStacksProject.MargulisDisplacement.nontrivial_commutators

#print axioms RicciFlowStacksProject.MargulisDisplacement.symmetric_commutator_bound
#print axioms RicciFlowStacksProject.MargulisDisplacement.decay_of_commutators

#print axioms RicciFlowStacksProject.MargulisDisplacement.defects_of_shears
#print axioms RicciFlowStacksProject.MargulisDisplacement.arbitrarily_small_nonidentity

#print axioms RicciFlowStacksProject.MargulisDisplacement.nondiscrete_subgroup
#print axioms RicciFlowStacksProject.MargulisDisplacement.endpoint_heights
