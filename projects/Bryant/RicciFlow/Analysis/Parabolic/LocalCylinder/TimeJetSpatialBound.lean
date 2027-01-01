/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.JetSourceBound

/-! # Spatial jet bounds for the actual first time derivative -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The spatial right-hand side of the original scalar coordinate PDE. -/
def coordinateEvolution (e : OrthonormalBasis ι ℝ E)
    (A : E → Matrix ι ι ℝ) (drift : E → E) (c u : E → ℝ) (x : E) : ℝ :=
  (∑ i, ∑ j, A x i j * fderiv ℝ (fderiv ℝ u) x (e i) (e j)) +
    fderiv ℝ u x (drift x) + c x * u x

/-- Actual spatial derivatives of the PDE right-hand side cost two scalar
spatial derivatives. This pointwise estimate has an explicit constant and
requires no time derivative estimate. -/
theorem norm_iteratedFDeriv_coordinateEvolution_le
    {U : Set E} (hU : IsOpen U) (e : OrthonormalBasis ι ℝ E)
    (A : E → Matrix ι ι ℝ) (drift : E → E) (c u : E → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) U)
    (hB : ContDiffOn ℝ ∞ drift U) (hc : ContDiffOn ℝ ∞ c U)
    (hu : ContDiffOn ℝ ∞ u U) {x : E} (hx : x ∈ U)
    (m : ℕ) {K S : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hAK : ∀ j ≤ m, ∀ i l, ‖iteratedFDeriv ℝ j (fun y => A y i l) x‖ ≤ K)
    (hBK : ∀ j ≤ m, ‖iteratedFDeriv ℝ j drift x‖ ≤ K)
    (hcK : ∀ j ≤ m, ‖iteratedFDeriv ℝ j c x‖ ≤ K)
    (huS : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j u x‖ ≤ S) :
    ‖iteratedFDeriv ℝ m (coordinateEvolution e A drift c u) x‖ ≤
      ((Fintype.card ι : ℝ) ^ 2 + 2) * 2 ^ m * K * S := by
  let q (i j : ι) : E → ℝ := fun y =>
    A y i j * fderiv ℝ (fderiv ℝ u) y (e i) (e j)
  let qsum : E → ℝ := fun y => ∑ i, ∑ j, q i j y
  let r : E → ℝ := fun y => fderiv ℝ u y (drift y)
  let p : E → ℝ := fun y => c y * u y
  have hdu := hu.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hddu := hdu.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hh (i j : ι) : ContDiffOn ℝ ∞
      (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) U :=
    (hddu.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hq (i j : ι) : ContDiffOn ℝ ∞ (q i j) U := (hA i j).mul (hh i j)
  have hqsum : ContDiffOn ℝ ∞ qsum U :=
    ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ => hq i j))
  have hr : ContDiffOn ℝ ∞ r U := hdu.clm_apply hB
  have hp : ContDiffOn ℝ ∞ p U := hc.mul hu
  have hqb (i l : ι) : ‖iteratedFDeriv ℝ m (q i l) x‖ ≤ 2 ^ m * K * S := by
    apply norm_iteratedFDeriv_mul_le_of_jet_bounds hU hx m
      ((hA i l).of_le (by simp)) ((hh i l).of_le (by simp)) hK
      (fun j hj => hAK j hj i l)
    intro j hj
    have h₁ := norm_iteratedFDeriv_clm_apply_const
      ((hddu.contDiffAt (hU.mem_nhds hx)).clm_apply
        (contDiffAt_const (c := e i))) (c := e l) (n := j) (by simp)
    have h₂ := norm_iteratedFDeriv_clm_apply_const
      (hddu.contDiffAt (hU.mem_nhds hx)) (c := e i) (n := j) (by simp)
    simp only [e.norm_eq_one, one_mul] at h₁ h₂
    have h := h₁.trans h₂
    simp only [norm_iteratedFDeriv_fderiv] at h
    exact h.trans (huS (j + 1 + 1) (by omega))
  have hqsb : ‖iteratedFDeriv ℝ m qsum x‖ ≤
      (Fintype.card ι : ℝ) ^ 2 * (2 ^ m * K * S) := by
    have he : iteratedFDeriv ℝ m qsum x =
        ∑ i, ∑ j, iteratedFDeriv ℝ m (q i j) x := by
      rw [show qsum = fun y => ∑ i, ∑ j, q i j y from rfl]
      rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
        ((ContDiffOn.sum (fun j _ => hq i j)).contDiffAt (hU.mem_nhds hx)).of_le (by simp))]
      apply Finset.sum_congr rfl
      intro i hi
      exact iteratedFDeriv_fun_sum_apply (fun j _ =>
        ((hq i j).contDiffAt (hU.mem_nhds hx)).of_le (by simp))
    rw [he]
    calc
      _ ≤ ∑ i, ∑ j, ‖iteratedFDeriv ℝ m (q i j) x‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
      _ ≤ ∑ i : ι, ∑ j : ι, (2 ^ m * K * S) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hqb i j))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hrb : ‖iteratedFDeriv ℝ m r x‖ ≤ 2 ^ m * S * K := by
    apply norm_iteratedFDeriv_clm_apply_le_of_jet_bounds hU hx m
      (hdu.of_le (by simp)) (hB.of_le (by simp)) hS
    · intro j hj
      rw [norm_iteratedFDeriv_fderiv]
      exact huS (j + 1) (by omega)
    · exact hBK
  have hpb : ‖iteratedFDeriv ℝ m p x‖ ≤ 2 ^ m * K * S :=
    norm_iteratedFDeriv_mul_le_of_jet_bounds hU hx m (hc.of_le (by simp))
      (hu.of_le (by simp)) hK hcK (fun j hj => huS j (by omega))
  change ‖iteratedFDeriv ℝ m (fun y => qsum y + r y + p y) x‖ ≤ _
  rw [fun_iteratedFDeriv_add_apply
    (((hqsum.add hr).contDiffAt (hU.mem_nhds hx)).of_le (by simp))
    ((hp.contDiffAt (hU.mem_nhds hx)).of_le (by simp)),
    fun_iteratedFDeriv_add_apply
      ((hqsum.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
      ((hr.contDiffAt (hU.mem_nhds hx)).of_le (by simp))]
  have ht : ‖iteratedFDeriv ℝ m qsum x + iteratedFDeriv ℝ m r x +
      iteratedFDeriv ℝ m p x‖ ≤ ‖iteratedFDeriv ℝ m qsum x‖ +
        ‖iteratedFDeriv ℝ m r x‖ + ‖iteratedFDeriv ℝ m p x‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  exact (ht.trans (add_le_add (add_le_add hqsb hrb) hpb)).trans_eq (by ring)

/-- The actual first time derivative within the original closed slab has
all finite spatial jets controlled by spatial jets of the scalar field.
The endpoint uses the original PDE, not a future-time extension. -/
theorem norm_iteratedFDeriv_time_derivative_le
    {a b t : ℝ} {U : Set E} (hU : IsOpen U) (e : OrthonormalBasis ι ℝ E)
    (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E) (c u : ℝ → E → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A t y i j) U)
    (hB : ContDiffOn ℝ ∞ (drift t) U) (hc : ContDiffOn ℝ ∞ (c t) U)
    (hu : ContDiffOn ℝ ∞ (u t) U) {x : E} (hx : x ∈ U)
    (hPDE : ∀ y ∈ U, cylinderOperator a b e A drift u t y = c t y * u t y)
    (m : ℕ) {K S : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hAK : ∀ j ≤ m, ∀ i l, ‖iteratedFDeriv ℝ j (fun y => A t y i l) x‖ ≤ K)
    (hBK : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (drift t) x‖ ≤ K)
    (hcK : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (c t) x‖ ≤ K)
    (huS : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j (u t) x‖ ≤ S) :
    ‖iteratedFDeriv ℝ m (fun y => derivWithin (fun s => u s y) (Icc a b) t) x‖ ≤
      ((Fintype.card ι : ℝ) ^ 2 + 2) * 2 ^ m * K * S := by
  have he : (fun y => derivWithin (fun s => u s y) (Icc a b) t) =ᶠ[𝓝 x]
      coordinateEvolution e (A t) (drift t) (c t) (u t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h := hPDE y hy
    unfold cylinderOperator at h
    unfold coordinateEvolution
    linarith
  rw [(he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds]
  exact norm_iteratedFDeriv_coordinateEvolution_le hU e (A t) (drift t) (c t) (u t)
    hA hB hc hu hx m hK hS hAK hBK hcK huS

end RicciFlow.Analysis.Parabolic.LocalCylinder
