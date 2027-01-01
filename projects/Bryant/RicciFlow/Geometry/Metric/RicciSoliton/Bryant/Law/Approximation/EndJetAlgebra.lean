/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.InterpolationRate
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.JetAlgebra
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.EndJetScale

/-! # Tensor products and sums at the end curvature scale -/

noncomputable section
open Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {k l : ℕ}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- All covariant derivatives admit the indicated integral powers of the inverse length scale. -/
def EndScaleJets (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯) {k : ℕ}
    (A : Field k) (d : ℕ) : Prop :=
  ∀ m, ∃ K ≥ 0, ∀ᶠ x in comap (f : M → ℝ) atTop, ScaleJetBound g A x m d (√(f x))⁻¹ K

theorem endScaleJets_of_single {A : Field k} {d : ℕ}
    (h : ∀ j : ℕ, ∃ K ≥ 0, ∀ᶠ x in comap (f : M → ℝ) atTop,
      covariantJetSize g A j x ≤ K * (√(f x))⁻¹ ^ (d + j)) : EndScaleJets g f A d := by
  intro m
  induction m with
  | zero =>
    obtain ⟨K,hK,hK'⟩ := h 0
    refine ⟨K,hK,hK'.mono fun x hx j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hx
  | succ m ih =>
    obtain ⟨K,hK,hK'⟩ := ih
    obtain ⟨L,hL,hL'⟩ := h (m+1)
    refine ⟨max K L,le_max_of_le_left hK,?_⟩
    filter_upwards [hK',hL'] with x hx hx' j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact (hx j (by omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact hx'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem endScaleJets_of_normSq {A : Field k} {d : ℕ} (C : NormalEndChart g f)
    (h : ∀ j : ℕ, ∃ K ≥ 0, ∀ᶠ v in comap (norm : Euc 4 → ℝ) atTop,
      normSq0S g (C.chart v) (k + j) (iterCov g k A j (C.chart v)) ≤ K / ‖v‖ ^ (d + j)) :
    EndScaleJets g f A d := by
  apply endScaleJets_of_single
  intro j
  obtain ⟨K,hK,hK'⟩ := h j
  refine ⟨√K,Real.sqrt_nonneg _,?_⟩
  obtain ⟨S,hS⟩ := C.tail_to_potential (P := fun x =>
    covariantJetSize g A j x ≤ √K * (√(f x))⁻¹ ^ (d+j)) (by
    filter_upwards [hK',tendsto_comap.eventually_gt_atTop C.start] with v hv hr
    rw [C.potential_eq v ((C.source_iff v).mpr hr)]
    have hs : √(‖v‖ ^ (d+j)) = (√‖v‖) ^ (d+j) := by
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_comm]
    apply (Real.sqrt_le_sqrt hv).trans_eq
    rw [Real.sqrt_div hK,hs,inv_pow,div_eq_mul_inv])
  exact eventually_comap.mpr ((eventually_ge_atTop S).mono fun _ hu x heq => hS x (heq ▸ hu))

theorem EndScaleJets.potentialJetDecay {A : Field k} {d : ℕ} (h : EndScaleJets g f A d) (j : ℕ) :
    PotentialJetDecay g f A j (((d : ℝ) + j) / 2) := by
  obtain ⟨K,hK,hK'⟩ := h j
  refine ⟨K,hK,?_⟩
  filter_upwards [hK',tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx hp
  apply (hx j le_rfl).trans_eq
  congr 1
  rw [inv_pow,Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_neg hp.le]
  push_cast
  congr 1
  ring

theorem EndScaleJets.sub {A B : Field k} {d : ℕ}
    (hA : EndScaleJets g f A d) (hB : EndScaleJets g f B d) : EndScaleJets g f (A - B) d := by
  intro m
  obtain ⟨K,hK,h⟩ := hA m
  obtain ⟨L,hL,h'⟩ := hB m
  refine ⟨K+L,add_nonneg hK hL,?_⟩
  filter_upwards [h,h'] with x hx hx' j hj
  have hsum := covariantJetSize_add g A ((-1 : ℝ) • B) j x
  rw [covariantJetSize_smul,neg_one_smul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] at hsum
  exact hsum.trans ((add_le_add (hx j hj) (hx' j hj)).trans_eq (add_mul ..).symm)

theorem EndScaleJets.smul {A : Field k} {d : ℕ}
    (hA : EndScaleJets g f A d) (t : ℝ) : EndScaleJets g f (t • A) d := by
  intro m
  obtain ⟨K,hK,h⟩ := hA m
  refine ⟨|t| * K,mul_nonneg (abs_nonneg _) hK,?_⟩
  filter_upwards [h] with x hx j hj
  rw [covariantJetSize_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx j hj) (abs_nonneg _)

theorem EndScaleJets.product {A : Field k} {B : Field l} {a b : ℕ}
    (hA : EndScaleJets g f A a) (hB : EndScaleJets g f B b) :
    EndScaleJets g f (tensor0SFieldProduct ∞ A B) (a+b) := by
  intro m
  obtain ⟨K,hK,hK'⟩ := hA m
  obtain ⟨L,hL,hL'⟩ := hB m
  refine ⟨2^m*(K*L),by positivity,?_⟩
  filter_upwards [hK',hL'] with x hx hx' j hj
  let w := (√(f x))⁻¹
  let V := K*L*w^(a+b+j)
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  obtain ⟨e,he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  apply (iterCov_product_sqrtNormSq_le g x e
    (metricInverseInBasis_of_orthonormal g e he) j A B).trans
  change (∑ c ∈ Finset.range (j+1), (j.choose c : ℝ)*covariantJetSize g A c x*
    covariantJetSize g B (j-c) x) ≤ _
  calc
    _ ≤ ∑ c ∈ Finset.range (j+1), (j.choose c : ℝ)*V := by
      apply Finset.sum_le_sum
      intro c hc
      have hc' := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ (K*w^(a+c))*(L*w^(b+(j-c))) := mul_le_mul (hx _ (hc'.trans hj))
          (hx' _ ((Nat.sub_le ..).trans hj)) (covariantJetSize_nonneg ..)
          (mul_nonneg hK (pow_nonneg hw _))
        _ = V := by
          dsimp only [V]
          rw [show a+b+j = (a+c)+(b+(j-c)) by omega,pow_add]
          ring
    _ = 2^j*V := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose j
    _ ≤ 2^m*V := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
      (by dsimp only [V]; positivity)
    _ = _ := by dsimp only [V,w]; ring

end BryantBlueprint.NormalEndChart
