/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.InterpolationRate
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.JetAlgebra
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.EndJetScale

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.RestrictionBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RescaledJetBounds

/-! # Covariant tensor bounds at varying spatial scales and locations -/

noncomputable section
open Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Tensor
open BryantBlueprint BryantLaw NormalEndChart
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {k l d : ℕ}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

variable {Z : Type*} {locus : Filter Z} {p : Z → M} {scale : Z → ℝ≥0}

/-- At the specified spatial marks, each covariant derivative of order j is
uniformly bounded by a constant times the j+d power of the inverse length scale. -/
def ScaledTensorJets (g : SmoothRiemannianMetric I₄ M) (locus : Filter Z)
    (p : Z → M) (scale : Z → ℝ≥0) {k : ℕ} (A : Field k) (d : ℕ) : Prop :=
  ∀ m, ∃ K ≥ 0, ∀ᶠ z in locus, ScaleJetBound g A (p z) m d (scale z) K

theorem scaledTensorJets_of_single {A : Field k} {d : ℕ}
    (h : ∀ j : ℕ, ∃ K ≥ 0, ∀ᶠ z in locus,
      covariantJetSize g A j (p z) ≤ K * (scale z : ℝ) ^ (d + j)) :
    ScaledTensorJets g locus p scale A d := by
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

theorem ScaledTensorJets.sub {A B : Field k} {d : ℕ}
    (hA :
    ScaledTensorJets g locus p scale A d) (hB :
    ScaledTensorJets g locus p scale B d) :
    ScaledTensorJets g locus p scale (A - B) d := by
  intro m
  obtain ⟨K,hK,h⟩ := hA m
  obtain ⟨L,hL,h'⟩ := hB m
  refine ⟨K+L,add_nonneg hK hL,?_⟩
  filter_upwards [h,h'] with z hx hx' j hj
  have hsum := covariantJetSize_add g A ((-1 : ℝ) • B) j (p z)
  rw [covariantJetSize_smul,neg_one_smul,← sub_eq_add_neg,abs_neg,abs_one,one_mul] at hsum
  exact hsum.trans ((add_le_add (hx j hj) (hx' j hj)).trans_eq (add_mul ..).symm)

theorem ScaledTensorJets.smul {A : Field k} {d : ℕ}
    (hA :
    ScaledTensorJets g locus p scale A d) (t : ℝ) :
    ScaledTensorJets g locus p scale (t • A) d := by
  intro m
  obtain ⟨K,hK,h⟩ := hA m
  refine ⟨|t| * K,mul_nonneg (abs_nonneg _) hK,?_⟩
  filter_upwards [h] with z hx j hj
  rw [covariantJetSize_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx j hj) (abs_nonneg _)

theorem ScaledTensorJets.product {A : Field k} {B : Field l} {a b : ℕ}
    (hA : ScaledTensorJets g locus p scale A a) (hB : ScaledTensorJets g locus p scale B b) :
    ScaledTensorJets g locus p scale (tensor0SFieldProduct ∞ A B) (a+b) := by
  intro m
  obtain ⟨K,hK,hK'⟩ := hA m
  obtain ⟨L,hL,hL'⟩ := hB m
  refine ⟨2^m*(K*L),by positivity,?_⟩
  filter_upwards [hK',hL'] with z hx hx' j hj
  let w : ℝ := scale z
  let V := K*L*w^(a+b+j)
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  obtain ⟨e,he⟩ := BryantComparison.exists_frame g (p z) finrank_euclideanSpace_fin
  apply (iterCov_product_sqrtNormSq_le g (p z) e
    (metricInverseInBasis_of_orthonormal g e he) j A B).trans
  change (∑ c ∈ Finset.range (j+1), (j.choose c : ℝ)*covariantJetSize g A c (p z)*
    covariantJetSize g B (j-c) (p z)) ≤ _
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

theorem ScaledTensorJets.of_le_weight {A : Field k} {e : ℕ}
    (hA : ScaledTensorJets g locus p scale A d) (he : e ≤ d)
    (hscale : ∀ᶠ z in locus, scale z ≤ 1) : ScaledTensorJets g locus p scale A e := by
  apply scaledTensorJets_of_single
  intro j
  obtain ⟨K,hK,h⟩ := hA j
  refine ⟨K,hK,?_⟩
  filter_upwards [h, hscale] with x hx hx₁
  exact (hx j le_rfl).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (by exact_mod_cast hx₁)
      (Nat.add_le_add_right he j)) hK)

theorem ScaledTensorJets.covStep {A : Field k} (hA : ScaledTensorJets g locus p scale A d) :
    ScaledTensorJets g locus p scale (covStep g k A) (d+1) := by
  apply scaledTensorJets_of_single
  intro j
  obtain ⟨K,hK,h⟩ := hA (j+1)
  refine ⟨K,hK,h.mono fun x hx => ?_⟩
  rw [show CheegerGromovCompactness.covStep g k A = metricNabla0S g A from rfl,
    covariantJetSize_derivative]
  simpa only [show (d+1)+j = d+(j+1) by omega] using hx (j+1) le_rfl

theorem ScaledTensorJets.permute {A : Field k} (hA :
    ScaledTensorJets g locus p scale A d) (e : Fin k ≃ Fin l) :
    ScaledTensorJets g locus p scale (Tensor0SField.domDomCongr ∞ e A) d := by
  apply scaledTensorJets_of_single
  intro j
  obtain ⟨K,hK,h⟩ := hA j
  refine ⟨K,hK,h.mono fun x hx => ?_⟩
  obtain ⟨b,hb⟩ := BryantComparison.exists_frame g (p x) finrank_euclideanSpace_fin
  exact (congrArg Real.sqrt (normSq0S_iterCov_domDomCongr g e A j (p x) b
    (metricInverseInBasis_of_orthonormal g b hb))).le.trans (hx j le_rfl)

theorem ScaledTensorJets.metricTrace {A : Field (k + 2)} (hA :
    ScaledTensorJets g locus p scale A d) :
    ScaledTensorJets g locus p scale (metricTraceFirstTwoField g A) d := by
  apply scaledTensorJets_of_single
  intro j
  obtain ⟨K,hK,h⟩ := hA j
  refine ⟨√((4 : ℝ)^(k+j+2)) * K, by positivity, h.mono fun x hx => ?_⟩
  exact (covariantJetSize_trace g A j (p x)).trans
    ((mul_le_mul_of_nonneg_left (hx j le_rfl) (Real.sqrt_nonneg _)).trans_eq (mul_assoc ..).symm)

theorem ScaledTensorJets.finset_sum {ι : Type*} (s : Finset ι) (A : ι → Field k)
    (hA : ∀ i ∈ s, ScaledTensorJets g locus p scale (A i) d) :
    ScaledTensorJets g locus p scale (∑ i ∈ s, A i) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply scaledTensorJets_of_single
    intro j
    refine ⟨0,le_rfl,Eventually.of_forall fun x => ?_⟩
    simpa using (covariantJetSize_smul g 0 (0 : Field k) j (p x)).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h₁ := hA a (Finset.mem_insert_self ..)
    have h₂ := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
    simpa using h₁.sub (h₂.smul (-1))

theorem ScaledTensorJets.ricci_of_curvature
    (h : ScaledTensorJets g locus p scale (metricRm04 g) 2) :
    ScaledTensorJets g locus p scale (metricRicci g) 2 := by
  apply scaledTensorJets_of_single
  intro j
  obtain ⟨K, hK, hb⟩ := h j
  refine ⟨√((Module.finrank ℝ Cart : ℝ) ^ ((2 + j) + 2)) * K,
    mul_nonneg (Real.sqrt_nonneg _) hK, hb.mono fun z hz => ?_⟩
  exact (ricciJet_le_curvature g j (p z)).trans
    ((mul_le_mul_of_nonneg_left (hz j le_rfl) (Real.sqrt_nonneg _)).trans_eq (mul_assoc ..).symm)

theorem ScaledTensorJets.scalar_of_ricci
    (h : ScaledTensorJets g locus p scale (metricRicci g) 2) :
    ScaledTensorJets g locus p scale (scalarCurvatureTensor g) 2 := by
  apply scaledTensorJets_of_single
  intro j
  obtain ⟨K, hK, hb⟩ := h j
  refine ⟨√((Module.finrank ℝ Cart : ℝ) ^ ((0 + j) + 2)) * K,
    mul_nonneg (Real.sqrt_nonneg _) hK, hb.mono fun z hz => ?_⟩
  exact (scalarJet_le_ricci g j (p z)).trans
    ((mul_le_mul_of_nonneg_left (hz j le_rfl) (Real.sqrt_nonneg _)).trans_eq (mul_assoc ..).symm)

end BryantBlueprint.SphericalEnd
