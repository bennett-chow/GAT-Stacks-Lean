/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.EndJetAlgebra

/-! # Covariant end-scale estimates under the operations in the Gauss formula

These rules extend the weighted Leibniz algebra with permutation, a metric trace
and one covariant derivative. A trace preserves the decay exponent even though
it removes two covariant slots.
-/

noncomputable section
open Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {k l d : ℕ}
local notation "Field" => Tensor0SField (I := I₄) (M := M) (n := ∞)

theorem EndScaleJets.of_le_weight {A : Field k} {e : ℕ}
    (hA : EndScaleJets g f A d) (he : e ≤ d) : EndScaleJets g f A e := by
  apply endScaleJets_of_single
  intro j
  obtain ⟨K,hK,h⟩ := hA j
  refine ⟨K,hK,?_⟩
  filter_upwards [h,tendsto_comap.eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  exact (hx j le_rfl).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hx₁))
      (Nat.add_le_add_right he j)) hK)

theorem EndScaleJets.covStep {A : Field k} (hA : EndScaleJets g f A d) :
    EndScaleJets g f (covStep g k A) (d+1) := by
  apply endScaleJets_of_single
  intro j
  obtain ⟨K,hK,h⟩ := hA (j+1)
  refine ⟨K,hK,h.mono fun x hx => ?_⟩
  rw [show CheegerGromovCompactness.covStep g k A = metricNabla0S g A from rfl,
    covariantJetSize_derivative]
  simpa only [show (d+1)+j = d+(j+1) by omega] using hx (j+1) le_rfl

theorem EndScaleJets.permute {A : Field k} (hA : EndScaleJets g f A d) (e : Fin k ≃ Fin l) :
    EndScaleJets g f (Tensor0SField.domDomCongr ∞ e A) d := by
  apply endScaleJets_of_single
  intro j
  obtain ⟨K,hK,h⟩ := hA j
  refine ⟨K,hK,h.mono fun x hx => ?_⟩
  obtain ⟨b,hb⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  exact (congrArg Real.sqrt (normSq0S_iterCov_domDomCongr g e A j x b
    (metricInverseInBasis_of_orthonormal g b hb))).le.trans (hx j le_rfl)

theorem EndScaleJets.metricTrace {A : Field (k + 2)} (hA : EndScaleJets g f A d) :
    EndScaleJets g f (metricTraceFirstTwoField g A) d := by
  apply endScaleJets_of_single
  intro j
  obtain ⟨K,hK,h⟩ := hA j
  refine ⟨√((4 : ℝ)^(k+j+2)) * K, by positivity, h.mono fun x hx => ?_⟩
  exact (covariantJetSize_trace g A j x).trans
    ((mul_le_mul_of_nonneg_left (hx j le_rfl) (Real.sqrt_nonneg _)).trans_eq (mul_assoc ..).symm)

theorem EndScaleJets.finset_sum {ι : Type*} (s : Finset ι) (A : ι → Field k)
    (hA : ∀ i ∈ s, EndScaleJets g f (A i) d) : EndScaleJets g f (∑ i ∈ s, A i) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply endScaleJets_of_single
    intro j
    refine ⟨0,le_rfl,Eventually.of_forall fun x => ?_⟩
    simpa using (covariantJetSize_smul g 0 (0 : Field k) j x).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h₁ := hA a (Finset.mem_insert_self ..)
    have h₂ := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
    simpa using h₁.sub (h₂.smul (-1))

end BryantBlueprint.NormalEndChart
