/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RescaledStableJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.NormalChartEquation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring

/-! # Bounds for the full Lichnerowicz operator in a varying metric -/

noncomputable section
open Manifold Filter Set Asymptotics
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Two" => Tensor0SField (I := I₄) (M := Cart) ∞ 2
variable {ι : Type*} {L : Filter ι}
private abbrev Bound (L : Filter ι) (h : ι → ℝ) := h =O[L] (fun _ => (1 : ℝ))

private theorem bound_iff {h : ι → ℝ} : Bound L h ↔ ∃ B : ℝ, ∀ᶠ i in L, |h i| ≤ B := by
  simp only [Bound,isBigO_iff, Real.norm_eq_abs, abs_one, mul_one]

private theorem bound_mul {u v : ι → ℝ} (hu : Bound L u) (hv : Bound L v) :
    Bound L (fun i => u i * v i) := by
  simpa only [mul_one] using hu.mul hv

private theorem bound_sum {κ : Type*} [Fintype κ] {U : κ → ι → ℝ} (h : ∀ j, Bound L (U j)) :
    Bound L (fun i => ∑ j, U j i) := by
  have he : (fun i => ∑ j, U j i) = ∑ j, U j := by
    funext i
    rw [Finset.sum_apply]
  rw [he]
  exact IsBigO.sum fun j _ => h j

private theorem bound_product {κ : Type*} [Fintype κ] {U : κ → ι → ℝ} (h : ∀ j, Bound L (U j)) :
    Bound L (fun i => ∏ j, U j i) := by
  classical
  have aux (s : Finset κ) : Bound L (fun i => ∏ j ∈ s, U j i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (isBigO_refl (fun _ : ι => (1 : ℝ)) L)
    | insert a s ha ih => simpa [Finset.prod_insert ha] using bound_mul (h a) ih
  exact aux Finset.univ

private theorem bound_slots (G : ι → SmoothRiemannianMetric I₄ Cart) (x : ι → Cart)
    {k : ℕ} (A : ∀ i, Tensor0SSpace k I₄ (x i)) (V : ι → Fin k → Cart)
    (hA : Bound L (fun i => √(normSq0S (G i) (x i) k (A i))))
    (hV : ∀ j, Bound L (fun i => √((G i).inner (x i) (V i j) (V i j)))) :
    Bound L (fun i => A i (V i)) := by
  apply IsBigO.trans (g := fun i => √(normSq0S (G i) (x i) k (A i)) *
    ∏ j, √((G i).inner (x i) (V i j) (V i j))) _ (bound_mul hA (bound_product hV))
  apply IsBigO.of_bound' (.of_forall fun i => ?_)
  obtain ⟨e,he⟩ := exists_orthonormal_basis (G i) (x i)
  exact (abs_apply_le_sqrt_normSq0S (G i) (x i) k e he (A i) (V i)).trans
    (le_abs_self _)

private theorem bound_contraction {κ : Type*} [Fintype κ]
    (Z D R A : ι → κ → κ → ℝ) (P Q U V : ι → κ → ℝ)
    (hZ : ∀ i j, Bound L (fun a => Z a i j)) (hD : ∀ i j, Bound L (fun a => D a i j))
    (hR : ∀ i j, Bound L (fun a => R a i j)) (hA : ∀ i j, Bound L (fun a => A a i j))
    (hP : ∀ i, Bound L (fun a => P a i)) (hQ : ∀ i, Bound L (fun a => Q a i))
    (hU : ∀ i, Bound L (fun a => U a i)) (hV : ∀ i, Bound L (fun a => V a i)) :
    Bound L (fun a => contractionPolynomial (Z a) (D a) (R a) (A a) (P a) (Q a) (U a) (V a)) := by
  unfold contractionPolynomial
  apply IsBigO.sub
  · apply IsBigO.sub
    · apply IsBigO.add
      · exact bound_sum fun i => bound_sum fun j => bound_mul (hZ i j) (hD i j)
      · apply bound_mul (tendsto_const_nhds.isBigO_one ℝ)
        exact bound_sum fun i => bound_sum fun j => bound_sum fun k => bound_sum fun l =>
          bound_mul (bound_mul (bound_mul (hZ i k) (hZ j l)) (hR i j)) (hA k l)
    · exact bound_sum fun i => bound_sum fun j => bound_mul (bound_mul (hZ i j) (hP j)) (hQ i)
  · exact bound_sum fun i => bound_sum fun j => bound_mul (bound_mul (hZ i j) (hU j)) (hV i)

set_option backward.isDefEq.respectTransparency false in
/-- Bounds on the intrinsic tensor, curvature and second tensor derivative
bound the full Lichnerowicz operator on two bounded tangent vectors. -/
theorem lichnerowiczValue_isBigO_one (G : ι → SmoothRiemannianMetric I₄ Cart)
    (A : ι → Two) (x u v : ι → Cart)
    (hA : (fun i => covariantJetSize (G i) (A i) 0 (x i)) =O[L] (fun _ => (1 : ℝ)))
    (hD : (fun i => covariantJetSize (G i) (A i) 2 (x i)) =O[L] (fun _ => (1 : ℝ)))
    (hC : (fun i => covariantJetSize (G i) (metricRm04 (G i)) 0 (x i)) =O[L] (fun _ => (1 : ℝ)))
    (hRic : (fun i => covariantJetSize (G i) (metricRicci (G i)) 0 (x i)) =O[L]
      (fun _ => (1 : ℝ)))
    (hu : (fun i => √((G i).inner (x i) (u i) (u i))) =O[L] (fun _ => (1 : ℝ)))
    (hv : (fun i => √((G i).inner (x i) (v i) (v i))) =O[L] (fun _ => (1 : ℝ))) :
    (fun i => lichnerowiczValue (G i) (A i) (x i) (u i) (v i)) =O[L] (fun _ => (1 : ℝ)) := by
  choose e he using fun i => BryantComparison.exists_frame (G i) (x i) finrank_euclideanSpace_fin
  have hb (j : Fin 4) : Bound L (fun i => √((G i).inner (x i) (e i j) (e i j))) := by
    apply bound_iff.mpr ⟨1,.of_forall fun i => ?_⟩
    rw [he i j j]
    norm_num
  have h2 (a b : ι → Cart)
      (ha : Bound L (fun i => √((G i).inner (x i) (a i) (a i))))
      (hb' : Bound L (fun i => √((G i).inner (x i) (b i) (b i)))) :
      Bound L (fun i => A i (x i) (vec2 (I := I₄) (a i) (b i))) := by
    apply bound_slots G x _ (fun i => vec2 (I := I₄) (x := x i) (a i) (b i)) hA
    intro j
    fin_cases j
    · exact ha
    · exact hb'
  have h4 (k l : Fin 4) : Bound L (fun i => iterCov (G i) 2 (A i) 2 (x i)
      (vec4 (I := I₄) (e i k) (e i l) (u i) (v i))) := by
    apply bound_slots G x _ _ hD
    intro j
    fin_cases j
    · exact hb k
    · exact hb l
    · exact hu
    · exact hv
  have hRm (k l : Fin 4) : Bound L (fun i =>
      metricRm04StandardAt (G i) (x i) (u i) (e i k) (e i l) (v i)) := by
    change Bound L (fun i => metricRm04 (G i) (x i) (vec4 (I := I₄) (u i) (e i k) (e i l) (v i)))
    apply bound_slots G x _ _ hC
    intro j
    fin_cases j
    · exact hu
    · exact hb k
    · exact hb l
    · exact hv
  have hRic' (a : ι → Cart) (ha : Bound L (fun i => √((G i).inner (x i) (a i) (a i))))
      (k : Fin 4) : Bound L (fun i => ricciTensor (G i) (x i) (a i) (e i k)) := by
    have heq i := metricRicciAt_apply_eq_ricciTensor (G i) (x i) (a i) (e i k)
    apply IsBigO.congr' _ (.of_forall fun i => heq i) .rfl
    apply bound_slots G x _ (fun i => vec2 (I := I₄) (x := x i) (a i) (e i k)) hRic
    intro j
    fin_cases j
    · exact ha
    · exact hb k
  have hh i := (lichnerowiczValue_eq_frame (G i) (A i) (x i) (e i) (he i) (u i) (v i)).trans
    (frameLichnerowicz_fixed_basis (G i) (A i) (e i) (he i) (e i) _
      (metricInverseInBasis_of_orthonormal (G i) (e i) (he i)) (u i) (v i))
  simp_rw [hh]
  apply bound_contraction
  · intro k l
    exact tendsto_const_nhds.isBigO_one ℝ
  · exact h4
  · exact hRm
  · exact fun k l => h2 _ _ (hb k) (hb l)
  · exact hRic' u hu
  · exact fun k => h2 _ _ (hb k) hv
  · exact hRic' v hv
  · exact fun k => h2 _ _ hu (hb k)

end BryantLaw
