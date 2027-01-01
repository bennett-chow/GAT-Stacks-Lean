/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPatch

/-! # Uniform multiplicity of transverse linear slices -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open MvPolynomial

/-- A single count for all transverse linear slices of the fixed
polynomial system. Only the zeros under consideration must be simple. -/
def nativeDiscMarkingCountContract : Prop :=
  ∀ {n k : ℕ} (P : Fin k → MvPolynomial (Fin n) ℂ), k ≤ n →
    let Q := fun y i => MvPolynomial.eval y (P i)
    ∃ N : ℕ, ∀ (L : (Fin n → ℂ) →L[ℂ] (Fin (n - k) → ℂ))
      (b : Fin (n - k) → ℂ) (S : Set (Fin n → ℂ)),
      (∀ x ∈ S, Q x = 0 ∧ L x = b ∧ ∀ v, fderiv ℂ Q x v = 0 → L v = 0 → v = 0) →
      S.Finite ∧ S.ncard ≤ N

private lemma bounded_difference {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    ∃ d : ℕ, ∀ x : Fin n → ℂ, ∃ Q : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ j, (Q j).totalDegree ≤ d) ∧
      (∀ y, (∑ j, eval y (Q j) * (y j - x j)) = eval y p - eval x p) ∧
      ∀ j, eval x (Q j) = eval x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => ⟨fun _ => 0, by simp, by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨d, hd⟩ := hp
    obtain ⟨e, he⟩ := hq
    refine ⟨max d e, fun x => ?_⟩
    obtain ⟨Q, h₁, hQ, hQ'⟩ := hd x
    obtain ⟨R, h₂, hR, hR'⟩ := he x
    refine ⟨fun j => Q j + R j, fun j => (totalDegree_add _ _).trans (max_le_max (h₁ j) (h₂ j)),
      ?_, fun j => by simp only [map_add, hQ', hR']⟩
    intro y
    simp only [map_add, add_mul, Finset.sum_add_distrib, hQ, hR]
    ring
  | mul_X p i hp =>
    obtain ⟨d, hd⟩ := hp
    refine ⟨d + 1, fun x => ?_⟩
    obtain ⟨Q, h₁, hQ, hQ'⟩ := hd x
    refine ⟨fun j => Q j * X i + C (if j = i then eval x p else 0), ?_, ?_, ?_⟩
    · intro j
      refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (h₁ j) (totalDegree_X i).le)
    · intro y
      simp only [map_add, map_mul, eval_X, eval_C, add_mul, Finset.sum_add_distrib,
        mul_right_comm _ (y i) (y _ - x _), ← Finset.sum_mul, hQ, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    intro j
    rw [pderiv_mul, pderiv_X]
    by_cases h : i = j
    · subst j
      simp [hQ', add_comm]
    simp [hQ', h, Ne.symm h]

private lemma degree_of_determinant {n d : ℕ}
    (B : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ))
    (hb : ∀ i j, (B i j).totalDegree ≤ d) : B.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb (σ i) i)

private lemma interpolation_count {n : ℕ} (d : ℕ) (S : Set (Fin n → ℂ))
    (h : ∀ x ∈ S, ∃ P : MvPolynomial (Fin n) ℂ, P.totalDegree ≤ d ∧
      eval x P ≠ 0 ∧ ∀ y ∈ S, y ≠ x → eval y P = 0) :
    S.Finite ∧ S.ncard ≤ Module.finrank ℂ (restrictTotalDegree (Fin n) ℂ d) := by
  classical
  choose p hp he hz using fun x : S => h x x.property
  let W := restrictTotalDegree (Fin n) ℂ d
  let v : S → W := fun x => ⟨p x, (mem_restrictTotalDegree _ _ _).mpr (hp x)⟩
  have hi : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro t f hs x hx
    have hh := congrArg (fun q : W => eval x.val q.val) hs
    change eval x.val (W.subtype (∑ i ∈ t, f i • v i)) = eval x.val (W.subtype 0) at hh
    simp only [_root_.map_sum, map_smul, _root_.map_zero, smul_eq_C_mul, map_mul, eval_C] at hh
    rw [Finset.sum_eq_single_of_mem x hx] at hh
    · exact (mul_eq_zero.mp hh).resolve_right (he x)
    intro y _ hne
    have hy : eval x.val (p y) = 0 :=
      hz y _ x.property (fun hxy => hne (Subtype.ext hxy.symm))
    exact mul_eq_zero_of_right _ hy
  have hS : S.Finite := hi.finite
  let : Fintype S := hS.fintype
  exact ⟨hS, by simpa [Set.ncard, Nat.card_eq_fintype_card] using hi.fintype_card_le_finrank⟩

open private polynomial_smooth polynomial_derivative from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal
open private direction_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceBorder

private lemma polynomial_rows {n k : ℕ} (P : Fin k → MvPolynomial (Fin n) ℂ) :
    let Q := fun y i => eval y (P i)
    ∃ d : ℕ, ∀ x : Fin n → ℂ,
      ∃ B : Fin k → Fin n → MvPolynomial (Fin n) ℂ,
        (∀ i j, (B i j).totalDegree ≤ d) ∧
        (∀ y i, (∑ j, eval y (B i j) * (y j - x j)) = Q y i - Q x i) ∧
        ∀ v i, (∑ j, eval x (B i j) * v j) = fderiv ℂ Q x v i := by
  intro Q
  choose d hd using fun i => bounded_difference (P i)
  refine ⟨Finset.univ.sup d, fun x => ?_⟩
  choose B hb he hp using fun i => hd i x
  refine ⟨B, fun i j => (hb i j).trans (Finset.le_sup (Finset.mem_univ i)),
    fun y i => he i y, ?_⟩
  intro v i
  have hq : ContDiff ℂ 2 Q := contDiff_pi.mpr fun i => polynomial_smooth (P i)
  rw [direction_sum (fderiv ℂ Q x) v i]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := DFunLike.congr_fun (fderiv_apply (hq.differentiable (by decide) x) i)
    (Pi.single j 1)
  rw [hp, mul_comm]
  exact congrArg (v j * ·) ((polynomial_derivative (P i) x j).symm.trans hj)

/-- Add arbitrary linear rows to the bounded divided differences.
The resulting determinants separate all simple intersections in a
single finite dimensional space independent of the slice. -/
theorem native_disc_marking_count : nativeDiscMarkingCountContract := by
  intro n k P hk Q
  obtain ⟨d, h⟩ := polynomial_rows P
  let I := Fin k ⊕ Fin (n - k)
  let e : Fin n ≃ I := Fintype.equivOfCardEq (by simp [I, Nat.add_sub_of_le hk])
  refine ⟨Module.finrank ℂ (restrictTotalDegree (Fin n) ℂ (n * d)), ?_⟩
  intro L b S hs
  apply interpolation_count
  intro x hx
  obtain ⟨hQ, hL, hinj⟩ := hs x hx
  obtain ⟨B, hb, he, hp⟩ := h x
  let A := fun i j => (C (L (Pi.single j 1) i) : MvPolynomial (Fin n) ℂ)
  let M := Matrix.of fun i => Sum.elim B A (e i)
  have hd (i j) : (M i j).totalDegree ≤ d := by
    change (Sum.elim B A (e i) j).totalDegree ≤ d
    cases e i with
    | inl l => exact hb l j
    | inr l => simp [A]
  have hl (y v : Fin n → ℂ) (i) : (∑ j, eval y (A i j) * v j) = L v i := by
    simp only [A, eval_C, direction_sum L v i]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨M.det, degree_of_determinant M hd, ?_, ?_⟩
  · rw [RingHom.map_det]
    intro hz
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hr (i : I) : (∑ j, eval x (Sum.elim B A i j) * v j) = 0 := by
      obtain ⟨a, rfl⟩ := e.surjective i
      exact congrFun hv' a
    apply hv
    apply hinj
    · funext i
      have hi := hr (Sum.inl i)
      simp only [Sum.elim_inl] at hi
      exact (hp v i).symm.trans hi
    funext i
    have hi := hr (Sum.inr i)
    simp only [Sum.elim_inr] at hi
    exact (hl x v i).symm.trans hi
  intro y hy hne
  rw [RingHom.map_det]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨y - x, sub_ne_zero.mpr hne, ?_⟩
  funext i
  change (∑ j, eval y (Sum.elim B A (e i) j) * (y - x) j) = 0
  obtain ⟨hyQ, hyL, _⟩ := hs y hy
  cases e i with
  | inl l =>
    simp only [Sum.elim_inl, Pi.sub_apply, he]
    change Q y l - Q x l = 0
    rw [hyQ, hQ, sub_self]
  | inr l =>
    simp only [Sum.elim_inr, hl, map_sub, hyL, hL, sub_self]
    rfl

end DifferentialGeometry.PDE.RicciFlow
end
