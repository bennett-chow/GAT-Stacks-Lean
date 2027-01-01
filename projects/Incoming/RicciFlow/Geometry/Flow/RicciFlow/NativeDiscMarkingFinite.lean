/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingStalk

/-! # Finiteness at full Jacobian rank -/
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

/-- A full column rank minor cuts out only finitely many
points among the common zeros, even in a larger singular system. -/
def nativeDiscMarkingFiniteContract : Prop :=
  ∀ {n m k : ℕ} (V : Set (Fin n → ℂ)) (P : Fin m → MvPolynomial (Fin n) ℂ)
    (s : Fin k → Fin m) (t : Fin k → Fin n), n ≤ k →
    (∀ x ∈ V, ∀ i, MvPolynomial.eval x (P i) = 0) →
    let J := Matrix.of fun i l => MvPolynomial.pderiv l (P i)
    {x ∈ V | MvPolynomial.eval x (J.submatrix s t).det ≠ 0}.Finite

private lemma finite_of_principal_points {n : ℕ} (V : Set (Fin n → ℂ)) :
    (∀ x ∈ V, ∃ P : MvPolynomial (Fin n) ℂ, eval x P ≠ 0 ∧
      ∀ y ∈ V, eval y P ≠ 0 → y = x) → V.Finite := by
  have hw : WellFounded (fun Y Z : Set (Fin n → ℂ) =>
      vanishingIdeal ℂ Y > vanishingIdeal ℂ Z) :=
    InvImage.wf (fun Z => vanishingIdeal ℂ Z) wellFounded_gt
  induction V using hw.induction with
  | h V ih =>
    intro hv
    rcases V.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Set.finite_empty
    obtain ⟨P, hn, he⟩ := hv x hx
    let W := {y ∈ V | eval y P = 0}
    have hp : P ∈ vanishingIdeal ℂ W := mem_vanishingIdeal_iff.mpr fun _ hy => hy.2
    have hl : vanishingIdeal ℂ V ≤ vanishingIdeal ℂ W :=
      vanishingIdeal_anti_mono fun _ hy => hy.1
    have hlt : vanishingIdeal ℂ V < vanishingIdeal ℂ W :=
      lt_of_le_not_ge hl (fun hh => hn (mem_vanishingIdeal_iff.mp (hh hp) x hx))
    have hf : W.Finite := by
      apply ih W hlt
      intro y hy
      obtain ⟨Q, hq, hu⟩ := hv y hy.1
      exact ⟨Q, hq, fun z hz => hu z hz.1⟩
    refine (hf.insert x).subset fun y hy => ?_
    by_cases hz : eval y P = 0
    · exact Or.inr ⟨hy, hz⟩
    exact Or.inl (he y hy hz)

private lemma polynomial_difference {n : ℕ} (x : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    ∃ Q : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ y, (∑ j, eval y (Q j) * (y j - x j)) = eval y p - eval x p) ∧
      ∀ j, eval x (Q j) = eval x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨fun _ => 0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨Q, hQ, hd⟩ := hp
    obtain ⟨R, hR, he⟩ := hq
    refine ⟨fun j => Q j + R j, ?_, fun j => by simp only [map_add, hd, he]⟩
    intro y
    simp only [map_add, add_mul, Finset.sum_add_distrib, hQ, hR]
    ring
  | mul_X p i hp =>
    obtain ⟨Q, hQ, hd⟩ := hp
    refine ⟨fun j => Q j * X i + C (if j = i then eval x p else 0), ?_, ?_⟩
    · intro y
      simp only [map_add, map_mul, eval_X, eval_C, add_mul, Finset.sum_add_distrib,
        mul_right_comm _ (y i) (y _ - x _), ← Finset.sum_mul, hQ, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    intro j
    rw [pderiv_mul, pderiv_X]
    by_cases h : i = j
    · subst j
      simp [hd, add_comm]
    simp [hd, h, Ne.symm h]

/-- At each full rank zero the determinant of the divided
differences isolates that zero in a principal open. -/
theorem native_disc_marking_finite : nativeDiscMarkingFiniteContract := by
  intro n m k V P s t hn hvan J
  apply finite_of_principal_points
  intro x hx
  have ht : Function.Injective t := by
    intro i j he
    by_contra h
    have hz : (J.submatrix s t).det = 0 := Matrix.det_zero_of_column_eq h
      (fun a => congrArg (fun b => J (s a) b) he)
    exact hx.2 (by rw [hz, _root_.map_zero])
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective t ht
  let e : Fin k ≃ Fin n := Equiv.ofBijective t
    ((Fintype.bijective_iff_injective_and_card t).mpr ⟨ht, by simp [le_antisymm hkn hn]⟩)
  choose Q hQ hD using fun i => polynomial_difference x (P (s i))
  let B := Matrix.of fun i j => Q i (t j)
  refine ⟨B.det, ?_, ?_⟩
  · have he : eval x B.det = eval x (J.submatrix s t).det := by
      rw [RingHom.map_det, RingHom.map_det]
      refine congrArg Matrix.det ?_
      ext i j
      exact hD i (t j)
    exact he.trans_ne hx.2
  intro y hy hne
  rw [RingHom.map_det] at hne
  let v : Fin k → ℂ := fun j => y (t j) - x (t j)
  have hm : (B.map (eval y)).mulVec v = 0 := by
    funext i
    change (∑ j, eval y (Q i (e j)) * (y (e j) - x (e j))) = 0
    rw [e.sum_comp (fun j => eval y (Q i j) * (y j - x j)), hQ,
      hvan y hy.1, hvan x hx.1, sub_self]
  have hv : v = 0 := by
    by_contra h
    exact hne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, h, hm⟩)
  funext a
  obtain ⟨j, rfl⟩ := e.surjective a
  exact sub_eq_zero.mp (congrFun hv j)

end DifferentialGeometry.PDE.RicciFlow
end
