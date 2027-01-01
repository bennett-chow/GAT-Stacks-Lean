/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal

/-! # Maximal minors and finite affine covers -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- One principal open in an affine closed remainder, with one selected
minor and one fixed list of generators throughout. -/
def nativeDiscPiecePrincipal {n : ℕ} (V : Set (Fin n → ℂ))
    (p : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (k m : ℕ) (P : Fin m → MvPolynomial (Fin n) ℂ) (s : Fin k → Fin m) (t : Fin k → Fin n),
    let I := MvPolynomial.vanishingIdeal ℂ V
    let J := Matrix.of fun i l => MvPolynomial.pderiv l (P i)
    V = MvPolynomial.zeroLocus ℂ I ∧ Ideal.span (Set.range P) = I ∧
    p = (J.submatrix s t).det ∧ (∃ a ∈ V, MvPolynomial.eval a p ≠ 0) ∧
    ∀ y ∈ V, ∀ i l, MvPolynomial.eval y
      (J.submatrix (Fin.cons i s) (Fin.cons l t)).det = 0

/-- Produce a finite cover of an affine algebraic set, with the local
Jacobian input at every point of each selected open. -/
def nativeDiscPieceStrataContract : Prop :=
  ∀ {n : ℕ} (X : Set (Fin n → ℂ)),
    X = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ X) →
    ∃ (l : ℕ) (V : Fin l → Set (Fin n → ℂ)) (p : Fin l → MvPolynomial (Fin n) ℂ),
      X = ⋃ i, {z ∈ V i | MvPolynomial.eval z (p i) ≠ 0} ∧
      ∀ i, V i ⊆ X ∧ nativeDiscPiecePrincipal (V i) (p i) ∧
        ∀ z ∈ V i, MvPolynomial.eval z (p i) ≠ 0 → nativeDiscPieceIdeal (V i) z

section Strata

open MvPolynomial

variable {n : ℕ}

private lemma principal_exists (X : Set (Fin n → ℂ))
    (hx : X = zeroLocus ℂ (vanishingIdeal ℂ X)) (hne : X.Nonempty) :
    ∃ p, nativeDiscPiecePrincipal X p := by
  classical
  obtain ⟨m, P, hp⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (vanishingIdeal ℂ X))
  let J := Matrix.of fun i l => pderiv l (P i)
  let Good := fun k : ℕ => ∃ (s : Fin k → Fin m) (t : Fin k → Fin n),
    ∃ x ∈ X, eval x (J.submatrix s t).det ≠ 0
  have h₀ : Good 0 := by
    obtain ⟨x, h⟩ := hne
    exact ⟨Fin.elim0, Fin.elim0, x, h, by simp⟩
  have hbound (k : ℕ) (h : Good k) : k ≤ m := by
    obtain ⟨s, t, y, _, hdet⟩ := h
    have hi : Function.Injective s := by
      intro i l he
      by_contra hn
      have hz : (J.submatrix s t).det = 0 := Matrix.det_zero_of_row_eq hn
        (funext fun j => congrArg (fun b => J b (t j)) he)
      rw [hz, _root_.map_zero] at hdet
      exact hdet rfl
    simpa using Fintype.card_le_of_injective s hi
  let k := Nat.findGreatest Good m
  have hk : Good k := Nat.findGreatest_spec (Nat.zero_le m) h₀
  obtain ⟨s, t, hst⟩ := hk
  refine ⟨(J.submatrix s t).det, k, m, P, s, t, hx, hp, rfl, hst, ?_⟩
  intro y hy i l
  by_contra hn
  have h' : Good (k + 1) := ⟨Fin.cons i s, Fin.cons l t, y, hy, hn⟩
  exact (Nat.not_succ_le_self k) (Nat.le_findGreatest (hbound _ h') h')

private lemma principal_local {V : Set (Fin n → ℂ)} {p : MvPolynomial (Fin n) ℂ}
    (h : nativeDiscPiecePrincipal V p) :
    ∀ z ∈ V, eval z p ≠ 0 → nativeDiscPieceIdeal V z := by
  obtain ⟨k, m, P, s, t, hx, hs, rfl, _, hvan⟩ := h
  exact fun _ _ hd => ⟨k, m, P, s, t, hx, hs, hd, hvan⟩

private lemma principal_remainder {X : Set (Fin n → ℂ)} {p : MvPolynomial (Fin n) ℂ}
    (h : nativeDiscPiecePrincipal X p) :
    let Y := {z ∈ X | eval z p = 0}
    Y = zeroLocus ℂ (vanishingIdeal ℂ Y) ∧ vanishingIdeal ℂ X < vanishingIdeal ℂ Y := by
  intro Y
  obtain ⟨k, m, P, s, t, hx, _, _, ⟨a, ha, hn⟩, _⟩ := h
  have hp : p ∈ vanishingIdeal ℂ Y := mem_vanishingIdeal_iff.mpr fun _ hy => hy.2
  have hl : vanishingIdeal ℂ X ≤ vanishingIdeal ℂ Y :=
    vanishingIdeal_anti_mono (fun _ hy => hy.1)
  refine ⟨le_antisymm (zeroLocus_vanishingIdeal_le Y) ?_, lt_of_le_not_ge hl ?_⟩
  · intro z hz
    have hz' := zeroLocus_anti_mono (K := ℂ) hl hz
    exact ⟨hx.symm ▸ hz', (mem_zeroLocus_iff.mp hz) p hp⟩
  intro h'
  exact hn (mem_vanishingIdeal_iff.mp (h' hp) a ha)

end Strata

open MvPolynomial in
/-- Peel off a principal open from each nonempty affine remainder.
The selected determinant witnesses strict growth of vanishing ideals. -/
theorem native_disc_piece_strata : nativeDiscPieceStrataContract := by
  intro n X
  have hw : WellFounded (fun Y Z : Set (Fin n → ℂ) =>
      vanishingIdeal ℂ Y > vanishingIdeal ℂ Z) :=
    InvImage.wf (fun Z => vanishingIdeal ℂ Z) wellFounded_gt
  induction X using hw.induction with
  | h X ih =>
    intro hx
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, Fin.elim0, Fin.elim0, by simp, fun i => Fin.elim0 i⟩
    obtain ⟨p, hp⟩ := principal_exists X hx hne
    obtain ⟨hy, hlt⟩ := principal_remainder hp
    obtain ⟨l, V, q, hcov, hd⟩ := ih _ hlt hy
    refine ⟨l + 1, Fin.cons X V, Fin.cons p q, ?_, ?_⟩
    · ext y
      rw [mem_iUnion]
      constructor
      · intro h
        by_cases he : eval y p = 0
        · have hy' : y ∈ {z ∈ X | eval z p = 0} := ⟨h, he⟩
          rw [hcov] at hy'
          obtain ⟨i, hi⟩ := mem_iUnion.mp hy'
          exact ⟨i.succ, by simpa only [Fin.cons_succ] using hi⟩
        exact ⟨0, by simpa only [Fin.cons_zero, mem_ofPred_eq] using And.intro h he⟩
      rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero, mem_ofPred_eq] at hi; exact hi.1
      | succ i =>
        simp only [Fin.cons_succ, mem_ofPred_eq] at hi
        exact ((hd i).1 hi.1).1
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact ⟨Subset.rfl, hp, principal_local hp⟩
    | succ i =>
      simp only [Fin.cons_succ]
      exact ⟨fun _ h => ((hd i).1 h).1, (hd i).2⟩

end DifferentialGeometry.PDE.RicciFlow
end
