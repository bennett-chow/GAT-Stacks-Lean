import IndexTheory.Index.OrderedWordNorm
import IndexTheory.Index.OrderedThirdMorrey
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.FiniteWordEmbeddings
open MeasureTheory Set OrderedWordNorm
open scoped ContDiff ENNReal
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

private theorem snoc_tail {n : ℕ} (α : Fin (n+1) → Fin d) (i : Fin d) :
    (fun j : Fin (n+1) => Fin.snoc (α := fun _ => Fin d) α i j.succ) =
      Fin.snoc (α := fun _ => Fin d) (fun j : Fin n => α j.succ) i := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp
  · simp only [Fin.snoc_castSucc]
    rw [← Fin.castSucc_succ, Fin.snoc_castSucc]

/-- Appending a coordinate means genuine outer differentiation, with no
permutation of the inner-first ordered word. -/
theorem orderedPartial_snoc : ∀ k (α : Fin k → Fin d) (i : Fin d) (f : E → F),
    (fun x => fderiv ℝ (orderedPartial k α f) x (e i)) =
      orderedPartial (k+1) (Fin.snoc (α := fun _ => Fin d) α i) f := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro α i f
    change (fun x => fderiv ℝ
      (orderedPartial k (fun j => α j.succ) (fun x => fderiv ℝ f x (e (α 0)))) x (e i)) = _
    rw [ih]
    change orderedPartial (k+1) (Fin.snoc (α := fun _ => Fin d) (fun j => α j.succ) i)
      (fun x => fderiv ℝ f x (e (α 0))) =
      orderedPartial (k+1) (fun j => Fin.snoc (α := fun _ => Fin d) α i j.succ)
      (fun x => fderiv ℝ f x (e (Fin.snoc (α := fun _ => Fin d) α i 0)))
    rw [snoc_tail, Fin.snoc_apply_zero]

/-- The topological support of an actual ordered derivative stays inside the
original support. -/
theorem tsupport_orderedPartial_subset : ∀ k (α : Fin k → Fin d) (f : E → F),
    tsupport (orderedPartial k α f) ⊆ tsupport f := by
  intro k
  induction k with
  | zero => intros; exact Subset.rfl
  | succ k ih =>
    intro α f
    exact (ih _ _).trans (tsupport_fderiv_apply_subset ℝ _)

/-- An explicit bound on the actual ordinary L2 words. This predicate does not
change any norm or assert a completed Sobolev realization. -/
def WordL2Bound (k : ℕ) (f : E → F) (N : ℝ) : Prop :=
  ∀ r, r ≤ k → ∀ α : Fin r → Fin d,
    (eLpNorm (orderedPartial r α f) 2 volume).toReal ≤ N

/-- One W1,2-to-L4 constant applies to every ordered word whose next derivative
is among the supplied genuine finite L2 words. -/
theorem exists_uniform_word_L4 [FiniteDimensional ℝ F] (hd : d = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → F), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (k : ℕ) (N : ℝ), WordL2Bound k f N → ∀ r, r+1 ≤ k → ∀ α : Fin r → Fin d,
        ∃ h : MemLp (orderedPartial r α f) 4 volume,
          ‖h.toLp _‖ ≤ C * N := by
  obtain ⟨C,hC,hSob⟩ := EuclideanSobolevFour.exists_uniform_L4_le_coordinate_L2 (F := F) hd
  refine ⟨C * d, mul_nonneg hC (Nat.cast_nonneg _), ?_⟩
  intro f hf hc k N hN r hr α
  obtain ⟨h4,h2,hb⟩ := hSob (orderedPartial r α f)
    (contDiff_orderedPartial r α hf) (hasCompactSupport_orderedPartial r α hc)
  refine ⟨h4,hb.trans ?_⟩
  calc
    C * ∑ i, ‖(h2 i).toLp _‖ ≤ C * ∑ _i : Fin d, N := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.sum_le_sum
      intro i _
      rw [Lp.norm_toLp, orderedPartial_snoc]
      exact hN (r+1) hr _
    _ = (C * d) * N := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring

/-- Fixed compact support gives one supremum bound for every word with THREE
additional L2 derivatives. In particular H4 controls coefficient words0/1,
while no critical H2-to-Linfinity endpoint is used. -/
theorem exists_uniform_word_sup [FiniteDimensional ℝ F] (hd : d = 4)
    (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → F), ContDiff ℝ ∞ f → tsupport f ⊆ K →
      ∀ (k : ℕ) (N : ℝ), WordL2Bound k f N → ∀ r, r+3 ≤ k → ∀ α : Fin r → Fin d,
        ∀ x, ‖orderedPartial r α f x‖ ≤ C * N := by
  obtain ⟨C,hC,hMorrey⟩ := OrderedThirdMorrey.exists_uniform_sup_le_ordered_third_L2 hd K hK F
  refine ⟨C * (d : ℝ)^3, mul_nonneg hC (by positivity), ?_⟩
  intro f hf hsupport k N hN r hr α x
  have hc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) hsupport
  have hthird (i j l : Fin d) : MemLp
      (fun x => fderiv ℝ (fun y => fderiv ℝ
        (fun z => fderiv ℝ (orderedPartial r α f) z (e l)) y (e i)) x (e j)) 2 volume := by
    simp_rw [orderedPartial_snoc]
    exact memLp_orderedPartial _ _ hf hc
  have hb := hMorrey (orderedPartial r α f) (contDiff_orderedPartial r α hf)
    ((tsupport_orderedPartial_subset r α f).trans hsupport) hthird x
  refine hb.trans ?_
  calc
    C * ∑ i, ∑ j, ∑ l, ‖(hthird i j l).toLp _‖ ≤
        C * ∑ _i : Fin d, ∑ _j : Fin d, ∑ _l : Fin d, N := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      apply Finset.sum_le_sum; intro l _
      rw [Lp.norm_toLp]
      simp_rw [orderedPartial_snoc]
      exact hN (r+3) hr _
    _ = (C * (d : ℝ)^3) * N := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end IndexTheory.Index.FiniteWordEmbeddings
