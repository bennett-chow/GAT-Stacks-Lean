import Continuation.DiracH2Upper.EuclideanH2Upper

/-! Uniform first-order upper bounds with the section carrier abstracted. -/
noncomputable section
namespace IndexTheory.Index.EuclideanH2Upper
open MeasureTheory FirstOrderGraphMollification
open scoped ContDiff
variable {d : ℕ} {S V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun j : Fin d => EuclideanSpace.single j (1 : ℝ))

theorem exists_firstOrder_toReal_bound
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (u : S → E → V) (hu : ∀ s, ContDiff ℝ ∞ (u s))
    (h0 : ∀ s, MemLp (u s) 2 volume)
    (h1 : ∀ s j, MemLp (fun x => fderiv ℝ (u s) x (dirs j)) 2 volume)
    (h2 : ∀ s i j, MemLp (fun x => fderiv ℝ
      (fun y => fderiv ℝ (u s) y (dirs j)) x (dirs i)) 2 volume)
    (N : S → ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hj : ∀ s, ‖(h0 s).toLp _‖ + (∑ j, ‖(h1 s j).toLp _‖) +
      (∑ i, ∑ j, ‖(h2 s i j).toLp _‖) ≤ Q * N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (firstOrder a b dirs (u s)) 2 volume).toReal ≤ C * N s ∧
      ∀ i, (eLpNorm (fun y => fderiv ℝ (firstOrder a b dirs (u s)) y
        (dirs i)) 2 volume).toReal ≤ C * N s := by
  obtain ⟨B, hB, hbnd⟩ := exists_firstOrder_H2_bound a b ha hac hb hbc
  refine ⟨B * Q, mul_nonneg hB hQ, ?_⟩
  intro s
  obtain ⟨hp, hp1, hp0bound, hp1bound⟩ := hbnd (u s) (hu s) (h0 s) (h1 s) (h2 s)
  constructor
  · have hn := hp0bound.trans
      ((mul_le_mul_of_nonneg_left (hj s) hB).trans_eq (mul_assoc B Q _).symm)
    simpa only [Lp.norm_toLp] using hn
  · intro i
    have hn := (hp1bound i).trans
      ((mul_le_mul_of_nonneg_left (hj s) hB).trans_eq (mul_assoc B Q _).symm)
    simpa only [Lp.norm_toLp] using hn

end IndexTheory.Index.EuclideanH2Upper
