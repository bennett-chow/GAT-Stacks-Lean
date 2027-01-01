import Continuation.DiracH3Upper.EuclideanH3Upper

/-! Uniform second-output bounds on the original Euclidean representatives. -/
noncomputable section
namespace IndexTheory.Index.EuclideanH3Upper
open MeasureTheory FirstOrderGraphMollification
open scoped ContDiff
variable {d : ℕ} {S V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun j : Fin d => EuclideanSpace.single j (1 : ℝ))

/-- All four levels of genuine input jets bounded by the same size yield one
constant for every ordered second output derivative. -/
theorem exists_firstOrder_second_toReal_bound
    (a : Fin d → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hac : ∀ j, HasCompactSupport (a j))
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (u : S → E → V) (hu : ∀ s, ContDiff ℝ ∞ (u s))
    (h0 : ∀ s, MemLp (u s) 2 volume)
    (h1 : ∀ s i, MemLp (fun x => fderiv ℝ (u s) x (dirs i)) 2 volume)
    (h2 : ∀ s i j, MemLp (fun x => fderiv ℝ
      (fun y => fderiv ℝ (u s) y (dirs i)) x (dirs j)) 2 volume)
    (h3 : ∀ s i j k, MemLp (fun x => fderiv ℝ (fun y => fderiv ℝ
      (fun z => fderiv ℝ (u s) z (dirs i)) y (dirs j)) x (dirs k)) 2 volume)
    (N : S → ℝ) (hN : ∀ s, 0 ≤ N s)
    (h0N : ∀ s, ‖(h0 s).toLp _‖ ≤ N s)
    (h1N : ∀ s i, ‖(h1 s i).toLp _‖ ≤ N s)
    (h2N : ∀ s i j, ‖(h2 s i j).toLp _‖ ≤ N s)
    (h3N : ∀ s i j k, ‖(h3 s i j k).toLp _‖ ≤ N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s i j,
      (eLpNorm (fun x => fderiv ℝ
        (fun y => fderiv ℝ (firstOrder a b dirs (u s)) y (dirs i)) x (dirs j))
        2 volume).toReal ≤ C * N s := by
  obtain ⟨C, hC, hbnd⟩ := exists_firstOrder_second_output_bound a b ha hac hb hbc
  refine ⟨C, hC, ?_⟩
  intro s i j
  obtain ⟨hp2, hbound⟩ := hbnd (u s) (hu s) (h0 s) (h1 s) (h2 s) (h3 s)
    (N s) (hN s) (h0N s) (h1N s) (h2N s) (h3N s)
  simpa only [Lp.norm_toLp] using hbound i j

end IndexTheory.Index.EuclideanH3Upper
