import RicciFlow.CheegerNaber2015.Stratification.BasedChartScales
import RicciFlow.CheegerNaber2015.EffectiveRegularity.UnmarkedCone.Boundary

/-! # Restriction of an unmarked cone comparison around the actual image of its tip -/
noncomputable section
open Set Metric
namespace Metric

variable {A X : Type*} [MetricSpace A] [MetricSpace X] {o : A} {p : X}

/-- A ball around the cone tip compares to the original ball with center at the image of that
tip, whenever the latter has enough room in the original observation ball. -/
theorem exists_based_approximation_at_tip_image (P : ConeDilations o) {s ε : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hε : 0 ≤ ε) (hεs : 5 * ε ≤ s)
    (F : closedBall o 2 → closedBall p 2)
    (hd : ∀ a b, |dist (F a) (F b) - dist a b| ≤ ε)
    (hn : ∀ y, ∃ b, dist (F b) y ≤ ε)
    (hmargin : dist (F ⟨o, mem_closedBall_self (by norm_num)⟩).val p + 2 * s ≤ 2) :
    ∃ f : closedBall o s → closedBall (F ⟨o, mem_closedBall_self (by norm_num)⟩).val s,
      IsBasedBallApproximation hs.le f (25 * ε) := by
  let O : closedBall o (2 : ℝ) := ⟨o, mem_closedBall_self (by norm_num)⟩
  let q := (F O).val
  let G (x : A) (y : X) := ∃ a : closedBall o (2 : ℝ), a.val = x ∧ (F a).val = y
  let C : BallCorrespondence o q (2 * s) (5 * ε) := BallCorrespondence.ofDense hε G
    ⟨o, q, ⟨O, rfl, rfl⟩, (dist_self _).le.trans hε, (dist_self _).le.trans hε⟩
    (by
      rintro x a y b ⟨w, rfl, rfl⟩ ⟨u, rfl, rfl⟩
      rw [abs_sub_comm]
      exact hd w u)
    (by
      intro x hx
      let a : closedBall o (2 : ℝ) := ⟨x, (show dist x o ≤ 2 * s from hx).trans (by linarith)⟩
      exact ⟨x, (F a).val, ⟨a, rfl, rfl⟩, (dist_self _).le.trans hε⟩)
    (by
      intro y hy
      have h : dist y p ≤ 2 := (dist_triangle y q p).trans (by
        change dist y q ≤ 2 * s at hy
        change dist q p + 2 * s ≤ 2 at hmargin
        linarith)
      obtain ⟨a, ha⟩ := hn ⟨y, h⟩
      exact ⟨a.val, (F a).val, ⟨a, rfl, rfl⟩, (dist_comm _ _).trans_le ha⟩)
  obtain ⟨f, hf⟩ := C.exists_based_ballMap hs.le (by linarith) hεs (by linarith)
    (fun a => ⟨P.radialPath a, P.dist_radialPath a⟩)
  exact ⟨f, hf.mono (by linarith)⟩

end Metric
