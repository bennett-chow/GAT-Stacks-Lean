import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! The area comparison argument. The geometric estimate on small radius increments
and the realization of homology by bounded cycles are inputs, not conclusions. -/
noncomputable section
open Set Filter
open scoped Real Topology
namespace SurfaceArea

/-- Pass the three area values through approximation by finite disk unions. -/
theorem threeValues {b : ℕ → ℝ → ℝ} {a : ℝ → ℝ} {x h C : ℝ}
    (left : Tendsto (fun n => b n (x - h)) atTop (𝓝 (a (x - h))))
    (mid : Tendsto (fun n => b n x) atTop (𝓝 (a x)))
    (right : Tendsto (fun n => b n (x + h)) atTop (𝓝 (a (x + h))))
    (bound : ∀ᶠ n in atTop, b n (x - h) + b n (x + h) - 2 * b n x ≤ C * h ^ 2) :
    a (x - h) + a (x + h) - 2 * a x ≤ C * h ^ 2 :=
  le_of_tendsto ((left.add right).sub (mid.const_mul 2)) bound

/-- A nonnegative continuous function on the half-line cannot have its local
symmetric second differences bounded above by a fixed negative multiple of h². -/
theorem noNegativeBend {a : ℝ → ℝ} (ha : Continuous a) (hn : ∀ t ≥ 0, 0 ≤ a t)
    {C : ℝ} (bend : ∀ x > 0, ∀ η > 0, ∃ h : ℝ, 0 < h ∧ h < η ∧
      a (x - h) + a (x + h) - 2 * a x ≤ C * h ^ 2) : 0 ≤ C := by
  by_contra! bad
  let c := -C / 4
  have cp : 0 < c := by unfold c; linarith
  let L := a 1 + c + 1
  have ca := hn 1 (by norm_num)
  let T := L / c
  have t1 : 1 < T := by
    rw [show T = L / c from rfl, lt_div_iff₀ cp]
    unfold L
    linarith
  let f := fun t : ℝ => a t + c * t ^ 2 - L * t
  have f0 : 0 ≤ f 0 := by simpa [f] using hn 0 le_rfl
  have f1 : f 1 = -1 := by unfold f L; ring
  have ft : 0 ≤ f T := by
    have e : c * T = L := mul_div_cancel₀ L cp.ne'
    unfold f
    nlinarith [hn T (by linarith), congrArg (fun z : ℝ => z * T) e]
  have fc : Continuous f := by unfold f; fun_prop
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ) T).Nonempty from ⟨1, by constructor <;> linarith⟩) fc.continuousOn
  have low : f x ≤ f 1 := hmin (show (1 : ℝ) ∈ Icc 0 T by constructor <;> linarith)
  have xp : 0 < x := lt_of_le_of_ne hx.1 (by intro h; rw [← h] at low; linarith)
  have xt : x < T := lt_of_le_of_ne hx.2 (by intro h; rw [h] at low; linarith)
  obtain ⟨h, hp, hh, hd⟩ := bend x xp (min x (T - x)) (lt_min xp (sub_pos.mpr xt))
  obtain ⟨hl,hr⟩ := lt_min_iff.mp hh
  have l : f x ≤ f (x - h) := hmin (show x - h ∈ Icc 0 T by constructor <;> linarith)
  have r : f x ≤ f (x + h) := hmin (show x + h ∈ Icc 0 T by constructor <;> linarith)
  have neg : f (x - h) + f (x + h) - 2 * f x < 0 := by
    unfold f c
    linarith only [hd, mul_neg_of_neg_of_pos bad (sq_pos_of_pos hp)]
  linarith

/-- The disk unions need only converge at three radii at a time. -/
def Approximation (a : ℝ → ℝ) (x h C : ℝ) : Prop :=
  ∃ b : ℕ → ℝ → ℝ,
    Tendsto (fun n => b n (x - h)) atTop (𝓝 (a (x - h))) ∧
    Tendsto (fun n => b n x) atTop (𝓝 (a x)) ∧
    Tendsto (fun n => b n (x + h)) atTop (𝓝 (a (x + h))) ∧
    ∀ᶠ n in atTop, b n (x - h) + b n (x + h) - 2 * b n x ≤ C * h ^ 2

/-- A is the area of balls and P their positive curvature mass, extended by zero
to negative radii. N is the total negative mass. Each m in ranks counts independent
classes. The geometric input is local comparison on finite approximants beyond R. -/
theorem curvatureBudget (A P : ℝ → ℝ) (N : ℝ) (ranks : Set ℕ)
    (area : Continuous A) (areaNonneg : ∀ t : ℝ, 0 ≤ A t)
    (emptyFamily : 0 ∈ ranks) (positive : 0 ≤ P 0)
    (comparison : ∀ m ∈ ranks, ∀ r : ℝ, ∃ R : ℝ, r ≤ R ∧
      ∀ x > 0, ∀ η > 0, ∃ h : ℝ, 0 < h ∧ h < η ∧
        Approximation (fun t => A (R + t)) x h (2 * π * (1 - (m : ℝ)) + N - P r)) :
    BddAbove ranks ∧ BddAbove (range P) ∧
      sSup (range P) - N ≤ 2 * π * (1 - (sSup ranks : ℕ)) := by
  have each (m : ℕ) (hm : m ∈ ranks) (r : ℝ) :
      P r ≤ 2 * π * (1 - (m : ℝ)) + N := by
    obtain ⟨R, _, hb⟩ := comparison m hm r
    have ha : Continuous (fun t : ℝ => A (R + t)) := area.comp (continuous_const.add continuous_id)
    have hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ A (R + t) := fun t _ => areaNonneg _
    refine sub_nonneg.mp (noNegativeBend ha hn ?_)
    intro x hx η hη
    obtain ⟨h, hp, hs, b, hl, hc, hr, hbnd⟩ := hb x hx η hη
    exact ⟨h, hp, hs, threeValues (a := fun t => A (R + t)) (b := b)
      (x := x) (h := h) hl hc hr hbnd⟩
  obtain ⟨n, h⟩ := exists_nat_gt (1 + N / (2 * π))
  have boundRanks : BddAbove ranks := by
    refine ⟨n, ?_⟩
    intro m hm
    have h' : (m : ℝ) ≤ 1 + N / (2 * π) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2 * π)]
      linarith only [each m hm 0, positive]
    exact_mod_cast h'.trans h.le
  have last : sSup ranks ∈ ranks := Nat.sSup_mem ⟨0,emptyFamily⟩ boundRanks
  have upper (m : ℕ) (hm : m ∈ ranks) :
      2 * π * (1 - (m : ℝ)) + N ∈ upperBounds (range P) := by
    rintro _ ⟨r,rfl⟩
    exact each m hm r
  exact ⟨boundRanks, ⟨_,upper 0 emptyFamily⟩,
    sub_le_iff_le_add.mpr (csSup_le (range_nonempty P) (upper _ last))⟩

end SurfaceArea
