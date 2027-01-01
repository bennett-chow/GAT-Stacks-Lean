import CohnVossen
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! From the geometric formulas for expanding disks to the three-area comparison.
The exceptional set can change with the approximation. -/
noncomputable section
open Set Filter
open scoped Real Topology
namespace SurfaceArea

/-- The length derivative loses at least the exterior-angle magnitude at every
inward corner. Here k is the integrated geodesic curvature of the arcs. -/
theorem cornerLoss {n : ℕ} (β : Fin n → ℝ) {k C : ℝ}
    (angles : ∀ i, 0 < β i ∧ β i < π) (turn : k - ∑ i, β i ≤ C) :
    k - ∑ i, 2 * Real.tan (β i / 2) ≤ C := by
  refine le_trans (sub_le_sub_left (Finset.sum_le_sum ?_) k) turn
  intro i _
  obtain ⟨left, right⟩ := angles i
  linarith [Real.le_tan (x := β i / 2) (by linarith) (by linarith)]

/-- A continuous perimeter retains the upper slope bound across any finite set
of exceptional radii. No derivative is required at those radii. -/
theorem throughEvents (L : ℝ → ℝ) (C : ℝ) (E : Finset ℝ)
    {u v : ℝ} (uv : u < v) (cont : ContinuousOn L (Icc u v))
    (slope : ∀ t ∈ Ioo u v, t ∉ E → ∃ w : ℝ, HasDerivAt L w t ∧ w ≤ C) :
    L v - C * v ≤ L u - C * u := by
  classical
  induction E using Finset.induction_on generalizing u v with
  | empty =>
    have h (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt L (deriv L t) t := by
      obtain ⟨_, hd, _⟩ := slope t ht (by simp)
      exact hd.differentiableAt.hasDerivAt
    obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope L (deriv L) uv cont h
    obtain ⟨_, hd, bound⟩ := slope t ht (by simp)
    rw [hd.deriv] at eq
    rw [eq, div_le_iff₀ (sub_pos.mpr uv)] at bound
    linarith
  | @insert e E _ ih =>
    by_cases he : e ∈ Ioo u v
    · have left : L e - C * e ≤ L u - C * u := by
        refine ih he.1 (cont.mono (Icc_subset_Icc le_rfl he.2.le)) ?_
        intro t ht nt
        exact slope t ⟨ht.1, ht.2.trans he.2⟩
          (by simpa only [Finset.mem_insert, not_or] using And.intro ht.2.ne nt)
      refine le_trans (ih he.2 (cont.mono (Icc_subset_Icc he.1.le le_rfl)) ?_) left
      intro t ht nt
      exact slope t ⟨he.1.trans ht.1, ht.2⟩
        (by simpa only [Finset.mem_insert, not_or] using And.intro ht.1.ne' nt)
    · refine ih uv cont ?_
      intro t ht nt
      have ne : t ≠ e := by rintro rfl; exact he ht
      exact slope t ht (by simpa only [Finset.mem_insert, not_or] using And.intro ne nt)

/-- Geometric data on one closed window: area has continuous derivative L, and
off a finite set L satisfies the first variation and total turning bounds. -/
def Window (B : ℝ → ℝ) (x h C : ℝ) : Prop :=
  ∃ (L : ℝ → ℝ) (E : Finset ℝ),
    ContinuousOn B (Icc (x - h) (x + h)) ∧
    ContinuousOn L (Icc (x - h) (x + h)) ∧
    (∀ t ∈ Ioo (x - h) (x + h), HasDerivAt B (L t) t) ∧
    ∀ t ∈ Ioo (x - h) (x + h), t ∉ E →
      ∃ (n : ℕ) (β : Fin n → ℝ) (k : ℝ), (∀ i, 0 < β i ∧ β i < π) ∧
        k - ∑ i, β i ≤ C ∧ HasDerivAt L (k - ∑ i, 2 * Real.tan (β i / 2)) t

/-- Apply the mean value theorem to the corrected area on the two halves. -/
theorem diskComparison {B : ℝ → ℝ} {x h C : ℝ}
    (hp : 0 < h) (data : Window B x h C) :
    B (x - h) + B (x + h) - 2 * B x ≤ C * h ^ 2 := by
  obtain ⟨L, E, hB, hL, area, regular⟩ := data
  let f := fun t => B t - C / 2 * (t * t)
  let d := fun t => L t - C * t
  have fc : ContinuousOn f (Icc (x - h) (x + h)) :=
    hB.sub (continuousOn_const.mul (continuousOn_id.mul continuousOn_id))
  have fd (t : ℝ) (ht : t ∈ Ioo (x - h) (x + h)) : HasDerivAt f (d t) t := by
    have ht' : HasDerivAt (fun z : ℝ => z) 1 t := hasDerivAt_id t
    have hq := (area t ht).sub ((ht'.mul ht').const_mul (C / 2))
    convert hq using 1
    unfold d
    ring
  have l : x - h < x := by linarith
  have r : x < x + h := by linarith
  obtain ⟨u, hu, left⟩ := exists_hasDerivAt_eq_slope f d l
    (fc.mono (Icc_subset_Icc le_rfl r.le)) fun t ht => fd t ⟨ht.1,ht.2.trans r⟩
  obtain ⟨v, hv, right⟩ := exists_hasDerivAt_eq_slope f d r
    (fc.mono (Icc_subset_Icc l.le le_rfl)) fun t ht => fd t ⟨l.trans ht.1,ht.2⟩
  have order : d v ≤ d u := by
    refine throughEvents L C E (hu.2.trans hv.1)
      (hL.mono (Icc_subset_Icc hu.1.le hv.2.le)) ?_
    intro t ht nt
    obtain ⟨_, β, _, angles, turn, hd⟩ := regular t
      ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩ nt
    exact ⟨_, hd, cornerLoss β angles turn⟩
  rw [left, right, show x - (x - h) = h by ring, add_sub_cancel_left,
    div_le_div_iff_of_pos_right hp] at order
  unfold f at order
  linarith only [order]

/-- Supply only area convergence and the regular-window hypotheses for each
approximating sequence. The second-difference inequality is proved inside. -/
theorem byDisks (A P : ℝ → ℝ) (N : ℝ) (ranks : Set ℕ)
    (area : Continuous A) (areaNonneg : ∀ t : ℝ, 0 ≤ A t)
    (emptyFamily : 0 ∈ ranks) (positive : 0 ≤ P 0)
    (disks : ∀ m ∈ ranks, ∀ r : ℝ, ∃ R : ℝ, r ≤ R ∧
      ∀ x > 0, ∀ η > 0, ∃ h : ℝ, 0 < h ∧ h < η ∧
        ∃ b : ℕ → ℝ → ℝ,
          Tendsto (fun n => b n (x - h)) atTop (𝓝 (A (R + (x - h)))) ∧
          Tendsto (fun n => b n x) atTop (𝓝 (A (R + x))) ∧
          Tendsto (fun n => b n (x + h)) atTop (𝓝 (A (R + (x + h)))) ∧
          ∀ᶠ n in atTop, Window (b n) x h (2 * π * (1 - (m : ℝ)) + N - P r)) :
    BddAbove ranks ∧ BddAbove (range P) ∧
      sSup (range P) - N ≤ 2 * π * (1 - (sSup ranks : ℕ)) := by
  apply curvatureBudget A P N ranks area areaNonneg emptyFamily positive
  intro m hm r
  obtain ⟨R, hr, approximants⟩ := disks m hm r
  refine ⟨R, hr, ?_⟩
  intro x hx η hη
  obtain ⟨h, hp, hs, b, hl, hc, hright, data⟩ := approximants x hx η hη
  exact ⟨h, hp, hs, b, hl, hc, hright, data.mono (fun _ hd => diskComparison hp hd)⟩

end SurfaceArea
