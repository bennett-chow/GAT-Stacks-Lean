/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarLimit
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Gluing the local representatives across the isomorphism open

The representatives need only agree almost everywhere with the same
function. Positive smooth volume makes their agreement on overlaps
pointwise, so the local equations are preserved.
-/

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace MMPCheck

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The correction and hence the pointwise upper bound are uniform.
The lower bound is on the prescribed initial potential. -/
theorem scalar_trace_upper {φ : ℝ → X → ℝ} {u : X → ℝ} {T b d D L : ℝ}
    (hb : 0 < b) (hT : 2 * b < T)
    (hc : ∀ᵐ x ∂μ, ConcaveOn ℝ (Ioo 0 T) (fun t => φ t x - d * t * Real.log t))
    (hsl : ∀ᵐ x ∂μ, |φ b x| ≤ D ∧ |φ (2 * b) x| ≤ D)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun t => φ t x) (𝓝[>] 0) (𝓝 (scalarTrace φ x)))
    (hu : ∀ᵐ x ∂μ, L ≤ u x) : ∃ B : ℝ, ∀ᵐ x ∂μ, (scalarTrace φ - u) x ≤ B := by
  let k := (-D - d * (2 * b) * Real.log (2 * b) - (D - d * b * Real.log b)) / b
  refine ⟨D - scalarShift d k b - L, ?_⟩
  filter_upwards [hc, hsl, ht, hu] with x hcx hs hx hu'
  have hm : MonotoneOn (fun t => φ t x - scalarShift d k t) (Ioc 0 b) :=
    scalar_monotone_of_concavity hb hT hcx hs.1 hs.2
  have hl : Tendsto (fun t => φ t x - scalarShift d k t) (𝓝[>] 0) (𝓝 (scalarTrace φ x)) := by
    simpa only [sub_zero] using hx.sub (scalarShift_tendsto d k)
  refine sub_le_sub (le_of_tendsto hl ?_) hu'
  filter_upwards [Ioo_mem_nhdsGT hb] with t htx
  exact (hm (Ioo_subset_Ioc_self htx) ⟨hb, le_rfl⟩ htx.2.le).trans
    (sub_le_sub (abs_le.mp hs.1).2 le_rfl)

variable [TopologicalSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

/-- Take U to be the inverse images of the smaller balls, covering the
isomorphism open. Values of q on the null complement are arbitrary. -/
theorem scalar_glue {f : X → ℝ} {B : ℝ} (hB : ∀ᵐ x ∂μ, f x ≤ B)
    (U : ℕ → Set X) (ho : ∀ n, IsOpen (U n)) (hcov : ∀ᵐ x ∂μ, ∃ n, x ∈ U n)
    (Q : ℕ → X → ℝ) (hc : ∀ n, ContinuousOn (Q n) (U n))
    (he : ∀ n, Q n =ᵐ[μ.restrict (U n)] f) :
    ∃ q : X → ℝ, q =ᵐ[μ] f ∧ ContinuousOn q (⋃ n, U n) ∧
      (∀ x ∈ ⋃ n, U n, q x ≤ B) ∧ ∀ n, EqOn q (Q n) (U n) := by
  classical
  have hov (i j : ℕ) : EqOn (Q i) (Q j) (U i ∩ U j) := by
    have hi := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (s := U i) (t := U j))
      (he i)
    have hj := ae_restrict_of_ae_restrict_of_subset (inter_subset_right (s := U i) (t := U j))
      (he j)
    exact eqOn_open_of_ae_eq (EventuallyEq.trans hi (EventuallyEq.symm hj))
      ((ho i).inter (ho j)) ((hc i).mono inter_subset_left) ((hc j).mono inter_subset_right)
  let q := fun x => if h : ∃ n, x ∈ U n then Q h.choose x else 0
  have heq (n : ℕ) : EqOn q (Q n) (U n) := by
    intro x hx
    have h : ∃ n, x ∈ U n := ⟨n, hx⟩
    rw [show q x = Q h.choose x by simp only [q, dite_eq_left h]]
    exact hov h.choose n ⟨h.choose_spec, hx⟩
  have hall : ∀ᵐ x ∂μ, ∀ n, x ∈ U n → Q n x = f x :=
    ae_all_iff.mpr (fun n => (ae_restrict_iff' (ho n).measurableSet).mp (he n))
  have hae : q =ᵐ[μ] f := by
    filter_upwards [hall, hcov] with x ha hx
    obtain ⟨n, hn⟩ := hx
    exact (heq n hn).trans (ha n hn)
  have hcont : ContinuousOn q (⋃ n, U n) :=
    (continuousOn_iUnion_iff_of_isOpen ho).mpr fun n => (hc n).congr (heq n)
  refine ⟨q, hae, hcont, ?_, heq⟩
  have hmin : q =ᵐ[μ] (fun x => min (q x) B) := by
    filter_upwards [hae, hB] with x hx hbx
    exact (min_eq_left (hx.le.trans hbx)).symm
  have h := eqOn_open_of_ae_eq (ae_restrict_of_ae hmin) (isOpen_iUnion ho)
    hcont (hcont.inf continuousOn_const)
  exact fun _ hx => (h hx).le.trans (min_le_right _ _)

end MMPCheck
