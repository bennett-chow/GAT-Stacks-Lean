import IndexTheory.Geometry.ProductNeckIsometricEnd
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Support and plateau estimates for the smooth neck cutoff -/
noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace IndexTheory

/-- The neck cutoff is identically one on a neighbourhood of every point strictly inside
its plateau. -/
theorem neckChi_eventually_eq_one {ε u : ℝ} (hε : 0 < ε)
    (hu : u ∈ Ioo (-(ε / 8)) (ε / 8)) :
    neckChi ε =ᶠ[𝓝 u] fun _ => 1 := by
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
  exact neckChi_eq_one hε hv.1.le hv.2.le

/-- The neck cutoff vanishes on a neighbourhood outside its closed support window. -/
theorem neckChi_eventually_eq_zero {ε u : ℝ} (hε : 0 < ε)
    (hu : u < -(ε / 4) ∨ ε / 4 < u) :
    neckChi ε =ᶠ[𝓝 u] fun _ => 0 := by
  rcases hu with hu | hu
  · filter_upwards [Iio_mem_nhds hu] with v hv
    change v < -(ε / 4) at hv
    exact neckChi_eq_zero_of_le hε (by linarith)
  · filter_upwards [Ioi_mem_nhds hu] with v hv
    change ε / 4 < v at hv
    exact neckChi_eq_zero_of_ge hε (by linarith)

/-- The topological support of the neck cutoff lies in its closed support window. -/
theorem tsupport_neckChi_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (neckChi ε) ⊆ Icc (-(ε / 4)) (ε / 4) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  constructor
  · by_contra hn
    exact hu (neckChi_eq_zero_of_le hε (by linarith))
  · by_contra hn
    exact hu (neckChi_eq_zero_of_ge hε (by linarith))

/-- All positive-order derivatives vanish strictly inside the plateau of the neck cutoff. -/
theorem iteratedDeriv_neckChi_eq_zero_of_mem_plateau {ε u : ℝ} (hε : 0 < ε)
    (hu : u ∈ Ioo (-(ε / 8)) (ε / 8)) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (neckChi ε) u = 0 := by
  rw [(neckChi_eventually_eq_one hε hu).iteratedDeriv_eq n]
  simp only [iteratedDeriv_const, Nat.ne_of_gt hn, ↓reduceIte]

/-- Each fixed derivative order of the compactly supported neck cutoff is globally bounded. -/
theorem exists_bound_iteratedDeriv_neckChi {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, |iteratedDeriv n (neckChi ε) u| ≤ B := by
  have hc := (contDiff_neckChi ε).continuous_iteratedDeriv n (by simp)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -ε) (b := ε)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : u ∈ Icc (-ε) ε
  · have hb : |iteratedDeriv n (neckChi ε) u| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB u hu
    exact hb.trans (le_max_left _ _)
  · have hz : neckChi ε =ᶠ[𝓝 u] fun _ => 0 := by
      apply neckChi_eventually_eq_zero hε
      simp only [mem_Icc, not_and_or, not_le] at hu
      rcases hu with hu | hu
      · left; linarith
      · right; linarith
    rw [hz.iteratedDeriv_eq n, iteratedDeriv_fun_const_zero, abs_zero]
    exact le_max_right _ _

/-- Three nested copies of the neck cutoff. The outer output cutoff and the complement of the
inner output cutoff are constant on the transition window of the middle source cutoff. -/
theorem neckChi_nested_transition {ε : ℝ} (hε : 0 < ε) :
    (∀ u, neckChi (ε / 4) u ≠ 0 → neckChi ε u = 1) ∧
    (∀ u, 1 - neckChi (ε / 4) u ≠ 0 → neckChi (ε / 16) u = 0) ∧
    (∀ u ∈ Icc (ε / 32) (ε / 16),
      neckChi ε =ᶠ[𝓝 u] (fun _ => 1) ∧
      neckChi (ε / 16) =ᶠ[𝓝 u] (fun _ => 0)) ∧
    (∀ u, 0 ≤ u → u ∉ Icc (ε / 32) (ε / 16) →
      (neckChi (ε / 4) =ᶠ[𝓝 u] (fun _ => 1)) ∨
      (neckChi (ε / 4) =ᶠ[𝓝 u] (fun _ => 0))) := by
  have h4 : 0 < ε / 4 := by positivity
  have h16 : 0 < ε / 16 := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    have hs := tsupport_neckChi_subset h4 (subset_closure hu)
    exact neckChi_eq_one hε (by linarith [hs.1]) (by linarith [hs.2])
  · intro u hu
    by_cases hlow : u ≤ -((ε / 16) / 4)
    · exact neckChi_eq_zero_of_le h16 (by linarith)
    by_cases hhigh : (ε / 16) / 4 ≤ u
    · exact neckChi_eq_zero_of_ge h16 (by linarith)
    have hone : neckChi (ε / 4) u = 1 :=
      neckChi_eq_one h4 (by linarith) (by linarith)
    exact False.elim (hu (by rw [hone, sub_self]))
  · intro u hu
    exact ⟨neckChi_eventually_eq_one hε ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      neckChi_eventually_eq_zero h16 (Or.inr (by linarith [hu.1]))⟩
  · intro u hu hn
    simp only [mem_Icc, not_and_or, not_le] at hn
    rcases hn with hn | hn
    · exact Or.inl (neckChi_eventually_eq_one h4 ⟨by linarith, by linarith⟩)
    · exact Or.inr (neckChi_eventually_eq_zero h4 (Or.inr (by linarith)))

end IndexTheory
