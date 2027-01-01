/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Positive heat integrals from smooth compactly supported minorants -/
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every nonnegative smooth initial datum is recovered by compact minorants
which agree with it eventually at each point. An infinite upper bound is allowed. -/
theorem lintegral_le_of_smooth_compact_minorants (μ : Measure M) {v : M → ℝ}
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v) (hpos : ∀ x, 0 ≤ v x) (B : ℝ≥0∞)
    (htest : ∀ φ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ v x) → (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) ≤ B) :
    (∫⁻ x, ENNReal.ofReal (v x) ∂μ) ≤ B := by
  have hb (n : ℕ) : ∃ χ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ ∀ x ∈ compactCovering M n, χ x = 1 := by
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
    have hc := isCompact_compactCovering M n
    obtain ⟨U, ho, hsub, hcl⟩ := exists_isOpen_superset_and_isCompact_closure hc
    obtain ⟨χ, hs, hr, hU, hone⟩ := exists_contMDiff_support_eq_eq_one_iff
      (n := ⊤) 𝓘(ℝ, E) ho hc.isClosed hsub
    exact ⟨χ, hs, HasCompactSupport.of_support_subset_isCompact hcl (hU.le.trans subset_closure),
      fun x => hr (mem_range_self x), fun x hx => (hone x).mp hx⟩
  choose χ hs hc hr hone using hb
  let F := fun (n : ℕ) (x : M) => ENNReal.ofReal (χ n x * v x)
  have hcount (n : ℕ) : (∫⁻ x, F n x ∂μ) ≤ B := htest _ ((hs n).mul hv) (hc n).mul_right
    (fun x => mul_nonneg (hr n x).1 (hpos x))
    (fun x => mul_le_of_le_one_left (hpos x) (hr n x).2)
  have hlim (x : M) : Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (v x))) := by
    obtain ⟨n, hn⟩ := exists_mem_compactCovering x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    simp only [F, hone m x (compactCovering_subset M hm hn), one_mul]
  have hFatou := lintegral_liminf_le (μ := μ) (u := atTop)
    (fun n => ((hs n).continuous.measurable.mul hv.continuous.measurable).ennreal_ofReal)
  change (∫⁻ x, liminf (fun n => F n x) atTop ∂μ) ≤
    liminf (fun n => ∫⁻ x, F n x ∂μ) atTop at hFatou
  simp only [(hlim _).liminf_eq] at hFatou
  exact hFatou.trans ((liminf_le_liminf (Eventually.of_forall hcount)).trans_eq
    tendsto_const_nhds.liminf_eq)

end RicciFlow.VolumeDichotomy
