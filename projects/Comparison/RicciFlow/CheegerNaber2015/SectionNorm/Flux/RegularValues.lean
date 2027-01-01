import DifferentialGeometry.Topology.Manifold.Sard
import Mathlib.Topology.Order.IsLUB

/-! Regular levels for local boundary fluxes in Cheeger–Naber (3.9). -/

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

/-- Almost every real number is a regular value of a smooth real-valued function
on a sigma-compact boundaryless manifold. -/
theorem ContMDiff.ae_regular_value {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∀ᵐ r : ℝ ∂volume, ∀ x : M, f x = r → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
  let bad (n : ℕ) := f '' {x | x ∈ compactCovering M n ∧
    ¬ Function.Surjective (mfderiv I 𝓘(ℝ, ℝ) f x)}
  have hnull : volume (⋃ n, bad n) = 0 :=
    measure_iUnion_null fun n => hf.sard_of_isCompact (isCompact_compactCovering M n) volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with r hr x hxr hxr'
  obtain ⟨n, hn⟩ := exists_mem_compactCovering x
  apply hr (mem_iUnion.mpr ⟨n, x, ⟨hn, ?_⟩, hxr⟩)
  rw [hxr']
  change ¬ Function.Surjective (0 : E →L[ℝ] ℝ)
  intro h
  obtain ⟨v, hv⟩ := h 1
  exact zero_ne_one (by simpa only [zero_apply] using hv)

/-- One strictly decreasing sequence approaching zero is globally regular,
including when the smooth function is defined only on an open manifold. -/
theorem ContMDiff.exists_regular_values_strictAnti_tendsto_zero
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∃ a : ℕ → ℝ, StrictAnti a ∧ (∀ n, 0 < a n ∧ ∀ x, f x = a n →
      mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) ∧ Tendsto a atTop (𝓝 0) :=
  (Measure.dense_of_ae hf.ae_regular_value).exists_seq_strictAnti_tendsto 0
