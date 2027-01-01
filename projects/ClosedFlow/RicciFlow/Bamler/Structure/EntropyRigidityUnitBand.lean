/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyRigidityScaleOne
import RicciFlow.Bamler.Structure.EntropyRigidityNormalization

/-! # Entropy rigidity on the original good-time band

The static conclusion of `Lem_lower_bound_WW`, arXiv:2009.03243v2, for every
original time in the closed interval `[1,2]`. This is the entire time range used
by `Prop_eps_regularity_np2`; arbitrary-positive-time uniformity is separate.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
  DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff BigOperators ENNReal Topology

namespace RicciFlow.Bamler.Structure

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

universe u v w

/-- One positive threshold works at every original time in the closed unit band.
Only the original analytic inputs occur in the statement; normalization and its
safe common bound `2*A` are derived internally. -/
theorem exists_pos_entropyRigidity_on_unit_band (n : ℕ) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (E : Type u) (H : Type v) (M : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [I.Boundaryless], Module.finrank ℝ E = n →
      ∀ (g : SmoothRiemannianMetric I M) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ (y : Fin (Module.finrank ℝ E) → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) →
      ∀ τ : ℝ, τ ∈ Icc (1 : ℝ) 2 → ∀ W : ℝ,
      let μ := riemannianVolumeMeasure I M g
      let ν := perelmanWeightedMeasure μ (Module.finrank ℝ E) τ f
      IsProbabilityMeasure ν → (∀ q, -A ≤ f q) →
      (∀ i, (∫ q, y i q ^ 2 ∂ν) ≤ A) →
      (∫ q, normGradSqFun g f q ∂ν) ≤ A →
      (∫ q, Real.sqrt τ * (∑ i, Real.sqrt (normSq0S g q 2 (hessTensorAt g (y i) q))) +
        (∑ i, ∑ j, |g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
          (if i = j then 1 else 0)|) + |f q - (∑ i, y i q ^ 2) / (4 * τ) - W| ∂ν) ≤ δ →
      -ε ≤ W  := by
  obtain ⟨δ, hδ, hh⟩ := exists_pos_entropyRigidity_scale_one.{u,v,w} n (2 * A) hε
  refine ⟨δ, hδ, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ hdim g f hf y hy τ hτ W μ ν hp hlo hm hA he
  obtain ⟨hp', hy', hlo', hA', hm', he'⟩ :=
    entropyRigidityInputs_normalize_of_mem_Icc g hf y hy hτ hp hlo hA hm he
  exact hh E H M I hdim
    (scaleMetric τ⁻¹ (inv_pos.mpr (zero_lt_one.trans_le hτ.1)) g) f hf
    (fun i p => Real.sqrt τ⁻¹ * y i p) hy' W hp' hlo' hm' hA' he'

end RicciFlow.Bamler.Structure
