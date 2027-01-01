/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.RelaxedSmoothCoordinateEnergy
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlopeLocality
import Mathlib.MeasureTheory.Measure.Restrict

/-! Derivative locality on zero sets of smooth coordinate compositions.

The coordinate map may omit transverse directions. Exact minimal slopes of its
linear combinations suffice for these conclusions on the coordinate family;
no claim that this family determines all Sobolev functions is made.
-/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full ordinary derivative of a C1 coordinate function vanishes almost
everywhere on the zero set of its composition with the coordinate map. The
zero set need not be open or have zero measure. -/
theorem ae_fderiv_eq_zero_on_coordinate_zero_set
    {F : X → E} (hF : LipschitzWith 1 F)
    (hlinear : ∀ ℓ : E →L[ℝ] ℝ,
      IsMinimalRelaxedSlope μ
        (ContinuousMap.toLp 2 μ ℝ ⟨ℓ ∘ F, ℓ.continuous.comp hF.continuous⟩)
        ((memLp_const ‖ℓ‖).toLp (fun _ : X => ‖ℓ‖)))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∀ᵐ x ∂μ, ψ (F x) = 0 → fderiv ℝ ψ (F x) = 0 := by
  have hmin := isMinimalRelaxedSlope_c1_coordinate_composition hF hlinear hψ
  filter_upwards [hmin.ae_zero_on_zero_set,
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ)
      ⟨ψ ∘ F, hψ.continuous.comp hF.continuous⟩,
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ)
      ⟨fun x => ‖fderiv ℝ ψ (F x)‖,
        (hψ.continuous_fderiv (by norm_num)).norm.comp hF.continuous⟩]
    with x hx hf hg
  intro hzero
  apply norm_eq_zero.mp
  exact hg.symm.trans (hx (hf.trans hzero))

/-- Every fixed directional derivative of a C2 coordinate function has zero
ordinary derivative almost everywhere on the original function's zero set. -/
theorem ae_fderiv_directional_eq_zero_on_coordinate_zero_set
    {F : X → E} (hF : LipschitzWith 1 F)
    (hlinear : ∀ ℓ : E →L[ℝ] ℝ,
      IsMinimalRelaxedSlope μ
        (ContinuousMap.toLp 2 μ ℝ ⟨ℓ ∘ F, ℓ.continuous.comp hF.continuous⟩)
        ((memLp_const ‖ℓ‖).toLp (fun _ : X => ‖ℓ‖)))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (v : E) :
    ∀ᵐ x ∂μ, ψ (F x) = 0 →
      fderiv ℝ (fun z => fderiv ℝ ψ z v) (F x) = 0 := by
  have hfirst : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hdir : ContDiff ℝ 1 (fun z => fderiv ℝ ψ z v) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  filter_upwards [ae_fderiv_eq_zero_on_coordinate_zero_set hF hlinear hfirst,
    ae_fderiv_eq_zero_on_coordinate_zero_set hF hlinear hdir] with x hx hd
  intro hzero
  apply hd
  simp only [hx hzero, zero_apply]

/-- The ordinary Euclidean Laplacian of a C2 coordinate function vanishes
almost everywhere on the zero set of its composition. This supplies the
second-order locality needed when cutting off coordinate comparison tests. -/
theorem ae_coordinate_laplacian_eq_zero_on_zero_set
    {k : ℕ} {F : X → EuclideanSpace ℝ (Fin k)} (hF : LipschitzWith 1 F)
    (hlinear : ∀ ℓ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ,
      IsMinimalRelaxedSlope μ
        (ContinuousMap.toLp 2 μ ℝ ⟨ℓ ∘ F, ℓ.continuous.comp hF.continuous⟩)
        ((memLp_const ‖ℓ‖).toLp (fun _ : X => ‖ℓ‖)))
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ∀ᵐ x ∂μ, ψ (F x) = 0 →
      (∑ α, fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single α 1))
        (F x) (EuclideanSpace.single α 1)) = 0 := by
  have hcols (α : Fin k) :=
    ae_fderiv_directional_eq_zero_on_coordinate_zero_set hF hlinear hψ
      (EuclideanSpace.single α 1)
  filter_upwards [ae_all_iff.mpr hcols] with x hx
  intro hzero
  apply Finset.sum_eq_zero
  intro α _
  simp only [hx α hzero, zero_apply]

/-- Coordinate derivatives and their Euclidean trace vanish almost everywhere
on the ambient scalar zero set when exact linear slopes are known only on a
compact full-measure carrier. No coordinate Lipschitz bound off the carrier is
required. -/
theorem ae_coordinate_derivatives_zero_on_supported_zero_set
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure Z} [IsFiniteMeasure μ] {K : Set Z} (hK : IsCompact K)
    (hμK : ∀ᵐ z ∂μ, z ∈ K) {k : ℕ} {F : Z → EuclideanSpace ℝ (Fin k)}
    (hF : LipschitzOnWith 1 F K)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    (∀ ℓ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ,
      IsMinimalRelaxedSlope (μ.comap (Subtype.val : K → Z))
        (ContinuousMap.toLp 2 (μ.comap (Subtype.val : K → Z)) ℝ
          ⟨fun x : K => ℓ (F x), ℓ.continuous.comp hF.to_restrict.continuous⟩)
        ((memLp_const ‖ℓ‖).toLp (fun _ : K => ‖ℓ‖))) →
    ∀ᵐ z ∂μ, ψ (F z) = 0 →
      fderiv ℝ ψ (F z) = 0 ∧
      (∑ α, fderiv ℝ (fun w => fderiv ℝ ψ w (EuclideanSpace.single α 1))
        (F z) (EuclideanSpace.single α 1)) = 0 := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro hlinear
  have hmap : (μ.comap (Subtype.val : K → Z)).map Subtype.val = μ := by
    rw [map_comap_subtype_coe hK.measurableSet, Measure.restrict_eq_self_of_ae_mem hμK]
  rw [← hmap]
  apply (MeasurableEmbedding.subtype_coe hK.measurableSet).ae_map_iff.mpr
  filter_upwards [ae_fderiv_eq_zero_on_coordinate_zero_set hF.to_restrict hlinear
    (hψ.of_le (by norm_num)),
    ae_coordinate_laplacian_eq_zero_on_zero_set hF.to_restrict hlinear hψ]
    with x hfirst hsecond
  intro hzero
  exact ⟨hfirst hzero, hsecond hzero⟩

end MeasureTheory
