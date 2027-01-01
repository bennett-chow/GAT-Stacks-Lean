/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlopeCoordinateChain
import CheegerColdingNaber.Analysis.Sobolev.RelaxedEnergy
import CheegerColdingNaber.MeasureTheory.ContinuousTestL2Transport
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Constructed exact minimal slopes for the full C1 coordinate family. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- C1 coordinate compositions belong to the relaxed domain and have exactly
the ordinary derivative norm as minimal slope, when linear coordinates have
already proved constant minimal slopes. No global Lipschitz assumption on the
C1 function and no determining-coordinate assumption are required. -/
theorem isMinimalRelaxedSlope_c1_coordinate_composition
    {F : X → E} (hF : LipschitzWith 1 F)
    (hlinear : ∀ ℓ : E →L[ℝ] ℝ,
      IsMinimalRelaxedSlope μ
        (ContinuousMap.toLp 2 μ ℝ ⟨ℓ ∘ F, ℓ.continuous.comp hF.continuous⟩)
        ((memLp_const ‖ℓ‖).toLp (fun _ : X => ‖ℓ‖)))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    IsMinimalRelaxedSlope μ
      (ContinuousMap.toLp 2 μ ℝ ⟨ψ ∘ F, hψ.continuous.comp hF.continuous⟩)
      (ContinuousMap.toLp 2 μ ℝ ⟨fun x => ‖fderiv ℝ ψ (F x)‖,
        (hψ.continuous_fderiv (by norm_num)).norm.comp hF.continuous⟩) := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_range hF.continuous) hψ.locallyLipschitz.locallyLipschitzOn
  have hcomp : LipschitzWith K (ψ ∘ F) := by
    intro x y
    apply (hK (mem_range_self x) (mem_range_self y)).trans
    gcongr
    simpa only [ENNReal.coe_one, one_mul] using hF x y
  let C : C(X, ℝ) := ⟨ψ ∘ F, hψ.continuous.comp hF.continuous⟩
  have hm : MemLp (ψ ∘ F) 2 μ := ContinuousMap.memLp μ ℝ C
  obtain ⟨g, hg, _⟩ := existsUnique_minimal_relaxedSlope_of_lipschitz hcomp hm
  have hclass : hm.toLp (ψ ∘ F) = ContinuousMap.toLp 2 μ ℝ C := by
    apply Lp.ext
    exact hm.coeFn_toLp.trans (ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) C).symm
  change IsMinimalRelaxedSlope μ (hm.toLp (ψ ∘ F)) g at hg
  rw [hclass] at hg
  have heq := hg.ae_eq_norm_fderiv_comp_of_linear_minima hF hlinear hψ
    (ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) C)
  have hcanon : g = ContinuousMap.toLp 2 μ ℝ
      ⟨fun x => ‖fderiv ℝ ψ (F x)‖,
        (hψ.continuous_fderiv (by norm_num)).norm.comp hF.continuous⟩ := by
    apply Lp.ext
    exact heq.trans (ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ)
      ⟨fun x => ‖fderiv ℝ ψ (F x)‖,
        (hψ.continuous_fderiv (by norm_num)).norm.comp hF.continuous⟩).symm
  exact hcanon ▸ hg

/-- The canonical relaxed energy on the C1 coordinate family is the actual
integral of the squared ordinary derivative norm. -/
theorem relaxedSlopeEnergy_c1_coordinate_composition
    {F : X → E} (hF : LipschitzWith 1 F)
    (hlinear : ∀ ℓ : E →L[ℝ] ℝ,
      IsMinimalRelaxedSlope μ
        (ContinuousMap.toLp 2 μ ℝ ⟨ℓ ∘ F, ℓ.continuous.comp hF.continuous⟩)
        ((memLp_const ‖ℓ‖).toLp (fun _ : X => ‖ℓ‖)))
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    relaxedSlopeEnergy μ
      (ContinuousMap.toLp 2 μ ℝ ⟨ψ ∘ F, hψ.continuous.comp hF.continuous⟩) =
        ENNReal.ofReal (∫ x, ‖fderiv ℝ ψ (F x)‖ ^ 2 ∂μ) := by
  rw [(isMinimalRelaxedSlope_c1_coordinate_composition hF hlinear hψ).energy_eq,
    norm_sq_continuous_toLp_eq_integral]
  rfl
end MeasureTheory
