/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SameExcessEnergyTransport

/-! # Bochner admission for the same native positive-excess tests -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma scalar_pos_l2 (q : SmoothRiemannianMetric I M) (a : TensorH1Compl q 0 0) :
    scalarH1ToL2 q (scalarH1PosPart q a) = Lp.posPart (scalarH1ToL2 q a) :=
  Lp.ext ((scalarH1PosPart_scalar q a).trans (Lp.coeFn_posPart _).symm)

private lemma scalar_pos_measurable (q : SmoothRiemannianMetric I M) :
    @Measurable _ _ (borel _) (borel _) (scalarH1PosPart q) := by
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  apply ((scalarH1ToL2 q).continuous.measurableEmbedding
    (scalarH1ToL2_injective q)).measurable_comp_iff.mp
  have hc := Lp.continuous_posPart.comp (scalarH1ToL2 q).continuous
  have he : (scalarH1ToL2 q) ∘ (scalarH1PosPart q) =
      Lp.posPart ∘ (scalarH1ToL2 q) := funext (scalar_pos_l2 q)
  rw [he]
  exact hc.measurable

/-- The given native excess tests are Bochner L2 for arbitrary L2 inputs and clocks. -/
theorem moving_vector_excess_memLp
    (q : SmoothRiemannianMetric I M) {K : Set ℝ} {A : ℝ}
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (Z : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0)
    (hLm : @Measurable _ _ (borel _) (borel _) L)
    (hZm : @Measurable _ _ (borel _) (borel _) Z)
    (hbound : ∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      ‖scalarH1PosPart q (L (t, a) - k)‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤
        A * (‖a‖ ^ 2 + ‖k‖ ^ 2))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K) (hτ : Measurable τ)
    (u : Ω → TensorH1Compl q 1 0) (k : Ω → TensorH1Compl q 0 0)
    (hu : MemLp u 2 μ) (hk : MemLp k 2 μ) :
    MemLp (fun r => scalarH1PosPart q (L (τ r, u r) - k r)) 2 μ ∧
    MemLp (fun r => Z (τ r, (u r, k r))) 2 μ ∧
    MemLp (fun r => (Z (τ r, (u r, k r)),
      -scalarH1PosPart q (L (τ r, u r) - k r))) 2 μ := by
  classical
  let : MeasurableSpace (TensorH1Compl q 1 0) := borel _
  let : BorelSpace (TensorH1Compl q 1 0) := ⟨rfl⟩
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  have hLm' : Measurable L := hLm.mono OpensMeasurableSpace.borel_le le_rfl
  have hZm' : Measurable Z := hZm.mono OpensMeasurableSpace.borel_le le_rfl
  let β : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 0 0 :=
    fun p => scalarH1PosPart q (L (p.1, p.2.1) - p.2.2)
  have hβm : Measurable β := (scalar_pos_measurable q).comp
    ((hLm'.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (measurable_snd.comp measurable_snd))
  have hinput := hτ.aemeasurable.prodMk
    (hu.aestronglyMeasurable.aemeasurable.prodMk hk.aestronglyMeasurable.aemeasurable)
  have hβms : AEStronglyMeasurable (fun r => β (τ r, (u r, k r))) μ :=
    (hβm.comp_aemeasurable hinput).aestronglyMeasurable
  have hZms : AEStronglyMeasurable (fun r => Z (τ r, (u r, k r))) μ :=
    (hZm'.comp_aemeasurable hinput).aestronglyMeasurable
  have hui := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hki := (memLp_two_iff_integrable_sq_norm hk.aestronglyMeasurable).mp hk
  have hBi := (hui.add hki).const_mul A
  have hβ : MemLp (fun r => β (τ r, (u r, k r))) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hβms).mpr
    apply hBi.mono' (hβms.norm.pow 2)
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hbound (τ r) (u r) (k r))
  have hZ : MemLp (fun r => Z (τ r, (u r, k r))) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hZms).mpr
    apply hBi.mono' (hZms.norm.pow 2)
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hbound (τ r) (u r) (k r))
  refine ⟨hβ, hZ, ?_⟩
  have hpair := hZms.prodMk hβms.neg
  apply (memLp_two_iff_integrable_sq_norm hpair).mpr
  apply hBi.mono' (hpair.norm.pow 2)
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hmax : ‖(Z (τ r, (u r, k r)), -β (τ r, (u r, k r)))‖ ^ 2 ≤
      ‖β (τ r, (u r, k r))‖ ^ 2 + ‖Z (τ r, (u r, k r))‖ ^ 2 := by
    rw [Prod.norm_def, norm_neg]
    rcases le_total ‖Z (τ r, (u r, k r))‖ ‖β (τ r, (u r, k r))‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_left (sq_nonneg _)
  exact hmax.trans (hbound (τ r) (u r) (k r))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
