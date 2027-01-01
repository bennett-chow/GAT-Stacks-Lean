/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.LocalPoissonTesting
import Mathlib.MeasureTheory.Measure.FiniteMeasure


/-! Actual gradient-energy integrability and mass-normalized upper bounds from
buffered local smoothness and pointwise gradient control on finite observations. -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Buffered local smoothness and an actual gradient bound give integrability
and the sharp mass-weighted energy bound on every finite observation. -/
theorem integrable_gradient_energy_of_buffered_smoothness
    (g : SmoothRiemannianMetric I M) {D U : Set M}
    (hD : IsClosed D) (hU : IsOpen U) (hDU : D ⊆ U)
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (σ : FiniteMeasure D) (L : ℝ≥0)
    (hgrad : ∀ x ∈ D, Real.sqrt (normGradSqFun g u x) ≤ L) :
    Integrable (fun x : D => normGradSqFun g u x) (σ : Measure D) ∧
      (∫ x : D, normGradSqFun g u x ∂(σ : Measure D)) ≤ (L : ℝ) ^ 2 * σ.mass := by
  obtain ⟨F, hF, hFu⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn hD hU hDU hu
  have heq (x : D) : normGradSqFun g F x = normGradSqFun g u x := by
    have hg : gradFun g F x = gradFun g u x := by
      simp only [gradFun_def]
      rw [(hFu x x.property).mfderiv_eq]
      rfl
    simp only [normGradSqFun_def, hg]
  have hcont : Continuous (fun x : D => normGradSqFun g u x) := by
    have hh : Continuous (fun x : D => normGradSqFun g F x) :=
      (normGradSqFun_continuous g hF).comp continuous_subtype_val
    exact hh.congr heq
  have hb (x : D) : normGradSqFun g u x ≤ (L : ℝ) ^ 2 := by
    have hs := Real.sq_sqrt (normGradSqFun_nonneg g u x)
    have hh := hgrad x x.property
    nlinarith [Real.sqrt_nonneg (normGradSqFun g u x), L.coe_nonneg]
  have hi : Integrable (fun x : D => normGradSqFun g u x) (σ : Measure D) := by
    apply (integrable_const ((L : ℝ) ^ 2)).mono_nonneg hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => normGradSqFun_nonneg g u x)
    exact Eventually.of_forall hb
  refine ⟨hi, ?_⟩
  have hh := integral_mono hi (integrable_const ((L : ℝ) ^ 2)) hb
  simpa only [integral_const, smul_eq_mul, Measure.real, ← FiniteMeasure.ennreal_mass,
    ENNReal.coe_toReal, mul_comm] using hh

end RicciFlow.Analysis.Estimates

namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Buffered gradient control supplies the actual energy integrability and
mass-normalized upper bound along the original weakly converging observations. -/
theorem gradient_energy_limsup_of_buffered_gradient_bound
    (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
    [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)] [∀ n, SigmaCompactSpace (M n)]
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (D U : ∀ n, Set (M n))
    (hD : ∀ n, IsClosed (D n)) (hU : ∀ n, IsOpen (U n)) (hDU : ∀ n, D n ⊆ U n)
    (u : ∀ n, M n → ℝ) (hu : ∀ n, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u n) (U n))
    (L : ℝ≥0) (hgrad : ∀ n x, x ∈ D n → Real.sqrt (normGradSqFun (g n) (u n) x) ≤ L)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
    let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
    ∀ (σ : ∀ n, FiniteMeasure (D n)) (F : ∀ n, D n → Y),
    (∀ n, Measurable (F n)) → ∀ (ν : FiniteMeasure Y),
    Tendsto (fun n => (σ n).map (F n)) atTop (𝓝 ν) →
    (∀ n, Integrable (fun x : D n => normGradSqFun (g n) (u n) x) (σ n : Measure _)) ∧
    ∀ η > 0, ∀ᶠ n in atTop,
      (∫ x : D n, normGradSqFun (g n) (u n) x ∂(σ n : Measure _)) ≤
        (L : ℝ) ^ 2 * ν.mass + η := by
  let : ∀ n, MeasurableSpace (M n) := fun n => borel (M n)
  let : ∀ n, BorelSpace (M n) := fun _ => ⟨rfl⟩
  dsimp only
  intro σ F hFm ν hweak
  have hi (n : ℕ) := integrable_gradient_energy_of_buffered_smoothness (g n)
    (hD n) (hU n) (hDU n) (hu n) (σ n) L (hgrad n)
  have hmass : Tendsto (fun n => ((σ n).mass : ℝ)) atTop (𝓝 (ν.mass : ℝ)) := by
    have hh := (NNReal.continuous_coe.tendsto ν.mass).comp hweak.mass
    simpa only [FiniteMeasure.mass, FiniteMeasure.map_apply _ (hFm _) MeasurableSet.univ,
      preimage_univ, Function.comp_def] using hh
  refine ⟨fun n => (hi n).1, ?_⟩
  intro η hη
  have hlim := hmass.const_mul ((L : ℝ) ^ 2)
  filter_upwards [hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hη))] with n hn
  exact (hi n).2.trans hn.le

end RicciFlow.Analysis.Estimates
