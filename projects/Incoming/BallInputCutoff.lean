/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

/-! # Proper cutoffs from the difference of a pole and a bounded potential

Fix the metric first. The lower Laplacian bound is obtained on a Kähler
slice by tracing the positivity of the background plus the scaled pole.
The cutoff index is sent to infinity on this one slice.
-/

open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost gradient_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

/-- The corrected pole has compact superlevel sets and Laplacian bounded below.
This produces exactly the smooth compact cutoffs in the outgoing Sobolev estimate. -/
theorem outgoing_cutoffs_of_pole (g : SmoothRiemannianMetric I M)
    (P φ : C^∞⟮I, M; ℝ⟯) (a B : ℝ) (ha : 0 < a)
    (hk : ∀ z : ℝ, IsCompact {x | z ≤ P x}) (hn : ∀ x, P x ≤ 0)
    (hφ : ∀ x, |φ x| ≤ B)
    (hlap : ∀ x, -(Module.finrank ℝ E : ℝ) ≤ a * ΔG g P x - ΔG g φ x)
    (hfin : IsFiniteMeasure (riemannianVolumeMeasure I M g)) :
    let μ := riemannianVolumeMeasure I M g
    ∃ χ : ℕ → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k) ∧ HasCompactSupport (χ k)) ∧
      (∀ k x, χ k x ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => χ k x) atTop (𝓝 1)) ∧
      Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x) ∂μ)
        atTop (𝓝 0) := by
  intro μ
  let L : C^∞⟮I, M; ℝ⟯ := -(a • P + (-1 : ℝ) • φ + ContMDiffMap.const (-(B + 1)))
  have hL (x) : L x = -(a * P x + -1 * φ x + -(B + 1)) := rfl
  have hlo (x) : 1 ≤ L x := by
    linarith only [hL x, mul_nonpos_of_nonneg_of_nonpos ha.le (hn x), (abs_le.mp (hφ x)).1]
  have hc (z : ℝ) : IsCompact {x | L x ≤ z} := by
    apply (hk ((1 - z) / a)).of_isClosed_subset
      (isClosed_le L.contMDiff.continuous continuous_const)
    intro x hx
    change L x ≤ z at hx
    change (1 - z) / a ≤ P x
    apply (div_le_iff₀ ha).mpr
    linarith only [hL x, hx, (abs_le.mp (hφ x)).1]
  let d : ℝ := Module.finrank ℝ E
  let K := ∫ _x : M, d ∂μ
  have cost : ∃ f : M → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K ∧
      ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x := by
    refine ⟨fun _ => d, integrable_const d, le_rfl, fun x => ⟨Nat.cast_nonneg _, ?_⟩⟩
    unfold L
    rw [neg_neg, Δ_g_add, Δ_g_const, add_zero, Δ_g_add, laplace_scale, laplace_scale,
      neg_one_mul, ← sub_eq_add_neg]
    exact hlap x
  let χ := logCut L
  have hs := logCut_support L hc
  have hb (i : ℕ) (x : M) : χ i x ∈ Icc (0 : ℝ) 1 :=
    (cutoff_spec i).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hlo x)))
  refine ⟨fun i x => χ i x, fun i => ⟨(χ i).contMDiff, hs i⟩, hb,
    Eventually.of_forall fun x => tendsto_cutoff (-L x), ?_⟩
  have hz : Tendsto (fun i : ℕ => 2 * K / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun i => integral_nonneg (normGradSqFun_nonneg g (χ i))) (fun i => ?_) hz
  obtain ⟨hi, hcost⟩ := lap_cost g L i (hs i) K cost
  exact (gradient_cost g (χ i) (hs i) (hb i) hi).2.trans hcost

end MMPCheck.Projective
