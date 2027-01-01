/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.SupportedLipschitzH1Approx
import CheegerColdingNaber.Analysis.Sobolev.ScalarH10
import CheegerColdingNaber.Analysis.Sobolev.LpNormalCompositionLimit
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lipschitz.Basic
import DifferentialGeometry.Analysis.Calculus.Manifold.LipschitzApproximation
import CheegerColdingNaber.Analysis.Sobolev.ScalarGradientLp

/-! Compact intrinsic Lipschitz functions belong to the canonical open-domain H1 zero closure. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every actual compact intrinsically Lipschitz scalar function is the
representative of a genuine element of the canonical H1 zero closure in any
open neighborhood of its compact closed support. -/
theorem exists_scalarH10_of_compact_lipschitz [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) {U : Set M} (hU : IsOpen U) (hsupp : tsupport f ⊆ U) :
    ∃ u : scalarH10 g U,
      (tensorH1ScalarLpNoncompact g (u : TensorH1Compl g 0 0) : M → ℝ)
        =ᵐ[riemannianVolumeMeasure I M g] f := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hfm : MemLp f 2 μ :=
    (Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hf).memLp_of_hasCompactSupport hc
  obtain ⟨S, C, hsupport, hS, _, hlim⟩ :=
    exists_bounded_supported_smooth_tensor_approx_of_compact_lipschitz g hf hc hU hsupp
  let V (n : ℕ) : scalarH10 g U :=
    ⟨smoothToTensorH1Compl g 0 0 (S n), smooth_mem_scalarH10 g (hsupport n)⟩
  let J := (tensorH1ScalarLpNoncompact g).comp (scalarH10 g U).subtypeL
  have hJ : Tendsto (fun n => J (V n)) atTop (𝓝 (hfm.toLp f)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    apply eLpNorm_congr_ae
    have ha : (J (V n) : M → ℝ) =ᵐ[μ] TensorRSField.scalar0 (S n).toCcTensor.toSection := by
      change (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 (S n)) : M → ℝ)
        =ᵐ[μ] TensorRSField.scalar0 (S n).toCcTensor.toSection
      rw [tensorH1ScalarLpNoncompact_smooth]
      exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2)
    filter_upwards [ha, MemLp.coeFn_toLp hfm] with x hx hy
    simp only [Pi.sub_apply, hx, hy]
  obtain ⟨u, hu, _, _⟩ := Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit
    J (0 : scalarH10 g U →L[ℝ] ℝ) V hS hJ
      (tendsto_const_nhds (x := (0 : ℝ))) (fun _ => by simp)
  refine ⟨u, ?_⟩
  rw [show tensorH1ScalarLpNoncompact g (u : TensorH1Compl g 0 0) = hfm.toLp f from hu]
  exact MemLp.coeFn_toLp hfm
end DifferentialGeometry
