/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Calculus.SmoothBoundedIdentity
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactScalarH1Injective
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularSmoothContraction
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.HilbertBoundedGraphOrder
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform smooth-test bounds extend to actual bounded canonical H1 zero tests. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A continuous H1 functional with a genuine uniform bound on original compact
smooth tests has that same bound on bounded H1_0 elements. No representative is
integrated against a possibly singular measure. -/
theorem scalarH10_linear_le_of_bounded_smooth_tests
    (g : SmoothRiemannianMetric I M) (U : Set M)
    (l : TensorH1Compl g 0 0 →L[ℝ] ℝ) (m : ℝ)
    (hl : ∀ T : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 T.toCcTensor.toSection) ⊆ U →
      ∀ C : ℝ, 0 ≤ C → (∀ x, |TensorRSField.scalar0 T.toCcTensor.toSection x| ≤ C) →
      l (smoothToTensorH1Compl g 0 0 T) ≤ C * m)
    (u : scalarH10 g U) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |tensorH1ScalarLpNoncompact g u x| ≤ B) : l u ≤ B * m := by
  classical
  let P := scalarH10 g U
  let J := tensorH1ScalarLpNoncompact g
  let ι := smoothToTensorH1Compl g 0 0
  let A : P →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) := J.comp P.subtypeL
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp u.property
  choose T hTs hTz using hz
  have hTlim : Tendsto (fun n => ι (T n)) atTop (𝓝 (u : TensorH1Compl g 0 0)) := by
    have heq (n : ℕ) : ι (T n) = z n := hTz n
    simpa only [heq] using hzlim
  obtain ⟨C, hC⟩ := hTlim.cauchySeq.isBounded_range.exists_norm_le
  have hmargin (ε : ℝ) (hε : 0 < ε) : l u ≤ (B + ε) * m := by
    obtain ⟨φ, L, hφ, hL, hφ0, hφid, hφb⟩ :=
      Real.exists_smooth_lipschitz_bounded_eq_id hB hε
    let W (n : ℕ) := scalarTensorSmoothComp g φ hφ hφ0 (T n)
    have hWs (n : ℕ) : tsupport (TensorRSField.scalar0 (W n).toCcTensor.toSection) ⊆ U := by
      rw [scalarTensorSmoothComp_scalar]
      exact (tsupport_comp_subset hφ0 _).trans (hTs n)
    let V : ℕ → P := fun n => ⟨ι (W n), smooth_mem_scalarH10 g (hWs n)⟩
    have hVn (n : ℕ) : ‖V n‖ ≤ (L : ℝ) * C :=
      (scalarTensorSmoothComp_norm_le g φ hφ hφ0 hL (T n)).trans
        (mul_le_mul_of_nonneg_left (hC _ (mem_range_self n)) L.coe_nonneg)
    have hid : hL.compLp hφ0 (J u) = J u := by
      apply Lp.ext
      filter_upwards [hL.coeFn_compLp hφ0 (J u), hu] with x hx hxu
      rw [hx]
      exact hφid _ hxu
    have hlim : Tendsto (fun n => A (V n)) atTop (𝓝 (J u)) := by
      have hh := (hL.continuous_compLp hφ0).continuousAt.tendsto.comp
        (J.continuous.continuousAt.tendsto.comp hTlim)
      rw [hid] at hh
      have heq (n : ℕ) : A (V n) = hL.compLp hφ0 (J (ι (T n))) :=
        scalarTensorSmoothComp_scalarLp g φ hφ hφ0 hL (T n)
      simpa only [heq, Function.comp_def] using hh
    have hlV (n : ℕ) : (l.comp P.subtypeL) (V n) ≤ (B + ε) * m := by
      apply hl (W n) (hWs n) (B + ε) (by positivity)
      intro x
      rw [scalarTensorSmoothComp_scalar]
      exact hφb _
    obtain ⟨v, hv, _, hvl⟩ :=
      Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit_le
        A (l.comp P.subtypeL) V hVn hlim hlV
    have heq : (v : TensorH1Compl g 0 0) = u :=
      tensorH1ScalarLpNoncompact_injective g hv
    change l (v : TensorH1Compl g 0 0) ≤ (B + ε) * m at hvl
    rwa [heq] at hvl
  have ht : Tendsto (fun n : ℕ => (B + 1 / ((n : ℝ) + 1)) * m) atTop
      (𝓝 (B * m)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const m
  have hpos (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  exact ge_of_tendsto ht (Eventually.of_forall fun (n : ℕ) =>
    hmargin (1 / ((n : ℝ) + 1)) (hpos n))
end DifferentialGeometry
