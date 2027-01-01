/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularTensorVariational

/-! Actual zero regions of the closed annular H1 test space. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every actual annular H1 closure element vanishes almost everywhere on the
inner ball and outside the outer ball. This is not an H01 identification. -/
theorem annular_tensor_h1_scalar_zero_regions
    (g : SmoothRiemannianMetric I M) (o : M) (u : annularTensorH1Space g o) :
    (tensorH1ScalarLpNoncompact g u : M → ℝ) =ᵐ[(riemannianVolumeMeasure I M g).restrict
      (riemannianBallOf g o 1 ∪ (riemannianBallOf g o 2)ᶜ)] 0 := by
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o 1 ∪ (riemannianBallOf g o 2)ᶜ
  have hball (r : ℝ) : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hA : MeasurableSet A := (hball 1).measurableSet.union (hball 2).measurableSet.compl
  have hm : μ.restrict A ≤ (1 : ENNReal) • μ := by simpa using Measure.restrict_le_self
  let Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict A) :=
    Lp.LpToLpOfMeasureLeSMul (by simp : (1 : ENNReal) ≠ ⊤) hm
  have hQ (v : Lp ℝ 2 μ) : (Q v : M → ℝ) =ᵐ[μ.restrict A] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hm v
  have hclosed : IsClosed {v : TensorH1Compl g 0 0 | Q (tensorH1ScalarLpNoncompact g v) = 0} :=
    isClosed_eq (Q.continuous.comp (tensorH1ScalarLpNoncompact g).continuous) continuous_const
  have hzero : ∀ v ∈ closure ((smoothToTensorH1Compl g 0 0) ''
      {S : SmoothCcTensorH1 g 0 0 | S ∈ annularTensorTests g o}),
      Q (tensorH1ScalarLpNoncompact g v) = 0 := by
    apply closure_minimal ?_ hclosed
    rintro v ⟨S, hS, rfl⟩
    apply Lp.ext
    have hscalar : (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 S) : M → ℝ)
        =ᵐ[μ] TensorRSField.scalar0 S.toCcTensor.toSection := by
      rw [tensorH1ScalarLpNoncompact_smooth]
      exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2)
    have hsa := hscalar.filter_mono (ae_mono (Measure.restrict_le_self (s := A)))
    filter_upwards [hQ (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 S)),
      hsa, ae_restrict_mem hA, Lp.coeFn_zero ℝ 2 (μ.restrict A)] with x hxQ hxS hxA hx0
    rw [hxQ, hxS, hx0]
    rcases hxA with hx | hx
    · exact hS.2 hx
    · by_contra hn
      exact hx (hS.1 hn)
  have hz := hzero u u.property
  have ha := hQ (tensorH1ScalarLpNoncompact g u)
  rw [hz] at ha
  exact ha.symm.trans (Lp.coeFn_zero ℝ 2 (μ.restrict A))
end DifferentialGeometry
