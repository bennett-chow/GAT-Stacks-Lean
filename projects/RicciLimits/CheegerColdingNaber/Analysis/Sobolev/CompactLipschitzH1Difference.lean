/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.CompactLipschitzStrongH1
import CheegerColdingNaber.Analysis.Sobolev.LipschitzWeakGradient
import CheegerColdingNaber.Analysis.Sobolev.WeakGradientUniqueness
import CheegerColdingNaber.Analysis.Sobolev.CompactLipschitzH1
import CheegerColdingNaber.Analysis.Sobolev.TensorH1WeakEnergy

/-! Canonical H1 differences realize actual compact Lipschitz gradient differences. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Operator Geometry.Riemannian Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical derivative norm of two compact Lipschitz H1 representatives
is the integral of their actual squared metric-gradient difference. -/
theorem tensorH1_compact_lipschitz_sub_energy
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {L K : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hh : ∀ x y, edist (h x) (h y) ≤ (K : ℝ≥0∞) * riemannianEDistOf g x y)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h)
    (v w : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    (hw : (tensorH1ScalarLpNoncompact g w : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] h) :
    ‖tensorCovGradL2Compl g 0 0 (v - w)‖ ^ 2 =
      ∫ x, g.inner x (gradFun g f x - gradFun g h x)
        (gradFun g f x - gradFun g h x) ∂riemannianVolumeMeasure I M g := by
  have hsub : ∀ x y, edist (f x - h x) (f y - h y) ≤
      ((L + K : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g x y := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
    let : RegularSpace M := inferInstance
    let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
    exact (show LipschitzWith L f from hf).sub (show LipschitzWith K h from hh)
  have hrep : (tensorH1ScalarLpNoncompact g (v - w) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] (fun x => f x - h x) := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (tensorH1ScalarLpNoncompact g v)
      (tensorH1ScalarLpNoncompact g w), hv, hw] with x hx hy hz
    simp only [hx, Pi.sub_apply, hy, hz]
  rw [tensorH1_compact_lipschitz_self_energy g hsub (hfc.sub hhc) (v - w) hrep]
  apply integral_congr_ae
  filter_upwards [ae_mdiff_of_lip g hf, ae_mdiff_of_lip g hh] with x hx hy
  rw [normGradSqFun_def, Geometry.Connection.gradFun_sub g hx hy]
end DifferentialGeometry
