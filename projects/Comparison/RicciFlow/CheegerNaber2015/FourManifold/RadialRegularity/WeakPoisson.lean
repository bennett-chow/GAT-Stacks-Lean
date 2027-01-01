import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactLipschitzH1
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1WeakGradient
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.NoncompactSmoothPoisson
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Elliptic.LocalLipschitzDistribution
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Interior regularity for signed distributional Poisson equations with continuous
compactly supported intrinsic Lipschitz solutions. -/
noncomputable section
open Manifold Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry
open Integral.Measure Integral.L2 Integral.DivergenceTheorem Geometry.Operator Geometry.Connection
  Analysis.Parabolic.TensorSpectral Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On an open set where a continuous compact Lipschitz function solves Poisson's equation
distributionally, the original representative is smooth and satisfies the classical equation.
The ambient manifold may be incomplete. -/
theorem contMDiffOn_of_compact_lipschitz_distributional_poisson
    (g : SmoothRiemannianMetric I M) {u F : M → ℝ} {D : Set M} (hD : IsOpen D)
    {L : ℝ≥0} (hu : ∀ x y, edist (u x) (u y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport u) (hF : MemLp F 2 (riemannianVolumeMeasure I M g))
    (hs : ContMDiffOn I 𝓘(ℝ) ∞ F D)
    (hweak : ∀ f : compactlySupportedSmoothFunctions I M, tsupport (f.val : M → ℝ) ⊆ D →
      (∫ x, u x * laplacian (LeviCivita g) g f.val x ∂riemannianVolumeMeasure I M g) =
        ∫ x, F x * f.val x ∂riemannianVolumeMeasure I M g) :
    ContMDiffOn I 𝓘(ℝ) ∞ u D ∧ ∀ x ∈ D, laplacian (LeviCivita g) g u x = F x := by
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨z,hz⟩ := exists_tensorH1_of_compact_lipschitz (I := I) (L := L) g hu hc
  obtain ⟨W,hW,hWn,_⟩ := tensorH1_exists_weak_gradient_noncompact g z
  have hvar (f : compactlySupportedSmoothFunctions I M) (hf : tsupport (f.val : M → ℝ) ⊆ D) :
      (∫ x, g.inner x (W x) (gradFun g f.val x) ∂μ) = ∫ x, (-F) x * f.val x ∂μ := by
    have htest := hW.2 (gradG g f.val) (hasCompactSupport_grad_g g f.val f.property)
    calc
      _ = -(∫ x, (tensorH1ScalarLpNoncompact g z : M → ℝ) x *
        divergenceG g (gradG g f.val) x ∂μ) := htest
      _ = -(∫ x, u x * laplacian (LeviCivita g) g f.val x ∂μ) := by
        apply congrArg Neg.neg
        apply integral_congr_ae
        filter_upwards [hz] with x hx
        rw [hx,laplacian_levi_eq g f.val.contMDiff]
        rfl
      _ = _ := by rw [hweak f hf, ← integral_neg]; simp only [Pi.neg_apply,neg_mul]; rfl
  obtain ⟨v,hv,hvu,hΔ⟩ := hW.exists_smooth_poisson_representative (Lp.memLp _) hWn
    hF.neg hD hs.neg hvar
  have huc := intrinsic_lip_cont g hu
  have hvu' : EqOn v u D := μ.eqOn_open_of_ae_eq
    (ae_restrict_of_ae (hvu.trans hz)) hD hv.continuousOn huc.continuousOn
  refine ⟨hv.congr hvu'.symm, fun x hx => ?_⟩
  have he := hvu'.eventuallyEq_of_mem (hD.mem_nhds hx)
  have hvx := hv.contMDiffAt (hD.mem_nhds hx)
  rw [← laplacian_congr_of_eventuallyEq (LeviCivita g) g hvx
    (hvx.congr_of_eventuallyEq he.symm) he]
  simpa only [Pi.neg_apply, neg_neg] using hΔ x hx

end DifferentialGeometry
