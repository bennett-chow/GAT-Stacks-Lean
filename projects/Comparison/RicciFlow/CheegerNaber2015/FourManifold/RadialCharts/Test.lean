import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.Volume
import RicciFlow.CheegerNaber2015.RegularConvergence.Transplant
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.ParameterFunctions
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Signed tests of the radial Laplacian written in one fixed Euclidean parameter ball. -/
noncomputable section
open Manifold Metric Set MeasureTheory Function
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Integral.Measure Geometry.Operator Geometry.Connection Tensor.Coordinates
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {p : M} {r : ℝ} {φ : OpenPartialHomeomorph (Coordinates n) M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Trace the ordinary second partial derivatives against the inverse metric in harmonic
parameters. The basis is the same one used for the inverse matrix. -/
def IsChart.parameterTestLaplacian (h : IsChart g p r φ) (u : Coordinates n → ℝ)
    (x : Coordinates n) : ℝ :=
  ∑ i : ModelIndex n, ∑ j : ModelIndex n,
    parameterScalar (h.inverseEntry i j) x * partialDeriv i (partialDeriv j u) x

theorem IsChart.laplacian_transplant (h : IsChart g p r φ)
    {u : Coordinates n → ℝ} (hu : ContDiff ℝ ∞ u) {z : Coordinates n} (hz : z ∈ ball 0 r) :
    laplacian (LeviCivita g) g (transplant φ r u) (φ z) = h.parameterTestLaplacian u z := by
  let P := transplant φ r u
  let w : coordinateBall n r := ⟨z,hz⟩
  have hPs : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ P (φ '' ball 0 r) := by
    apply (hu.contMDiff.comp_contMDiffOn h.smooth_inverse).congr
    exact fun x hx => indicator_of_mem hx _
  have he : (fun y : coordinateBall n r => P (φ y)) =
      fun y : coordinateBall n r => u (y : Coordinates n) :=
    funext fun y => h.transplant_comp u y.property
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun y : coordinateBall n r => u (y : Coordinates n)) :=
    hu.contMDiff.comp (contMDiff_subtype_val (U := coordinateBall n r))
  have heq : EqOn (parameterScalar (fun y : coordinateBall n r => u (y : Coordinates n)))
      u (ball 0 r) := fun y hy => parameterScalar_apply _ (⟨y,hy⟩ : coordinateBall n r)
  change laplacian (LeviCivita g) g P (φ w) = _
  rw [← h.laplacian_param hPs w, he, h.laplacian_eq_inverse_second_partials w hs]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [partialDeriv_eqOn (partialDeriv_eqOn heq j) i hz]
  exact congrArg (· * partialDeriv i (partialDeriv j u) z) (parameterScalar_apply _ w).symm

/-- Pull a weighted Laplacian test on the original manifold back to Euclidean coordinates.
The test is first extended by zero on the whole manifold, including across the image boundary. -/
theorem IsChart.integral_mul_laplacian_transplant [MeasurableSpace (Coordinates n)]
    [BorelSpace (Coordinates n)] (h : IsChart g p r φ)
    {u : Coordinates n → ℝ} (hu : ContDiff ℝ ∞ u) {K : Set (Coordinates n)}
    (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (hs : support u ⊆ K)
    {W : M → ℝ} (hW : Continuous W) :
    (∫ x, W x * laplacian (LeviCivita g) g (transplant φ r u) x
      ∂riemannianVolumeMeasure (𝓡 n) M g) =
      ∫ z in K, parameterVolumeDensity g φ z * (W (φ z) * h.parameterTestLaplacian u z) := by
  obtain ⟨hP,hT⟩ := h.transplant_smooth_compact hu hK hKr hs
  have hcont := contMDiff_laplacian_leviCivita g hP
  apply (h.integral_eq_parameterVolumeDensity (F := fun x => W x *
    laplacian (LeviCivita g) g (transplant φ r u) x) hK.measurableSet hKr
    (hW.mul hcont.continuous) ?_).trans
  · exact setIntegral_congr_fun hK.measurableSet fun z hz =>
      congrArg (fun a => parameterVolumeDensity g φ z * (W (φ z) * a))
        (h.laplacian_transplant hu (hKr hz))
  · intro x hx
    by_contra hgoal
    have hloc := notMem_tsupport_iff_eventuallyEq.mp (fun hx' => hgoal (hT hx'))
    have hzero := laplacian_congr_of_eventuallyEq (LeviCivita g) g (hP x)
      contMDiffAt_const hloc
    exact hx (by simp only [hzero,laplacian_const,mul_zero])

end DifferentialGeometry.HarmonicRadius
