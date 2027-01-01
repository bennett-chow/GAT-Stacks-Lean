import RicciFlow.CheegerNaber2015.FourManifold.RadialRegularity.WeakPoisson
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.CompactLipschitzProduct

/-! Interior smoothing for the constant Poisson equation on a smooth metric manifold,
without compactness or completeness of the ambient domain. -/
noncomputable section
open Manifold Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry
open Integral.Measure Integral.L2 Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A Lipschitz function with constant distributional Laplacian is itself smooth and has
that classical Laplacian. This version applies to the incomplete open radial chart. -/
theorem smooth_of_lipschitz_distributional_poisson (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} {L : ℝ≥0} (hu : ∀ x y, edist (u x) (u y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    {c : ℝ} (hweak : ∀ f : compactlySupportedSmoothFunctions I M,
      (∫ x, u x * laplacian (LeviCivita g) g f.val x ∂riemannianVolumeMeasure I M g) =
        c * ∫ x, f.val x ∂riemannianVolumeMeasure I M g) :
    ContMDiff I 𝓘(ℝ) ∞ u ∧ ∀ x, laplacian (LeviCivita g) g u x = c := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  suffices hp : ∀ x, ContMDiffAt I 𝓘(ℝ) ∞ u x ∧ laplacian (LeviCivita g) g u x = c from
    ⟨fun x => (hp x).1,fun x => (hp x).2⟩
  intro x
  obtain ⟨χ,hχ,hχc,hχone⟩ := Analysis.exists_bump_nhds (I := I) (isCompact_singleton (x := x))
  let D := interior {z | χ z = 1}
  have hx : x ∈ D := mem_interior_iff_mem_nhds.mpr
    (hχone.filter_mono (nhds_le_nhdsSet (mem_singleton x)))
  have h1 {z : M} (hz : z ∈ D) : χ z = 1 :=
    interior_subset (s := {y : M | χ y = 1}) hz
  obtain ⟨K,hK,hcomp⟩ := exists_intrinsic_lipschitz_compact_mul g hχ hχc hu
  let F z := χ z * c
  have hFs : ContMDiff I 𝓘(ℝ) ∞ F := hχ.mul contMDiff_const
  have hFc : HasCompactSupport F := hχc.mul_right
  have hFm : MemLp F 2 μ := hFs.continuous.memLp_of_hasCompactSupport hFc
  have hH := contMDiffOn_of_compact_lipschitz_distributional_poisson g (D := D) isOpen_interior
    hK hcomp hFm hFs.contMDiffOn (fun f hsup => ?_)
  · have hh := hH.1.contMDiffAt (isOpen_interior.mem_nhds hx)
    have he : u =ᶠ[𝓝 x] fun z => χ z * u z := by
      filter_upwards [isOpen_interior.mem_nhds hx] with z hz
      rw [h1 hz,one_mul]
    have hs := hh.congr_of_eventuallyEq he
    refine ⟨hs,?_⟩
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hs hh he,hH.2 x hx]
    simp only [F,h1 hx,one_mul]
  · calc
      _ = ∫ z, u z * laplacian (LeviCivita g) g f.val z ∂μ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        by_cases hz : z ∈ tsupport (f.val : M → ℝ)
        · simp only [h1 (hsup hz),one_mul]
        · have he := laplacian_congr_of_eventuallyEq (LeviCivita g) g (f.val.contMDiff z)
            contMDiffAt_const (notMem_tsupport_iff_eventuallyEq.mp hz)
          simp only [he,laplacian_const,mul_zero]
      _ = c * ∫ z, f.val z ∂μ := hweak f
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        apply Eventually.of_forall
        intro z
        by_cases hz : z ∈ tsupport (f.val : M → ℝ)
        · simp only [F,h1 (hsup hz),one_mul]
        · simp only [image_eq_zero_of_notMem_tsupport hz,mul_zero]

end DifferentialGeometry
