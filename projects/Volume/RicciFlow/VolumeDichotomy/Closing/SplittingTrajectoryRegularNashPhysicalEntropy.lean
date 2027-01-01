/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashActualGaussian
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashGaussianEntropy

/-! # Entropy under the actual physical normalization -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

/-- The same normalization cancels the physical Jacobian for arbitrary
scalar transforms, retaining genuine integrability as well as the integral. -/
theorem linear_normalized_transform_integral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [Measure.IsAddHaarMeasure μ] (L : V ≃L[ℝ] V) (J : ℝ)
    (hJac : J * |(L : V →L[ℝ] V).det| = 1) (g : V → ℝ) (f : ℝ → ℝ) :
    (Integrable (fun x => f (g x) * J) μ ↔ Integrable (fun x => f (g (L x))) μ) ∧
    (∫ x, f (g x) * J ∂μ) = ∫ x, f (g (L x)) ∂μ := by
  have hscale (x : V) : |(L : V →L[ℝ] V).det| * (f (g (L x)) * J) = f (g (L x)) := by
    calc
      _ = f (g (L x)) * (J * |(L : V →L[ℝ] V).det|) := by ring
      _ = _ := by rw [hJac,mul_one]
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ
    (f := (L : V → V)) (f' := fun _ => (L : V →L[ℝ] V))
    MeasurableSet.univ (fun x _ => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn (fun x => f (g x) * J)
  have hv := integral_image_eq_integral_abs_det_fderiv_smul μ
    (f := (L : V → V)) (f' := fun _ => (L : V →L[ℝ] V))
    MeasurableSet.univ (fun x _ => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn (fun x => f (g x) * J)
  have himage : L '' (univ : Set V) = univ := by
    rw [Set.image_univ]
    exact Set.range_eq_univ.mpr L.surjective
  rw [himage] at hi hv
  simpa only [integrableOn_univ,Measure.restrict_univ,smul_eq_mul,hscale] using And.intro hi hv

universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The actual age-one limit has the correct entropy mean against its
physical coordinate volume, with no Jacobian term inserted in the potential. -/
theorem RegularNativeKernelBlowupLimit.physical_entropy_one
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    [Nontrivial φ.Coord] (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0)) :
    let J := Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det
    let a := (Module.finrank ℝ φ.Coord : ℝ) / 2 * Real.log (4 * Real.pi)
    Integrable (fun x => ((-Real.log (B.kernelLimit 1 x) - a) * B.kernelLimit 1 x) * J) ∧
    (∫ x, ((-Real.log (B.kernelLimit 1 x) - a) * B.kernelLimit 1 x) * J) =
      (Module.finrank ℝ φ.Coord : ℝ) / 2 := by
  intro J a
  let L := regularNativeGaussianNormalization φ p t
  have hJac : J * |(L : φ.Coord →L[ℝ] φ.Coord).det| = 1 :=
    constant_metric_density_mul_normalization_jacobian _ (regularNativeGramMatrix_posDef φ p t)
  have hchange := linear_normalized_transform_integral volume L J hJac (B.kernelLimit 1)
    (fun z => (-Real.log z - a) * z)
  have hg (x : φ.Coord) : B.kernelLimit 1 (L x) = heatKernel 1 x :=
    B.normalized_eq_gaussian hI hIl hH hai hc hd hct htd hr hlim zero_lt_one x
  have hm := regularNash_heatKernel_one_entropy (V := φ.Coord)
  have hi : Integrable (fun x => (-Real.log (B.kernelLimit 1 (L x)) - a) *
      B.kernelLimit 1 (L x)) := by simpa only [hg,a] using hm.1
  refine ⟨hchange.1.mpr hi,?_⟩
  rw [hchange.2]
  simpa only [hg,a] using hm.2

end RicciFlow.VolumeDichotomy.Closing
