/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashPhysicalEntropy
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeCompactTransform
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # An actual retained compact entropy core -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean DifferentialGeometry.Integral.Measure
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

/-- The normalized Gaussian also gives the genuine unshifted physical mass. -/
theorem linear_normalized_gaussian_mass
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (L : V ≃L[ℝ] V) (J : ℝ) (hJac : J * |(L : V →L[ℝ] V).det| = 1)
    (g : V → ℝ) (hg : ∀ x, g (L x) = heatKernel 1 x) :
    Integrable (fun x => g x * J) ∧ (∫ x, g x * J) = 1 := by
  have h := linear_normalized_transform_integral volume L J hJac g id
  have hi : Integrable (fun x => id (g (L x))) := by
    simpa only [id_eq,hg] using heatKernel_int (V := V) zero_lt_one
  refine ⟨h.1.mpr hi,?_⟩
  calc
    _ = ∫ x, g (L x) := by simpa only [id_eq] using h.2
    _ = 1 := by simpa only [hg] using integral_heatKernel (V := V) zero_lt_one

universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The actual evolving coordinate Jacobian, outside the heat-potential log. -/
def regularNativePhysicalJacobian
    (φ : F.RegularChart) (p : φ.Carrier) (t : φ.times) (r : ℝ≥0)
    (σ : ℝ) (x : φ.Coord) : ℝ :=
  chartDensityOnE (φ.metric ((t : ℝ) - (r : ℝ) ^ 2 * σ)) p
    ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
      (regularNativeCoordinateCenter φ p + (r : ℝ) • x))

/-- Choose one genuine compact coordinate core, then a tail of the actual
retained blowups whose shifted entropy core is arbitrarily close from below
to the full Gaussian entropy plus its physical probability mass. -/
theorem RegularNativeKernelBlowupLimit.exists_shifted_compact_entropy_core
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    [Nontrivial φ.Coord] (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let a := (Module.finrank ℝ φ.Coord : ℝ) / 2 * Real.log (4 * Real.pi)
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n in atTop,
      (Module.finrank ℝ φ.Coord : ℝ) / 2 + C - ε <
        ∫ x in Metric.closedBall (0 : φ.Coord) R,
          ((-Real.log (regularNativeKernelBlowup φ p t (r (B.subsequence n)) 1 x) - a + C) *
            regularNativeKernelBlowup φ p t (r (B.subsequence n)) 1 x) *
            regularNativePhysicalJacobian φ p t (r (B.subsequence n)) 1 x := by
  intro a
  let L := regularNativeGaussianNormalization φ p t
  let J := Real.sqrt (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p).det
  let f : ℝ → ℝ := fun z => (-Real.log z - a + C) * z
  let ρ : φ.Coord → ℝ := fun x => f (B.kernelLimit 1 x) * J
  have hJac : J * |(L : φ.Coord →L[ℝ] φ.Coord).det| = 1 :=
    constant_metric_density_mul_normalization_jacobian _ (regularNativeGramMatrix_posDef φ p t)
  have hg (x : φ.Coord) : B.kernelLimit 1 (L x) = heatKernel 1 x :=
    B.normalized_eq_gaussian hI hIl hH hai hc hd hct htd hr hlim zero_lt_one x
  have hm := linear_normalized_gaussian_mass L J hJac (B.kernelLimit 1) hg
  have he := B.physical_entropy_one hI hIl hH hai hc hd hct htd hr hlim
  change Integrable (fun x => ((-Real.log (B.kernelLimit 1 x) - a) * B.kernelLimit 1 x) * J) ∧
    (∫ x, ((-Real.log (B.kernelLimit 1 x) - a) * B.kernelLimit 1 x) * J) =
      (Module.finrank ℝ φ.Coord : ℝ) / 2 at he
  have hρ (x : φ.Coord) : ρ x =
      ((-Real.log (B.kernelLimit 1 x) - a) * B.kernelLimit 1 x) * J +
        C * (B.kernelLimit 1 x * J) := by dsimp only [ρ,f]; ring
  have hi : Integrable ρ := by
    exact (he.1.add (hm.1.const_mul C)).congr (ae_of_all _ (fun x => (hρ x).symm))
  have hmass : (∫ x, ρ x) = (Module.finrank ℝ φ.Coord : ℝ) / 2 + C := by
    simp_rw [hρ]
    rw [integral_add he.1 (hm.1.const_mul C),integral_const_mul,he.2,hm.2,mul_one]
  have hR := tendsto_setIntegral_of_monotone
    (μ := (volume : Measure φ.Coord)) (f := ρ)
    (s := fun n : ℕ => Metric.closedBall 0 (n : ℝ))
    (fun _ => Metric.isClosed_closedBall.measurableSet)
    (fun i j hij => Metric.closedBall_subset_closedBall (by exact_mod_cast hij)) hi.integrableOn
  simp only [Metric.iUnion_closedBall_nat,Measure.restrict_univ,hmass] at hR
  obtain ⟨R,hR⟩ := (hR.eventually (eventually_gt_nhds
    (by linarith : (Module.finrank ℝ φ.Coord : ℝ) / 2 + C - ε / 2 <
      (Module.finrank ℝ φ.Coord : ℝ) / 2 + C))).exists
  have hf : Continuous f := by
    convert continuous_regularNash_entropy_transform (a - C) using 1
    ext z
    change (-Real.log z - a + C) * z = (-Real.log z - (a - C)) * z
    ring
  have hcpt := B.compact_weighted_transform_tendsto hI hIl hc hd hct htd hr hlim
    f hf zero_lt_one (R : ℝ)
  change Tendsto
    (fun n => ∫ x in Metric.closedBall (0 : φ.Coord) (R : ℝ),
      f (regularNativeKernelBlowup φ p t (r (B.subsequence n)) 1 x) *
        regularNativePhysicalJacobian φ p t (r (B.subsequence n)) 1 x)
    atTop (𝓝 (∫ x in Metric.closedBall (0 : φ.Coord) (R : ℝ), ρ x)) at hcpt
  refine ⟨R,by positivity,?_⟩
  filter_upwards [hcpt.eventually (eventually_gt_nhds
    (sub_lt_self _ (half_pos hε)))] with n hn
  change (Module.finrank ℝ φ.Coord : ℝ) / 2 + C - ε <
    ∫ x in Metric.closedBall (0 : φ.Coord) (R : ℝ),
      f (regularNativeKernelBlowup φ p t (r (B.subsequence n)) 1 x) *
        regularNativePhysicalJacobian φ p t (r (B.subsequence n)) 1 x
  linarith

end RicciFlow.VolumeDichotomy.Closing
