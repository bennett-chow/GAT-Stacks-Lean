/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianProfileVaryingLimit
import RicciFlow.Bamler.MetricFlow.Correspondence
import RicciFlow.Bamler.MetricFlow.GaussianReduction
import RicciFlow.Topology.MetricSpace.RealExtension
/-! # Exact Gaussian regularization for varying flow limits -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w z
variable {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
/-- Actual weak kernel limits across changing metric flows satisfy the exact
positive-parameter Gaussian law. Both limit carriers embed isometrically into
the original ambient slices. Actual terminal point approximations suffice; no
regularity of their selection maps is assumed. The terminal carrier may be pseudometric. -/
theorem restrictedGaussianLaw_of_varying_kernel_limits
    (C : Correspondence.{u, v} F A) (s t : A)
    (hs : ∀ n, (s : ℝ) ∈ C.times n) (ht : ∀ n, (t : ℝ) ∈ C.times n) (hst : s < t)
    {X : Type w} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : Type z} [PseudoMetricSpace Y] [MeasurableSpace Y]
    (i : X → C.Space s) (hi : Isometry i) (j : Y → C.Space t) (hj : Isometry j)
    (κ : Kernel Y X) [IsMarkovKernel κ]
    (ha : ∀ y, ∃ xn : ∀ n, (F n).Slice ⟨t, C.subset_domain n (ht n)⟩,
      Tendsto (fun n => C.embedding n ⟨t, ht n⟩ (xn n)) atTop (𝓝 (j y)) ∧
      Tendsto (fun n => ((F n).kernelProbability
        ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst.le (xn n)).map
          (C.embedding n ⟨s, hs n⟩)) atTop (𝓝 ((κ y).toProbabilityMeasure.map i)))
    (τ : ℝ≥0) (hτ : 0 < τ) (φ : X → ℝ)
    (hφ : LipschitzWith (NNReal.sqrt τ)⁻¹ φ) :
    ∃ g : Y → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - s) + τ))⁻¹ g ∧
      ∀ y, (∫ x, gaussianProfile (φ x) ∂κ y) = gaussianProfile (g y) := by
  obtain ⟨ψ, hψ, hψi⟩ := hφ.exists_extension_along_isometry i hi
  have hex (n : ℕ) := (F n).restrictedGaussianLaw
    ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst τ hτ
    (ψ ∘ C.embedding n ⟨s, hs n⟩)
    (by simpa only [mul_one] using
      hψ.comp (C.isometry_embedding n ⟨s, hs n⟩).lipschitzWith)
  choose gn hg hgeq using hex
  choose xn hxn hrow using ha
  let u : BoundedContinuousFunction (C.Space s) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun z => gaussianProfile (ψ z),
      continuous_gaussianProfile.comp hψ.continuous⟩ 1 (fun x y => by
        change dist (gaussianProfile (ψ x)) (gaussianProfile (ψ y)) ≤ 1
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(gaussianProfile_mem_Ioo (ψ x)).1,
          (gaussianProfile_mem_Ioo (ψ x)).2, (gaussianProfile_mem_Ioo (ψ y)).1,
          (gaussianProfile_mem_Ioo (ψ y)).2])
  have hD (x y : Y) : Tendsto (fun n => dist (xn x n) (xn y n)) atTop (𝓝 (dist x y)) := by
    have hd := (hxn x).dist (hxn y)
    rw [hj.dist_eq] at hd
    exact hd.congr (fun n => (C.isometry_embedding n ⟨t, ht n⟩).dist_eq _ _)
  have hprof (y : Y) : Tendsto (fun n => gaussianProfile (gn n (xn y n))) atTop
      (𝓝 (∫ x, gaussianProfile (φ x) ∂κ y)) := by
    have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hrow y) u
    have he (n : ℕ) : (∫ z, u z ∂(((F n).kernelProbability
        ⟨s, C.subset_domain n (hs n)⟩ ⟨t, C.subset_domain n (ht n)⟩ hst.le (xn y n)).map
          (C.embedding n ⟨s, hs n⟩) : Measure _)) = gaussianProfile (gn n (xn y n)) := by
      have hm := integral_map_of_stronglyMeasurable
        (C.measurable_embedding n ⟨s, hs n⟩) u.continuous.stronglyMeasurable
        (μ := ((F n).kernelProbability ⟨s, C.subset_domain n (hs n)⟩
          ⟨t, C.subset_domain n (ht n)⟩ hst.le (xn y n) : Measure _))
      exact hm.trans (hgeq n (xn y n))
    have htarg : (∫ z, u z ∂((κ y).toProbabilityMeasure.map i : Measure _)) =
        ∫ x, gaussianProfile (φ x) ∂κ y := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map_of_stronglyMeasurable hi.continuous.measurable u.continuous.stronglyMeasurable]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => congrArg gaussianProfile (hψi x))
    rw [htarg] at hh
    exact hh.congr he
  exact exists_lipschitz_gaussianProfile_limit_of_distance_limit
    (fun n y => xn y n) hD tendsto_const_nhds hg
    (fun y => integral_gaussianProfile_mem_Ioo (κ y) hφ.continuous.measurable) hprof
end Bamler.MetricFlow.Correspondence
