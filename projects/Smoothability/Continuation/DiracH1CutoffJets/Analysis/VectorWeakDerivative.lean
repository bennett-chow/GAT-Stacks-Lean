import Continuation.DiracH2Faithfulness.Analysis.PartialClosability

/-! Closedness of actual vector-valued weak partial derivatives with nonzero
value and derivative limits. The interface uses the existing derivative-first
scalar predicate after every real continuous linear functional; no replacement
Sobolev or weak-derivative carrier is introduced. -/
noncomputable section
namespace IndexTheory.Index.VectorWeakDerivative
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
open HermitianSectionH1

/-- Strong L2 limits of a smooth vector-valued sequence and its actual partial
derivatives satisfy every scalar weak-partial identity. No finite-dimensional
or completeness assumption on the target is needed for this scalarized result. -/
theorem hasWeakPartialDeriv_of_smooth_tendsto_eLpNorm
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) {u : ℕ → EuclideanSpace ℝ (Fin d) → F}
    (hu : ∀ n, ContDiff ℝ 1 (u n))
    (huL2 : ∀ n, MemLp (u n) 2 (volume.restrict Ω))
    (hduL2 : ∀ n, MemLp
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1)) 2 (volume.restrict Ω))
    {U V : EuclideanSpace ℝ (Fin d) → F}
    (hU : MemLp U 2 (volume.restrict Ω)) (hV : MemLp V 2 (volume.restrict Ω))
    (huU : Tendsto (fun n => eLpNorm (fun x => u n x - U x) 2 (volume.restrict Ω))
      atTop (𝓝 0))
    (hduV : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1) - V x)
        2 (volume.restrict Ω)) atTop (𝓝 0)) :
    ∀ L : F →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (V x)) (fun x => L (U x)) Ω := by
  intro L
  have hd (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y => L (u n y)) x (EuclideanSpace.single i 1) =
        L (fderiv ℝ (u n) x (EuclideanSpace.single i 1)) := by
    have h := (L.hasFDerivAt.comp x
      ((hu n).differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
    exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
      T (EuclideanSpace.single i 1)) h
  apply DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_tendsto_eLpNorm
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) i
    (fun n => clm_memLp L (huL2 n))
    (fun n => clm_memLp L (hduL2 n)) (clm_memLp L hU) (clm_memLp L hV)
  · intro n
    simpa only [Function.comp_def, hd] using
      DeGiorgi.HasWeakPartialDeriv.of_contDiff (i := i) hΩ (L.contDiff.comp (hu n))
  · simpa only [Pi.sub_apply, map_sub] using clm_eLpNorm_tendsto_zero L
      (fun n => ((huL2 n).sub hU).aestronglyMeasurable) huU
  · simpa only [Pi.sub_apply, map_sub] using clm_eLpNorm_tendsto_zero L
      (fun n => ((hduL2 n).sub hV).aestronglyMeasurable) hduV

/-- Closedness on the actual ordinary restricted-volume L2 carriers. Both
limits are arbitrary L2 classes and the same smooth sequence supplies them. -/
theorem hasWeakPartialDeriv_of_smooth_tendsto_toLp
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) {u : ℕ → EuclideanSpace ℝ (Fin d) → F}
    (hu : ∀ n, ContDiff ℝ 1 (u n))
    (huL2 : ∀ n, MemLp (u n) 2 (volume.restrict Ω))
    (hduL2 : ∀ n, MemLp
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1)) 2 (volume.restrict Ω))
    {U V : Lp F 2 (volume.restrict Ω)}
    (huU : Tendsto (fun n => (huL2 n).toLp (u n)) atTop (𝓝 U))
    (hduV : Tendsto (fun n => (hduL2 n).toLp
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1))) atTop (𝓝 V)) :
    ∀ L : F →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (V x)) (fun x => L (U x)) Ω := by
  apply hasWeakPartialDeriv_of_smooth_tendsto_eLpNorm hΩ i hu huL2 hduL2
    (Lp.memLp U) (Lp.memLp V)
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u huL2 U (Lp.memLp U)).mp
    simpa only [Lp.toLp_coeFn] using huU
  · apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hduL2 V (Lp.memLp V)).mp
    simpa only [Lp.toLp_coeFn] using hduV

/-- Full-volume version for the original bounded chartL2 and arbitrary-cutoff
H1 derivative outputs. It preserves their ordinary Lp carriers verbatim. -/
theorem hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) {u : ℕ → EuclideanSpace ℝ (Fin d) → F}
    (hu : ∀ n, ContDiff ℝ 1 (u n))
    (huL2 : ∀ n, MemLp (u n) 2 volume)
    (hduL2 : ∀ n, MemLp
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1)) 2 volume)
    {U V : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (huU : Tendsto (fun n => (huL2 n).toLp (u n)) atTop (𝓝 U))
    (hduV : Tendsto (fun n => (hduL2 n).toLp
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1))) atTop (𝓝 V)) :
    ∀ L : F →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L (V x)) (fun x => L (U x)) Set.univ := by
  have huU' : Tendsto (fun n => eLpNorm (fun x => u n x - U x) 2 volume)
      atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u huL2 U (Lp.memLp U)).mp
    simpa only [Lp.toLp_coeFn] using huU
  have hduV' : Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single i 1) - V x) 2 volume)
      atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hduL2 V (Lp.memLp V)).mp
    simpa only [Lp.toLp_coeFn] using hduV
  exact hasWeakPartialDeriv_of_smooth_tendsto_eLpNorm (Ω := Set.univ) isOpen_univ i hu
    (by simpa only [Measure.restrict_univ] using huL2)
    (by simpa only [Measure.restrict_univ] using hduL2)
    (by simpa only [Measure.restrict_univ] using Lp.memLp U)
    (by simpa only [Measure.restrict_univ] using Lp.memLp V)
    (by simpa only [Measure.restrict_univ] using huU')
    (by simpa only [Measure.restrict_univ] using hduV')

end IndexTheory.Index.VectorWeakDerivative
