/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMixedModeConjugateComparison

/-! # Mixed Gaussian comparison at the actual closed terminal pole -/
noncomputable section
open Set Function MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At the pole the actual row is a Dirac mass. Testing its earlier kernel
against a horizontal caloric function times a cosine gives the one-dimensional
Gaussian mode, up to the integrated unit-height and orthogonality defects. -/
theorem closedLine_mixed_gaussian_comparison_at_terminal_pole
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s T : ℝ} (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (p : M)
    (u w : ℝ → M → ℝ) (B k θ : ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (Icc s T ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry w) (Icc s T ×ˢ univ))
    (heatU : ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian g t (u t) x) t)
    (heatW : ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => w r x) (sliceLaplacian g t (w t) x) t)
    (cap : ∀ t ∈ Ioo s T, ∀ x, |u t x| ≤ B) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let D (t : ℝ) (x : M) := (g t).inner x (gradientFun (g t) (w t) x) (gradientFun (g t) (w t) x)
    let P (t : ℝ) (x : M) := (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (w t) x)
    |u T p * (∫ z, Real.cos (k*z-θ) ∂ProbabilityTheory.gaussianReal (w T p)
      (2 * Real.toNNReal (T-s))) -
      ∫ x, u s x * Real.cos (k * w s x - θ) ∂ν s| ≤
      ∫ t in s..T, ∫ x, B * k ^ 2 * |D t x - 1| + 2 * |k| * |P t x| ∂ν t := by
  intro ν D P
  let err (t : ℝ) (x : M) := B * k ^ 2 * |D t x - 1| + 2 * |k| * |P t x|
  let J (t : ℝ) := ∫ x, err t x ∂ν t
  let v (t : ℝ) (x : M) := u t x * closedLineHeatMode s k θ t (w t x)
  let seed := ∫ x, u s x * Real.cos (k*w s x-θ) ∂ν s
  let Z (t : ℝ) := |(∫ x, v t x ∂ν t) - seed|
  have sv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) (Icc s T ×ˢ univ) :=
    hu.mul (((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul
      (contMDiff_fst.sub contMDiff_const))).contMDiffOn).mul
      (Real.contDiff_cos.contMDiff.comp_contMDiffOn ((contMDiffOn_const.mul hw).sub
        contMDiffOn_const)))
  have times : Icc s T ⊆ Icc a T := Icc_subset_Icc has le_rfl
  have move {l : ℝ → M → ℝ} (h : ContinuousOn (uncurry l) (Icc s T ×ˢ univ)) :
      ContinuousOn (fun r => ∫ x, l r x ∂ν r) (Icc s T) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hsT) hTb p times l h
  have metric := hg.contMDiffOn.mono (prod_mono (Icc_subset_Icc has hTb) Subset.rfl)
  have cD := (gradient_pairing_contMDiffOn_family g metric w w hw hw).continuousOn
  have cP := (gradient_pairing_contMDiffOn_family g metric u w hu hw).continuousOn
  have cE : ContinuousOn (uncurry err) (Icc s T ×ˢ univ) :=
    (continuousOn_const.mul (cD.sub continuousOn_const).abs).add (continuousOn_const.mul cP.abs)
  have cJ : ContinuousOn J (Icc s T) := move cE
  have cZ : ContinuousOn Z (Icc s T) := ((move sv.continuousOn).sub continuousOn_const).abs
  obtain ⟨q, hq⟩ := exists_between hsT
  have hB : 0 ≤ B := (abs_nonneg _).trans (cap q hq p)
  have pos (r : ℝ) : 0 ≤ J r := integral_nonneg fun x => by dsimp [err]; positivity
  have est (d : ℝ) (hd : d ∈ Ioo s T) : Z d ≤ ∫ r in s..T, J r := by
    have sub : Icc s d ×ˢ (univ : Set M) ⊆ Icc s T ×ˢ univ :=
      prod_mono (Icc_subset_Icc le_rfl hd.2.le) Subset.rfl
    have inc : Ioo s d ⊆ Ioo s T := Ioo_subset_Ioo le_rfl hd.2.le
    have bound := closedLine_mixed_fourier_comparison_on_original_kernel hK hg has hd.1.le hd.2
      hTb p u w B k θ (hu.mono sub) (hw.mono sub) (fun t ht => heatU t (inc ht))
      (fun t ht => heatW t (inc ht)) (fun t ht => cap t (inc ht))
    apply bound.trans
    exact intervalIntegral.integral_mono_interval le_rfl hd.1.le hd.2.le
      (.of_forall pos) (cJ.intervalIntegrable_of_Icc hsT.le)
  have endpt : T ∈ closure (Ioo s T) := by rw [closure_Ioo hsT.ne]; exact right_mem_Icc.mpr hsT.le
  have atT : Z T ≤ ∫ r in s..T, J r := ContinuousWithinAt.closure_le endpt
    ((cZ T (right_mem_Icc.mpr hsT.le)).mono Ioo_subset_Icc_self) continuousWithinAt_const est
  simpa only [Z, v, ν, conjugateKernelMeasure_self, integral_dirac,
    closedLineHeatMode_eq_gaussian hsT.le] using atT

end RicciFlow.VolumeDichotomy
