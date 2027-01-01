/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianParametricArea
import RicciFlow.Analysis.Integration.Measure.EuclideanSlice

/-! # Actual smooth scalar-chart slice parametrizations -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Integration.Measure


section
variable {n k : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Every slice of the actual smooth parametrization is smooth on its actual domain. -/
theorem contMDiffOn_sliceParametrization
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ ψ U) (s : ℝ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞
      (fun z => ψ (euclideanSlice s z)) (sliceDomain U s) := by
  exact hψ.comp (contDiff_euclideanSlice s).contMDiff.contMDiffOn (fun _ hz => hz)

omit [IsManifold I ∞ M] in
/-- The actual differential of a slice is the full differential composed with
the fixed-level linear inclusion. -/
theorem mfderiv_sliceParametrization
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ ψ U)
    (s : ℝ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ sliceDomain U s) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun z => ψ (euclideanSlice s z)) z =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ (euclideanSlice s z)).comp
        (euclideanSliceLinear n) := by
  have hp := (hψ _ hz).contMDiffAt (U.isOpen.mem_nhds hz)
  have hc := mfderiv_comp z (hp.mdifferentiableAt (by simp))
    ((contDiff_euclideanSlice s).contMDiff.mdifferentiable (by simp) z)
  rw [mfderiv_eq_fderiv, (hasFDerivAt_euclideanSlice s z).fderiv] at hc
  exact hc

/-- An embedded parametrization restricts to an embedded fixed-level slice. -/
theorem isEmbedding_sliceParametrization
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hemb : Topology.IsEmbedding (fun y : U => ψ y)) (s : ℝ) :
    Topology.IsEmbedding (fun z : sliceDomain U s => ψ (euclideanSlice s z)) := by
  let j : sliceDomain U s → U := fun z => ⟨euclideanSlice s z, z.property⟩
  have hj : Topology.IsEmbedding j := by
    apply (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp
    exact (isEmbedding_euclideanSlice s).comp Topology.IsEmbedding.subtypeVal
  exact hemb.comp hj

omit [IsManifold I ∞ M] in
/-- Injectivity of the actual full differential supplies injectivity on every slice. -/
theorem mfderiv_sliceParametrization_injective
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ ψ U)
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y))
    (s : ℝ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ sliceDomain U s) :
    Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun z => ψ (euclideanSlice s z)) z) := by
  rw [mfderiv_sliceParametrization U hψ s hz]
  exact (himm _ hz).comp (euclideanSliceLinear_injective n)

/-- The actual slice density is the tangential minor of the same full derivative. -/
theorem immersionDensity_sliceParametrization
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ ψ U)
    (s : ℝ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ sliceDomain U s) :
    immersionDensity g (fun z => ψ (euclideanSlice s z)) z =
      Real.sqrt (Matrix.of fun i j : Fin n => g.inner (ψ (euclideanSlice s z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ (euclideanSlice s z)
          (EuclideanSpace.single i.succ 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ (euclideanSlice s z)
          (EuclideanSpace.single j.succ 1))).det := by
  unfold immersionDensity
  rw [mfderiv_sliceParametrization U hψ s hz]
  congr 2
  ext i j
  change g.inner _
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ (euclideanSlice s z)
      (euclideanSliceLinear n (EuclideanSpace.single i 1)))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ (euclideanSlice s z)
      (euclideanSliceLinear n (EuclideanSpace.single j 1))) = _
  rw [euclideanSliceLinear_single, euclideanSliceLinear_single]
  rfl

omit [TopologicalSpace M] in
/-- Adapted coordinate slices have exactly the actual level-set image. -/
theorem image_sliceParametrization_eq_level
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (ψ : EuclideanSpace ℝ (Fin (n + 1)) → M) (f : M → ℝ)
    (hcoord : ∀ y ∈ U, f (ψ y) = y 0) (s : ℝ) :
    (fun z => ψ (euclideanSlice s z)) '' (sliceDomain U s : Set _) =
      (ψ '' (U : Set _)) ∩ {x | f x = s} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨euclideanSlice s z, hz, rfl⟩, ?_⟩
    exact (hcoord _ hz).trans (by rfl)
  · rintro ⟨⟨y, hy, rfl⟩, hfs⟩
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => y i.succ)
    have he : euclideanSlice s z = y := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hfs.symm.trans (hcoord y hy)
      · rfl
    refine ⟨z, ?_, ?_⟩
    · change euclideanSlice s z ∈ U
      rwa [he]
    · exact congrArg ψ he

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (d : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
private local instance (d : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩

/-- The actual adapted level-set area integral is the actual tangential Gram
integral on its slice domain. Infinite area and arbitrary nonnegative weights
are retained. -/
theorem lintegral_level_eq_sliceDensity [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ ψ U)
    (hemb : Topology.IsEmbedding (fun y : U => ψ y))
    (himm : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ y))
    (f : M → ℝ) (hcoord : ∀ y ∈ U, f (ψ y) = y 0) (s : ℝ) (w : M → ℝ≥0∞) :
    ∫⁻ x in (ψ '' (U : Set _)) ∩ {x | f x = s}, w x
      ∂riemannianHausdorffMeasure g n =
    ∫⁻ z in sliceDomain U s,
      ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin n =>
        g.inner (ψ (euclideanSlice s z))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ (euclideanSlice s z)
            (EuclideanSpace.single i.succ 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ψ (euclideanSlice s z)
            (EuclideanSpace.single j.succ 1))).det) * w (ψ (euclideanSlice s z)) := by
  rw [← image_sliceParametrization_eq_level U ψ f hcoord s,
    lintegral_hausdorff_image_eq_immersionDensity g (sliceDomain U s) _
      (contMDiffOn_sliceParametrization U hψ s) (isEmbedding_sliceParametrization U hemb s)
      (fun z hz => mfderiv_sliceParametrization_injective U hψ himm s hz)]
  apply setLIntegral_congr_fun (sliceDomain U s).isOpen.measurableSet
  intro z hz
  exact congrArg (fun r => ENNReal.ofReal r * w (ψ (euclideanSlice s z)))
    (immersionDensity_sliceParametrization g U hψ s hz)

end

end RicciFlow.Analysis.Manifold.Coarea
