/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569DilationPotentialLocalProof
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow
import RicciFlow.Geometry.Measure.ComapWithDensityLocal
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # Theorem 15.69, kernel children (K-cont) and (K-rep) (J773)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (l.5582,
`dν_{x₀} = (4πτ)^{-n/2} e^{-f} dg`); Bamler II Theorem 9.12(f).

Two children of `thm1569DilationPotentialLocal_of_children`
(`Thm1569DilationPotentialLocalProof.lean`) are proved here:

* (K-cont) `thm1569NegKernelSliceContinuous : Thm1569NegKernelSliceContinuousStatement E n Δ`,
  from the generic `continuous_sliceManifold_regularPartHeatKernel`: near `z = ι_c(a)` the slice
  manifold is the open image of `ι_c`, and `K(x;·) ∘ ι_c` is the continuous kernel density of `c`
  (`regularPartHeatKernel_toSpaceTime_eq`, `continuous_kernelDensity`).
* (K-rep) `thm1569NegKernelSliceRep : Thm1569NegKernelSliceRepStatement E n Δ`, from the generic
  `comap_toSlice_kernel_eq_withDensity`: `toSlice^* ν_{x;t} = K(x;·) dg_t` on `ℛ_t ∩ {dim = n}`
  (chartwise by Theorem 9.12(f), `comap_kernel_eq_withDensity_regularPartHeatKernel`, and the
  volume of the open chart image `ι_c(M')` as the push-forward of `dg'_t`,
  `riemannianVolumeMeasure_image_eq_of_injective_local_isometry`; glued over the Lindelöf
  `ℛ_t`). Then `ν_t|ℛ_t = toSlice_*(toSlice^* ν_t)` (`toSlice` is a measurable embedding with
  range `ℛ_t`, `thm1569_exists_sliceManifold_toSlice`), and `ν_t = ν_{x₀;t}` from the singleton
  slice at `0` (`probability_eq_kernel_of_subsingleton`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Generic: the heat kernel on a slice manifold -/

/-- **`K(x;·)` is continuous on the slice manifold `ℛ_t ∩ {dim = n}`** for `t < 𝔱(x)`, on a
left-open order-connected time set. -/
theorem continuous_sliceManifold_regularPartHeatKernel {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x : F.SpaceTime) {t : ℝ} {n : ℕ}
    (htx : t < x.time) :
    Continuous fun z : SliceManifold F t n =>
      F.regularPartHeatKernel x ((z : F.regularPart) : F.SpaceTime) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨c, ⟨hct, hcn⟩, a, rfl⟩ := z.exists_eq_toSliceManifold
  refine (c.isOpenEmbedding_toSliceManifold hct hcn).continuousAt_iff.1 ?_
  have hfun : (fun w : SliceManifold F t n =>
      F.regularPartHeatKernel x ((w : F.regularPart) : F.SpaceTime)) ∘
        c.toSliceManifold hct hcn = c.kernelDensity x t :=
    funext fun p => regularPartHeatKernel_toSpaceTime_eq hI hIl c x hct htx p
  rw [hfun]
  exact (c.continuous_kernelDensity x (c.mem_kernelTimes_of_mem_nhdsWithin hI hct.2
    (c.times_subset hct.1) x.time.2 htx)).continuousAt

/-- **Theorem 9.12(f) on the slice manifold**: `toSlice^* ν_{x;t} = K(x;·) dg_t` on
`ℛ_t ∩ {dim = n}` for `t < 𝔱(x)`, on a left-open order-connected time set. -/
theorem comap_toSlice_kernel_eq_withDensity {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (x : F.SpaceTime) {t : ℝ} {n : ℕ}
    (ht : t ∈ I) (htx : t < x.time) [SigmaCompactSpace (SliceManifold F t n)] :
    Measure.comap (SliceManifold.toSlice ht) (F.kernel ⟨t, ht⟩ x.time htx.le x.point) =
      (riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n)
        (SliceManifold.metric F t n)).withDensity fun z =>
          ENNReal.ofReal (F.regularPartHeatKernel x ((z : F.regularPart) : F.SpaceTime)) := by
  have : BorelSpace (SliceManifold F t n) := borelSpace_borelOf _
  set ν := F.kernel ⟨t, ht⟩ x.time htx.le x.point with hνdef
  set vol := riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n)
    (SliceManifold.metric F t n) with hvol
  set k : SliceManifold F t n → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (F.regularPartHeatKernel x ((z : F.regularPart) : F.SpaceTime)) with hk
  have hτ : MeasurableEmbedding (SliceManifold.toSlice (F := F) (n := n) ht) :=
    measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
      (SliceManifold.continuous_toSlice ht) (SliceManifold.injective_toSlice ht)
  refine Geometry.Measure.eq_of_forall_mem_nhds_restrict_eq fun z => ?_
  obtain ⟨c, ⟨hct, hcn⟩, a, rfl⟩ := z.exists_eq_toSliceManifold
  have : BorelSpace c.Carrier := borelSpace_borelOf _
  set T := c.toSliceManifold hct hcn with hTdef
  have hT : MeasurableEmbedding T :=
    (c.isOpenEmbedding_toSliceManifold hct hcn).measurableEmbedding
  have hWo : IsOpen (range T) := c.isOpen_range_toSliceManifold hct hcn
  refine ⟨range T, hWo.mem_nhds (mem_range_self a), ?_⟩
  -- the chart volume pushes forward to the volume of the open chart image
  have hmap : Measure.map T (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t)) =
      vol.restrict (range T) := by
    ext A hA
    rw [hT.map_apply, Measure.restrict_apply hA,
      Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry _ _ _
        (c.isLocalDiffeomorph_toSliceManifold hct hcn) (c.injective_toSliceManifold hct hcn)
        (fun a v w => (c.inner_sliceMetric_toSliceManifold hct hcn a v w).symm)
        (hT.measurable hA),
      image_preimage_eq_inter_range]
  -- Theorem 9.12(f) in the chart `c`
  have hden := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl c x hct htx
  ext A hA
  set B := T ⁻¹' A with hB
  have hBm : MeasurableSet B := hT.measurable hA
  have hAW : A ∩ range T = T '' B := by
    rw [hB, image_preimage_eq_inter_range]
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hAW, hτ.comap_apply,
    image_image, withDensity_apply _ (hT.measurableSet_image.2 hBm)]
  have hslice : (fun b => SliceManifold.toSlice ht (T b)) = c.slice ⟨t, hct.1⟩ := rfl
  rw [hslice, RegularChart.measure_image_slice_of_sigmaCompact hct.1 (ν := ν) hden hBm]
  have hsub : T '' B ⊆ range T := image_subset_range _ _
  rw [← Measure.restrict_restrict_of_subset hsub, ← hmap, hT.restrict_map, hT.lintegral_map,
    preimage_image_eq _ (c.injective_toSliceManifold hct hcn)]
  rfl

/-! ## The two children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(K-cont) `Thm1569NegKernelSliceContinuousStatement`**: `K(x₀;·)` is continuous on `ℛ_t`
(`continuous_sliceManifold_regularPartHeatKernel`). -/
theorem thm1569NegKernelSliceContinuous {n Δ : ℕ} :
    Thm1569NegKernelSliceContinuousStatement.{u} E n Δ := by
  intro _ _ _ _ Y Z _ φ R C hZ _ x₀ hx₀ W _ _ _ _ _ t ht
  have hR : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by
    rw [hR]
    exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ r ∈ R.times, r < t := by
    intro t ht
    rw [hR] at ht ⊢
    exact ⟨t - 1, show t - 1 ≤ 0 by linarith [show t ≤ 0 from ht], by linarith⟩
  exact continuous_sliceManifold_regularPartHeatKernel hIo hIl x₀ (by rw [hx₀]; exact ht)

variable (E) in
/-- **(K-rep) `Thm1569NegKernelSliceRepStatement`**: `ν_t|ℛ_t = (toSlice)_*(K(x₀;·) dg_t)`
(`comap_toSlice_kernel_eq_withDensity`; `ℛ_t` is the range of `toSlice`). -/
theorem thm1569NegKernelSliceRep {n Δ : ℕ} :
    Thm1569NegKernelSliceRepStatement.{u} E n Δ := by
  intro _ hn _ _ Y Z hlim φ R C hZ hW x₀ hx₀ W _ _ _ _ _ t _
  have hR : R.times = Iic 0 := hZ.2.1
  have hIo : R.times.OrdConnected := by
    rw [hR]
    exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ r ∈ R.times, r < t := by
    intro t ht
    rw [hR] at ht ⊢
    exact ⟨t - 1, show t - 1 ≤ 0 by linarith [show t ≤ 0 from ht], by linarith⟩
  have ht0 : (t : ℝ) < 0 := t.2.1
  have htx : (t : ℝ) < x₀.time := by
    rw [hx₀]
    exact ht0
  have : BorelSpace (SliceManifold R.flow (t : ℝ) n) := borelSpace_borelOf _
  -- `ν_t = ν_{x₀;t}` from the singleton slice at `0`
  obtain ⟨h0, hsub⟩ := hZ.2.2.2.2.1
  have hxt : x₀.time = ⟨0, h0⟩ := Subtype.ext hx₀
  have hsub' : Subsingleton (R.flow.Slice x₀.time) := by
    rw [hxt]
    exact hsub
  have hprob : ((thm1569Neg R).conjugate.probability t :
        Measure ((thm1569Neg R).flow.Slice t)) =
      R.flow.kernel ⟨t, t.2.2⟩ x₀.time htx.le x₀.point :=
    R.conjugate.probability_eq_kernel_of_subsingleton x₀.time x₀.point _ htx.le
  have hτ : MeasurableEmbedding (SliceManifold.toSlice (F := R.flow) (n := n) t.2.2) :=
    measurableEmbedding_of_continuous_of_injective_of_sigmaCompact
      (SliceManifold.continuous_toSlice t.2.2) (SliceManifold.injective_toSlice t.2.2)
  -- `ℛ_t` is the range of `toSlice`
  have hrange : {x : (thm1569Neg R).flow.Slice t |
      (⟨⟨t, t.2.2⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart} =
      range (SliceManifold.toSlice (F := R.flow) (n := n) t.2.2) := by
    ext x
    constructor
    · intro hx
      exact thm1569_exists_sliceManifold_toSlice hlim hZ hW hn t.2.2 ht0 x hx
    · rintro ⟨z, rfl⟩
      exact sliceManifold_mk_toSlice_mem t.2.2 z
  have key : (R.flow.kernel ⟨t, t.2.2⟩ x₀.time htx.le x₀.point).restrict
        (range (SliceManifold.toSlice (F := R.flow) (n := n) t.2.2)) =
      Measure.map (SliceManifold.toSlice (F := R.flow) (n := n) t.2.2)
        ((riemannianVolumeMeasure (𝓡 n) (SliceManifold R.flow (t : ℝ) n)
          (SliceManifold.metric R.flow (t : ℝ) n)).withDensity fun z =>
            ENNReal.ofReal (R.flow.regularPartHeatKernel x₀
              ((z : R.flow.regularPart) : R.flow.SpaceTime))) := by
    rw [← hτ.map_comap, comap_toSlice_kernel_eq_withDensity hIo hIl x₀ t.2.2 htx]
  rw [hprob, hrange]
  exact key

end RicciFlow.Bamler.Structure

end
