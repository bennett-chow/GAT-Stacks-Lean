/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation
import DifferentialGeometry.Topology.Manifold.ChartPartialDiffeomorph
import DifferentialGeometry.Geometry.Measure.ChartVolume
import RicciFlow.Analysis.Calculus.Inverse.FiniteScalarSubmersion
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Critical points with nonzero Hessian have Riemannian volume zero

Let `(M, g)` be a smooth Riemannian manifold modelled on `ℝⁿ` (`𝓡 n`), Hausdorff and σ-compact,
with its Riemannian volume `riemannianVolumeMeasure (𝓡 n) M g`, and let `q : M → ℝ` be of class
`C²`. The Hessian is the Riemannian Hessian tensor `hessTensorAt g q x` of DifferentialGeometry,
the same object the Bamler modules use.

* `riemannianVolumeMeasure_critical_hessTensorAt_ne_zero_eq_zero`: the critical points of `q` at
  which the Hessian is nonzero form a null set.
* `riemannianVolumeMeasure_zeroSet_eq_zero_of_hessTensorAt_ne_zero` (the consumer form): if
  `dq = 0` and the Hessian is nonzero at every zero of `q`, then the zero set `{q = 0}` is null.

The hypothesis that the Hessian is nonzero cannot be dropped: `q ≡ 0` has zero set `M`.

Route (Bamler III review of the critical-rank zero set, ZV). At a critical point `x` the
Christoffel term of the Hessian vanishes, so a nonzero Hessian gives a nonzero entry
`∂_a ∂_b (q ∘ φ⁻¹)` of the chart second derivative. Then `F = ∂_b (q ∘ φ⁻¹)` is a `C¹` function
with nonzero differential at `φ x`. Every critical point near `x` lies in `{F ∘ φ = 0}`, which is
null in a flattening chart; DifferentialGeometry's chart criterion
`riemannianVolumeMeasure_eq_zero_of_chart_preimages` moves this to the Riemannian volume, for a
measurable piece `{F ∘ φ = 0}` of a chart domain. So every point of the set has a neighbourhood in
which the set is null, and `measure_null_of_locally_null` (a countable subcover, by second
countability of `M`) finishes; the set itself need not be measurable. No submanifold,
empty-interior, nullity or regular-level hypothesis is assumed.

Provenance: route ZV of `the project notes` (l.86–103) and row CONE-ZV of the project notes
(l.252). This file is generic; it states nothing about any application.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

universe u

namespace RicciFlow.Geometry.Manifold

/-- A `C¹` scalar function on `ℝⁿ` with nonzero differential at `y₀` has, near `y₀`, a zero set
of model Haar measure zero. -/
private theorem exists_open_modelHaar_inter_zeroSet_eq_zero {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {y₀ : EuclideanSpace ℝ (Fin n)}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hy₀ : y₀ ∈ U) (hd : fderiv ℝ G y₀ ≠ 0) :
    ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ y₀ ∈ V ∧ V ⊆ U ∧
      DifferentialGeometry.Integral.Measure.modelHaar (E := EuclideanSpace ℝ (Fin n))
        (V ∩ G ⁻¹' {0}) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · refine absurd ?_ hd
      ext v
      have hv : v = 0 := by
        ext i
        exact Fin.elim0 i
      simp [hv]
    · exact ⟨m, rfl⟩
  obtain ⟨e, hxe, heU, -, hei, heq, -⟩ :=
    RicciFlow.Analysis.exists_scalar_euclidean_coordinates_of_ne_zero
      (by norm_num : (1 : ℕ∞ω) ≠ 0) hG hU hy₀ hd
  refine ⟨e.source, e.open_source, hxe, heU, ?_⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin (m + 1))) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ (Fin (m + 1))) := ⟨rfl⟩
  let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (m + 1) => ℝ) 0
  have hproper : L.ker ≠ ⊤ := by
    intro he
    have hm : EuclideanSpace.single 0 (1 : ℝ) ∈ L.ker := by rw [he]; trivial
    simp [L] at hm
  have hH : DifferentialGeometry.Integral.Measure.modelHaar
      (E := EuclideanSpace ℝ (Fin (m + 1))) {y : EuclideanSpace ℝ (Fin (m + 1)) | y 0 = 0} = 0 :=
    Measure.addHaar_submodule _ L.ker hproper
  have himage := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (DifferentialGeometry.Integral.Measure.modelHaar (E := EuclideanSpace ℝ (Fin (m + 1))))
    ((hei.differentiableOn (by norm_num)).mono inter_subset_left)
    (measure_mono_null inter_subset_right hH)
  refine measure_mono_null ?_ himage
  rintro y ⟨hy, hy0⟩
  refine ⟨e y, ⟨e.map_source hy, ?_⟩, e.left_inv hy⟩
  change e y 0 = 0
  rw [heq]
  exact hy0

/-- A measurable subset of a chart domain whose chart image is model-Haar null has Riemannian
volume zero; this is DifferentialGeometry's chart criterion together with the smoothness of the
chart transition maps. -/
private theorem riemannianVolumeMeasure_eq_zero_of_extChartAt_image
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric (𝓡 n) M) (x : M) {S : Set M}
    (hS : @MeasurableSet M (borel M) S) (hSx : S ⊆ (extChartAt (𝓡 n) x).source)
    (hnull : DifferentialGeometry.Integral.Measure.modelHaar (E := EuclideanSpace ℝ (Fin n))
      (extChartAt (𝓡 n) x '' S) = 0) :
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) M g S = 0 := by
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
  refine DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_eq_zero_of_chart_preimages
    g hS ?_
  intro α
  have hd : DifferentiableOn ℝ (extChartAt (𝓡 n) α ∘ (extChartAt (𝓡 n) x).symm)
      ((extChartAt (𝓡 n) x).symm.trans (extChartAt (𝓡 n) α)).source :=
    (contDiffOn_ext_coord_change (n := 1) α x).differentiableOn (by norm_num)
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      (DifferentialGeometry.Integral.Measure.modelHaar (E := EuclideanSpace ℝ (Fin n)))
      (hd.mono inter_subset_right) (measure_mono_null inter_subset_left hnull))
  rintro y ⟨hyS, hyt⟩
  have hzS : (extChartAt (𝓡 n) α).symm y ∈ S := hyS
  have hzx := hSx hzS
  refine ⟨extChartAt (𝓡 n) x ((extChartAt (𝓡 n) α).symm y),
    ⟨⟨_, hzS, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨(extChartAt (𝓡 n) x).map_source hzx, ?_⟩
    change (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x ((extChartAt (𝓡 n) α).symm y)) ∈
      (extChartAt (𝓡 n) α).source
    rw [(extChartAt (𝓡 n) x).left_inv hzx]
    exact (extChartAt (𝓡 n) α).map_target hyt
  · change extChartAt (𝓡 n) α ((extChartAt (𝓡 n) x).symm
      (extChartAt (𝓡 n) x ((extChartAt (𝓡 n) α).symm y))) = y
    rw [(extChartAt (𝓡 n) x).left_inv hzx, (extChartAt (𝓡 n) α).right_inv hyt]

/-- In the chart at `x`, a `C²` function is `C²` on the chart target. -/
private theorem contDiffOn_comp_extChartAt_symm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {q : M → ℝ} (hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 2 q) (x : M) :
    ContDiffOn ℝ 2 (fun y => q ((extChartAt (𝓡 n) x).symm y)) (extChartAt (𝓡 n) x).target :=
  (hq.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn

/-- The chain rule for a scalar function read through a map from a model vector space: a critical
point of `q` at `s y` is a critical point of `q ∘ s` at `y`. -/
private theorem fderiv_comp_eq_zero_of_mfderiv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {q : M → ℝ} {s : E → M} {y : E} (hq : MDifferentiableAt I 𝓘(ℝ, ℝ) q (s y))
    (hs : MDifferentiableAt 𝓘(ℝ, E) I s y) (h0 : mfderiv I 𝓘(ℝ, ℝ) q (s y) = 0) :
    fderiv ℝ (fun w => q (s w)) y = 0 := by
  have hh := hq.hasMFDerivAt.comp y hs.hasMFDerivAt
  have hd := hasMFDerivAt_iff_hasFDerivAt.mp hh
  have hd' : HasFDerivAt (fun w => q (s w))
      ((show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) q (s y)).comp
        (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I s y)) y := by
    unfold HasFDerivAt at hd ⊢
    exact hd
  rw [hd'.fderiv]
  ext v
  change mfderiv I 𝓘(ℝ, ℝ) q (s y) (mfderiv 𝓘(ℝ, E) I s y v) = 0
  rw [h0]
  rfl

/-- A critical point of `q` in the domain of the chart at `x` is a critical point of `q` read in
that chart. -/
private theorem fderiv_comp_extChartAt_symm_eq_zero
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {q : M → ℝ} (hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 2 q) (x : M) {z : M}
    (hz : z ∈ (extChartAt (𝓡 n) x).source) (hdz : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q z = 0) :
    fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)) (extChartAt (𝓡 n) x z) = 0 := by
  have hy : extChartAt (𝓡 n) x z ∈ (extChartAt (𝓡 n) x).target :=
    (extChartAt (𝓡 n) x).map_source hz
  have hzy : (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x z) = z :=
    (extChartAt (𝓡 n) x).left_inv hz
  have hsymm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x z) :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 n) (x := x) _ hy).mdifferentiableAt
      ((isOpen_extChartAt_target x).mem_nhds hy)
  have h0 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q
      ((extChartAt (𝓡 n) x).symm (extChartAt (𝓡 n) x z)) = 0 := by
    rw [hzy]
    exact hdz
  exact fderiv_comp_eq_zero_of_mfderiv_eq_zero
    ((hq.mdifferentiable (by norm_num)) _) hsymm h0

/-- At a critical point, if the chart second derivative vanishes then so does the Riemannian
Hessian tensor: the Christoffel term of `hessFun` is multiplied by the vanishing first
derivative. -/
private theorem hessTensorAt_eq_zero_of_fderiv_fderiv_eq_zero
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : DifferentialGeometry.SmoothRiemannianMetric (𝓡 n) M)
    {q : M → ℝ} (hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 2 q) {x : M}
    (hx : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x = 0)
    (h2 : fderiv ℝ (fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)))
      (extChartAt (𝓡 n) x x) = 0) :
    DifferentialGeometry.Geometry.Connection.hessTensorAt g q x = 0 := by
  have hx0 : extChartAt (𝓡 n) x x ∈ (extChartAt (𝓡 n) x).target := mem_extChartAt_target x
  have h1 := fderiv_comp_extChartAt_symm_eq_zero hq x (mem_extChartAt_source x) hx
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)))
      (extChartAt (𝓡 n) x x) :=
    ((((contDiffOn_comp_extChartAt_symm hq x).fderiv_of_isOpen (isOpen_extChartAt_target x)
      (m := 1) (by norm_num)).differentiableOn (by norm_num)) _ hx0).differentiableAt
      ((isOpen_extChartAt_target x).mem_nhds hx0)
  have hentry :
      ∀ i j, DifferentialGeometry.Geometry.Operator.chartHessianTensor g x q i j x = 0 := by
    intro i j
    have hc := fderiv_clm_apply hdiff (differentiableAt_const
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis (EuclideanSpace ℝ (Fin n)) j))
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at hc
    rw [DifferentialGeometry.Geometry.Operator.chartHessianTensor_def,
      DifferentialGeometry.Geometry.Operator.chartIteratedPartialDeriv_def]
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
      DifferentialGeometry.Tensor.Coordinates.scalarOnE
    rw [hc, h1, h2]
    simp
  ext V
  have hv : DifferentialGeometry.Geometry.Curvature.vec2 (V 0) (V 1) = V := by
    ext i
    fin_cases i <;> simp [DifferentialGeometry.Geometry.Curvature.vec2]
  rw [← hv, DifferentialGeometry.Geometry.Connection.hessTensorAt_apply,
    DifferentialGeometry.Geometry.Operator.hessFun_apply]
  simp only [hentry, mul_zero, Finset.sum_const_zero,
    DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.zero_apply]

/-- Near a critical point with nonzero Hessian, the critical points lie in a measurable set of
Riemannian volume zero. -/
private theorem exists_isOpen_critical_inter_null
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric (𝓡 n) M) {q : M → ℝ}
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 2 q) {x : M} (hx : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x = 0)
    (hH : DifferentialGeometry.Geometry.Connection.hessTensorAt g q x ≠ 0) :
    ∃ u : Set M, IsOpen u ∧ x ∈ u ∧
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) M g
        (u ∩ {z | mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q z = 0}) = 0 := by
  have hT : IsOpen (extChartAt (𝓡 n) x).target := isOpen_extChartAt_target x
  have hx0 : extChartAt (𝓡 n) x x ∈ (extChartAt (𝓡 n) x).target := mem_extChartAt_target x
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)))
      (extChartAt (𝓡 n) x).target :=
    (contDiffOn_comp_extChartAt_symm hq x).fderiv_of_isOpen hT (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)))
      (extChartAt (𝓡 n) x x) :=
    ((hfd.differentiableOn (by norm_num)) _ hx0).differentiableAt (hT.mem_nhds hx0)
  have hD : fderiv ℝ (fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)))
      (extChartAt (𝓡 n) x x) ≠ 0 :=
    fun h2 => hH (hessTensorAt_eq_zero_of_fderiv_fderiv_eq_zero g hq hx h2)
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp hD
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.mp ha
  have hF : ContDiffOn ℝ 1 (fun y => fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)) y b)
      (extChartAt (𝓡 n) x).target :=
    hfd.clm_apply contDiffOn_const
  have hFd : fderiv ℝ (fun y => fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)) y b)
      (extChartAt (𝓡 n) x x) ≠ 0 := by
    have hc := fderiv_clm_apply hdiff (differentiableAt_const b)
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at hc
    rw [hc]
    intro h0
    apply hb
    have := congrArg (fun L => L a) h0
    simpa using this
  obtain ⟨V, hV, hxV, hVT, hVnull⟩ := exists_open_modelHaar_inter_zeroSet_eq_zero hF hT hx0 hFd
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hu : IsOpen ((extChartAt (𝓡 n) x).source ∩ extChartAt (𝓡 n) x ⁻¹' V) :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hV
  have hGc : ContinuousOn
      (fun z => fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)) (extChartAt (𝓡 n) x z) b)
      ((extChartAt (𝓡 n) x).source ∩ extChartAt (𝓡 n) x ⁻¹' V) :=
    (hF.continuousOn.mono hVT).comp ((continuousOn_extChartAt x).mono inter_subset_left)
      (fun z hz => hz.2)
  set S : Set M := ((extChartAt (𝓡 n) x).source ∩ extChartAt (𝓡 n) x ⁻¹' V) ∩
    (fun z => fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)) (extChartAt (𝓡 n) x z) b) ⁻¹'
      {0}
  have hSmeas : MeasurableSet S := by
    have hopen := hGc.isOpen_inter_preimage hu (isOpen_compl_singleton (x := (0 : ℝ)))
    have hSeq : S = ((extChartAt (𝓡 n) x).source ∩ extChartAt (𝓡 n) x ⁻¹' V) \
        (((extChartAt (𝓡 n) x).source ∩ extChartAt (𝓡 n) x ⁻¹' V) ∩
          (fun z => fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y))
            (extChartAt (𝓡 n) x z) b) ⁻¹' {0}ᶜ) := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => h.2 h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        by_contra h
        exact h2 ⟨h1, h⟩
    rw [hSeq]
    exact hu.measurableSet.diff hopen.measurableSet
  have hSnull : DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) M g S = 0 := by
    refine riemannianVolumeMeasure_eq_zero_of_extChartAt_image g x hSmeas
      (fun z hz => hz.1.1) (measure_mono_null ?_ hVnull)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz.1.2, hz.2⟩
  refine ⟨(extChartAt (𝓡 n) x).source ∩ extChartAt (𝓡 n) x ⁻¹' V, hu,
    ⟨mem_extChartAt_source x, hxV⟩, measure_mono_null ?_ hSnull⟩
  rintro z ⟨hzu, hdz⟩
  refine ⟨hzu, ?_⟩
  change fderiv ℝ (fun y => q ((extChartAt (𝓡 n) x).symm y)) (extChartAt (𝓡 n) x z) b = 0
  rw [fderiv_comp_extChartAt_symm_eq_zero hq x hzu.1 hdz]
  rfl

/-- **The critical points with nonzero Hessian are null.** For a `C²` function `q` on a smooth
Riemannian manifold modelled on `ℝⁿ`, the set of points where `dq = 0` and the Riemannian Hessian
tensor `hessTensorAt g q x` is nonzero has Riemannian volume zero. -/
theorem riemannianVolumeMeasure_critical_hessTensorAt_ne_zero_eq_zero
    {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric (𝓡 n) M) {q : M → ℝ}
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 2 q) :
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) M g
        {x | mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x = 0 ∧
          DifferentialGeometry.Geometry.Connection.hessTensorAt g q x ≠ 0} = 0 := by
  have _ := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  apply measure_null_of_locally_null
  rintro x ⟨hx, hH⟩
  obtain ⟨u, hu, hxu, hnull⟩ := exists_isOpen_critical_inter_null g hq hx hH
  refine ⟨_, inter_mem_nhdsWithin _ (hu.mem_nhds hxu), measure_mono_null ?_ hnull⟩
  rintro z ⟨hz, hzu⟩
  exact ⟨hzu, hz.1⟩

/-- **The consumer form.** If `dq = 0` and the Riemannian Hessian tensor is nonzero at every zero
of a `C²` function `q`, then the zero set `{q = 0}` has Riemannian volume zero. -/
theorem riemannianVolumeMeasure_zeroSet_eq_zero_of_hessTensorAt_ne_zero
    {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric (𝓡 n) M) {q : M → ℝ}
    (hq : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 2 q)
    (hdq : ∀ x, q x = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x = 0)
    (hhess : ∀ x, q x = 0 → DifferentialGeometry.Geometry.Connection.hessTensorAt g q x ≠ 0) :
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) M g
        {x | q x = 0} = 0 := by
  refine measure_mono_null ?_ (riemannianVolumeMeasure_critical_hessTensorAt_ne_zero_eq_zero g hq)
  intro x hx
  exact ⟨hdq x hx, hhess x hx⟩

end RicciFlow.Geometry.Manifold
