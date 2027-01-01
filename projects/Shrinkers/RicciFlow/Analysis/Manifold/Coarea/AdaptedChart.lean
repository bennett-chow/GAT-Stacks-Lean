/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.Parametric
import RicciFlow.Analysis.Calculus.Inverse.CoordinateDifferential
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

/-! # Actual scalar-adapted manifold charts at every regular point -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped ContDiff Manifold Topology ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
open RicciFlow.Analysis.Integration.Measure
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every regular point of the actual scalar function admits an actual smooth
partial diffeomorphism whose inverse has first coordinate equal to that function. -/
theorem exists_scalar_adapted_chart {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ c : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        M (EuclideanSpace ℝ (Fin (n + 1))) ∞,
      x ∈ c.source ∧ ∀ y ∈ c.target, f (c.symm y) = y 0 := by
  let a := DifferentialGeometry.PartialDiffeomorph.extChartAt I ∞ x
  have hx : x ∈ a.source := mem_extChartAt_source (I := I) x
  have hax : a x ∈ a.target := a.map_source hx
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := f ∘ a.symm
  have hF : ContDiffOn ℝ ∞ F a.target :=
    (hf.comp_contMDiffOn a.symm.contMDiffOn).contDiffOn
  let hi := (a.symm.isLocalDiffeomorphAt
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ hax).mfderivToContinuousLinearEquiv
      (by simp)
  have hFi : fderiv ℝ F (a x) ≠ 0 := by
    intro hz
    have hc := mfderiv_comp (a x) (hf.mdifferentiable (by simp) (a.symm (a x)))
      (a.symm.contMDiffOn.mdifferentiableOn (by simp) _ hax |>.mdifferentiableAt
        (a.open_target.mem_nhds hax))
    have hzero : (mfderiv I 𝓘(ℝ, ℝ) f (a.symm (a x))).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I a.symm (a x)) = 0 := by
      rw [← hc, mfderiv_eq_fderiv]
      exact hz
    have hz' : mfderiv I 𝓘(ℝ, ℝ) f (a.symm (a x)) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      obtain ⟨w, hw⟩ := hi.surjective v
      have hh := congrArg (fun L => L w) hzero
      change mfderiv I 𝓘(ℝ, ℝ) f (a.symm (a x)) (hi w) = 0 at hh
      rwa [hw] at hh
    apply hdf
    exact (congrArg (fun z => mfderiv I 𝓘(ℝ, ℝ) f z = 0) (a.left_inv hx)).mp hz'
  obtain ⟨e, heax, heU, he, hei, _, hecoord⟩ :=
    exists_scalar_euclidean_coordinates hF a.open_target hax hFi
  let e' : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) _ _ ∞ :=
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := he.contMDiffOn
      contMDiffOn_invFun := hei.contMDiffOn }
  refine ⟨a.trans e', ⟨hx, heax⟩, ?_⟩
  intro y hy
  exact hecoord y hy.1

omit [I.Boundaryless] in
/-- The actual gradient is nonzero throughout a scalar-adapted chart source. -/
theorem metricGradientNorm_pos_on_adapted_chart
    (g : SmoothRiemannianMetric I M)
    (c : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      M (EuclideanSpace ℝ (Fin (n + 1))) ∞)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcoord : ∀ y ∈ c.target, f (c.symm y) = y 0) {x : M} (hx : x ∈ c.source) :
    0 < Real.sqrt (g.inner x (Geometry.Operator.gradientFun g f x)
      (Geometry.Operator.gradientFun g f x)) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨c.target, c.open_target⟩
  have hh := mvfderiv_scalar_adaptedParametrization U c.symm.contMDiffOn hcoord
    (c.map_source hx) (hf.mdifferentiable (by simp) (c.symm (c x))) (EuclideanSpace.single 0 1)
  have hh' : mvfderiv (I := I) f (c.symm (c x))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I c.symm (c x)
        (EuclideanSpace.single 0 1)) = 1 := hh.trans (by simp)
  have hp := Real.sqrt_pos.mpr (gradient_norm_sq_pos_of_coordinate g f (c.symm (c x)) _ hh')
  exact (congrArg (fun z => 0 < Real.sqrt (g.inner z (Geometry.Operator.gradientFun g f z)
    (Geometry.Operator.gradientFun g f z))) (c.left_inv hx)).mp hp

/-- Positivity of the actual metric gradient norm is exactly scalar regularity. -/
theorem metricGradientNorm_pos_iff_mfderiv_ne_zero
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    0 < Real.sqrt (g.inner x (Geometry.Operator.gradientFun g f x)
      (Geometry.Operator.gradientFun g f x)) ↔ mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
  constructor
  · intro hp hz
    have hg := Geometry.Operator.gradientFun_eq_zero_of_mfderiv_eq_zero g f hz
    simp only [hg, map_zero, Real.sqrt_zero] at hp
    exact (lt_irrefl 0) hp
  · intro hdf
    obtain ⟨c, hx, hc⟩ := exists_scalar_adapted_chart hf hdf
    exact metricGradientNorm_pos_on_adapted_chart g c hf hc hx

omit [I.Boundaryless] [IsManifold I ∞ M] in
private theorem injective_chart_inverse
    (c : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      M (EuclideanSpace ℝ (Fin (n + 1))) ∞)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ c.target) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I c.symm y) := by
  let L := (c.symm.isLocalDiffeomorphAt
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) I ∞ hy).mfderivToContinuousLinearEquiv (by simp)
  exact L.injective

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (d : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
private local instance (d : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩

/-- Coarea on the actual source of an actual scalar-adapted manifold chart. -/
theorem lintegral_coarea_adapted_chart [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (c : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      M (EuclideanSpace ℝ (Fin (n + 1))) ∞)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcoord : ∀ y ∈ c.target, f (c.symm y) = y 0)
    {w : M → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x in c.source, ENNReal.ofReal
      (Real.sqrt (g.inner x (Geometry.Operator.gradientFun g f x)
        (Geometry.Operator.gradientFun g f x))) * w x
      ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫⁻ s : ℝ, ∫⁻ x in c.source ∩ {x | f x = s}, w x ∂riemannianHausdorffMeasure g n := by
  have h := lintegral_coarea_parametrization g ⟨c.target, c.open_target⟩ c.symm.contMDiffOn
    c.symm.toOpenPartialHomeomorph.isEmbedding_restrict
    (fun _ hy => injective_chart_inverse c hy) hf hcoord hw
  have he : c.symm '' c.target = c.source := c.symm.image_source_eq_target
  simpa only [TopologicalSpace.Opens.coe_mk, he] using h

omit [I.Boundaryless] in
/-- Measurability in the level of the actual area integral in an adapted chart. -/
theorem measurable_level_integral_adapted_chart [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (c : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      M (EuclideanSpace ℝ (Fin (n + 1))) ∞)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hcoord : ∀ y ∈ c.target, f (c.symm y) = y 0)
    {w : M → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun s : ℝ => ∫⁻ x in c.source ∩ {x | f x = s}, w x
      ∂riemannianHausdorffMeasure g n) := by
  have h := measurable_level_integral_parametrization g ⟨c.target, c.open_target⟩
    c.symm.contMDiffOn c.symm.toOpenPartialHomeomorph.isEmbedding_restrict
    (fun _ hy => injective_chart_inverse c hy) hf hcoord hw
  have he : c.symm '' c.target = c.source := c.symm.image_source_eq_target
  simpa only [TopologicalSpace.Opens.coe_mk, he] using h

end RicciFlow.Analysis.Manifold.Coarea
