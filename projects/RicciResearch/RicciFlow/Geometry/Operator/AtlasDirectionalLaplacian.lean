/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.ChartDirectionalLaplacian
import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness
import DifferentialGeometry.Analysis.Integration.Measure.Chart.Localization

/-! A finite global expression for the scalar Laplacian using vector fields
independent of the metric and smooth scalar coefficients. -/

noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [I.Boundaryless] in
private theorem exists_atlas_field (p : M) (i : Fin (Module.finrank ℝ E)) :
    ∃ X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _),
      ∀ᶠ x in 𝓝ˢ (tsupport (chartAtlasPOU I M p)),
        X x = chartBasisVecFiber (I := I) p i x := by
  exact CheegerGromovCompactness.exists_section_eqOn_compact p (chartModelBasis E i)
    (isClosed_tsupport (chartAtlasPOU I M p)).isCompact (chartAtlasPOU_isSubordinate I M p)

/-- Fixed global extensions of the coordinate fields near each partition
weight's support. The fields do not depend on any Riemannian metric. -/
def atlasDirectionalField (p : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
  (exists_atlas_field p i).choose

omit [I.Boundaryless] in
/-- The fixed fields agree with the genuine coordinate frame on a whole
neighborhood of the support of the corresponding partition weight. -/
theorem atlasDirectionalField_eventuallyEq (p : M) :
    ∀ᶠ x in 𝓝ˢ (tsupport (chartAtlasPOU I M p)),
      ∀ i, atlasDirectionalField (I := I) p i x = chartBasisVecFiber (I := I) p i x := by
  rw [Filter.eventually_all]
  exact fun i => (exists_atlas_field p i).choose_spec

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem invGram_smooth_at (g : SmoothRiemannianMetric I M) (p : M)
    (i j : Fin (Module.finrank ℝ E)) {x : M} (hx : x ∈ (chartAt H p).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => chartInvGramMatrix g p y i j) x := by
  apply (chartInvGramMatrix_entry_contMDiffOn g p i j).contMDiffAt
  rw [trivializationAt_baseSet_eq_chartAt_source]
  exact (chartAt H p).open_source.mem_nhds hx

omit [T2Space M] [CompactSpace M] in
private theorem christoffel_smooth_at (g : SmoothRiemannianMetric I M) (p : M)
    (i j l : Fin (Module.finrank ℝ E)) {x : M} (hx : x ∈ (chartAt H p).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => chartChristoffel g p i j l (extChartAt I p y)) x := by
  have hz : extChartAt I p x ∈ interior (extChartAt I p).target := by
    rw [(isOpen_extChartAt_target p).interior_eq]
    exact (extChartAt I p).map_source (by simpa only [extChartAt_source] using hx)
  exact ((chartChristoffel_contDiffOn_interior g p i j l).contDiffAt
    (isOpen_interior.mem_nhds hz)).contMDiffAt.comp x (contMDiffAt_extChartAt' hx)

/-- The globally smooth principal coefficient includes its partition weight. -/
def atlasLaplacianPrincipal (g : SmoothRiemannianMetric I M) (p : M)
    (i j : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => chartAtlasPOU I M p x * chartInvGramMatrix g p x i j,
    (chartAtlasPOU I M).contMDiff_smul (fun _ hx =>
      invGram_smooth_at g p i j (chartAtlasPOU_isSubordinate I M p hx))⟩

/-- The globally smooth first-order correction includes its partition weight. -/
def atlasLaplacianCorrection (g : SmoothRiemannianMetric I M) (p : M)
    (i j l : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => chartAtlasPOU I M p x *
      (chartInvGramMatrix g p x i j * chartChristoffel g p i j l (extChartAt I p x)),
    (chartAtlasPOU I M).contMDiff_smul (fun _ hx =>
      (invGram_smooth_at g p i j (chartAtlasPOU_isSubordinate I M p hx)).mul
        (christoffel_smooth_at g p i j l (chartAtlasPOU_isSubordinate I M p hx)))⟩

omit [I.Boundaryless] in
/-- The principal coefficient is the actual weighted inverse metric entry. -/
theorem atlasLaplacianPrincipal_apply (g : SmoothRiemannianMetric I M) (p : M)
    (i j : Fin (Module.finrank ℝ E)) (x : M) :
    atlasLaplacianPrincipal g p i j x =
      chartAtlasPOU I M p x * chartInvGramMatrix g p x i j := rfl

/-- The correction coefficient is the actual weighted Christoffel contraction term. -/
theorem atlasLaplacianCorrection_apply (g : SmoothRiemannianMetric I M) (p : M)
    (i j l : Fin (Module.finrank ℝ E)) (x : M) :
    atlasLaplacianCorrection g p i j l x = chartAtlasPOU I M p x *
      (chartInvGramMatrix g p x i j * chartChristoffel g p i j l (extChartAt I p x)) := rfl

private theorem weighted_laplacian_eq_actions (g : SmoothRiemannianMetric I M)
    (p : M) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    chartAtlasPOU I M p x * laplacian (LeviCivita g) g u x =
      ∑ i, ∑ j,
        (atlasLaplacianPrincipal g p i j x *
          tangentSectionAction (atlasDirectionalField (I := I) p i)
            (tangentSectionAction (atlasDirectionalField (I := I) p j) u) x -
          ∑ l, atlasLaplacianCorrection g p i j l x *
            tangentSectionAction (atlasDirectionalField (I := I) p l) u x) := by
  by_cases hzero : chartAtlasPOU I M p x = 0
  · simp only [atlasLaplacianPrincipal_apply, atlasLaplacianCorrection_apply,
      hzero, zero_mul, sub_zero, Finset.sum_const_zero]
  have hx : x ∈ tsupport (chartAtlasPOU I M p) := subset_closure hzero
  have he : ∀ᶠ y in 𝓝 x, ∀ i,
      atlasDirectionalField (I := I) p i y = chartBasisVecFiber (I := I) p i y :=
    (atlasDirectionalField_eventuallyEq p).filter_mono (nhds_le_nhdsSet hx)
  rw [laplacian_eq_chartDirectional g p (atlasDirectionalField (I := I) p) hu
    (chartAtlasPOU_isSubordinate I M p hx) he]
  simp only [Finset.mul_sum, mul_sub]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = (chartAtlasPOU I M p x * chartInvGramMatrix g p x i j) * _ - _
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro l _
    change _ = (chartAtlasPOU I M p x *
      (chartInvGramMatrix g p x i j * chartChristoffel g p i j l (extChartAt I p x))) * _
    ring

/-- The geometric scalar Laplacian is a finite sum of fixed global first
and second directional derivatives with smooth scalar metric coefficients. -/
theorem laplacian_eq_atlasDirectional (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    laplacian (LeviCivita g) g u x =
      ∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j,
        (atlasLaplacianPrincipal g p i j x *
          tangentSectionAction (atlasDirectionalField (I := I) p i)
            (tangentSectionAction (atlasDirectionalField (I := I) p j) u) x -
          ∑ l, atlasLaplacianCorrection g p i j l x *
            tangentSectionAction (atlasDirectionalField (I := I) p l) u x) := by
  calc
    _ = ∑ p ∈ chartAtlasPOUFinset (I := I) (M := M),
        chartAtlasPOU I M p x * laplacian (LeviCivita g) g u x := by
      rw [← Finset.sum_mul, chartAtlasPOU_finset_sum_eq_one, one_mul]
    _ = _ := Finset.sum_congr rfl (fun p _ => weighted_laplacian_eq_actions g p hu x)

private theorem weighted_gradient_eq_actions (g : SmoothRiemannianMetric I M)
    (p : M) {f u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    chartAtlasPOU I M p x * g.inner x (gradFun g f x) (gradFun g u x) =
      ∑ i, ∑ j, atlasLaplacianPrincipal g p i j x *
        tangentSectionAction (atlasDirectionalField (I := I) p i) f x *
        tangentSectionAction (atlasDirectionalField (I := I) p j) u x := by
  by_cases hzero : chartAtlasPOU I M p x = 0
  · simp only [atlasLaplacianPrincipal_apply, hzero, zero_mul, Finset.sum_const_zero]
  have hx : x ∈ tsupport (chartAtlasPOU I M p) := subset_closure hzero
  have he := (atlasDirectionalField_eventuallyEq (I := I) p).self_of_nhdsSet x hx
  rw [inner_gradFun_eq_chartDirectional g p (atlasDirectionalField (I := I) p) hf hu
    (chartAtlasPOU_isSubordinate I M p hx) he]
  simp only [Finset.mul_sum, atlasLaplacianPrincipal_apply, mul_assoc]

/-- The actual gradient pairing has a finite global representation using the
same fixed fields and principal coefficients as the Laplacian. -/
theorem inner_gradFun_eq_atlasDirectional (g : SmoothRiemannianMetric I M)
    {f u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    g.inner x (gradFun g f x) (gradFun g u x) =
      ∑ p ∈ chartAtlasPOUFinset (I := I) (M := M), ∑ i, ∑ j,
        atlasLaplacianPrincipal g p i j x *
          tangentSectionAction (atlasDirectionalField (I := I) p i) f x *
          tangentSectionAction (atlasDirectionalField (I := I) p j) u x := by
  calc
    _ = ∑ p ∈ chartAtlasPOUFinset (I := I) (M := M),
        chartAtlasPOU I M p x * g.inner x (gradFun g f x) (gradFun g u x) := by
      rw [← Finset.sum_mul, chartAtlasPOU_finset_sum_eq_one, one_mul]
    _ = _ := Finset.sum_congr rfl (fun p _ => weighted_gradient_eq_actions g p hf hu x)

end RicciFlow.Geometry
