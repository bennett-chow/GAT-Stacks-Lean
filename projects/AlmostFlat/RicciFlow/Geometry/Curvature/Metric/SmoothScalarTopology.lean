/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothPiJetContinuity
import RicciFlow.Analysis.Calculus.SmoothVaryingCompositionContinuity
import RicciFlow.Analysis.Calculus.SmoothProductJetContinuity
import RicciFlow.Geometry.Metric.SmoothMetricTopology
import RicciFlow.Geometry.Manifold.SmoothTensorCanonicalFrame
import RicciFlow.Geometry.Manifold.SmoothMapPullback
import RicciFlow.Geometry.Curvature.Metric.CoordinateScalarJet

/-!
# Scalar curvature in the actual smooth metric topology

The literal scalar curvature, bundled as an existing smooth scalar map, varies
continuously with the existing smooth metric topology. Coordinate scalar jets
of order `n` require joint continuity only of original metric spatial jets through
`n + 2`. Individual metrics remain smooth; joint parameter control may have finite
order. This qualitative result supplies no quantitative comparison constants.
External parameters remain arbitrary topological, and no parameter or time
derivatives are asserted. The self-model manifold may have dimension zero.
-/

noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator ChartedSpace IsManifold

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Order `n` of the scalar formula uses only original matrix jets through `n + 2`. -/
private theorem scalarJet_family_continuous_of_order {P : Type*} [TopologicalSpace P]
    {d : ℕ} {U : Set E} (hU : IsOpen U)
    {G : P → E → (Fin d → Fin d → ℝ)} (n : ℕ)
    (hG : ∀ p, ContDiffOn ℝ (n + 2) (G p) U)
    (hGj : ∀ j ≤ n + 2, ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ j (G z.1) z.2) (univ ×ˢ U))
    (hdet : ∀ p x, x ∈ U → (Matrix.of (G p x)).det ≠ 0) (b : Fin d → E) :
    ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ n (fun x => jetScalar b (jet2 (G z.1) x)) z.2) (univ ×ˢ U) := by
  let V : Set (MatJet E d) := {v | (Matrix.of v.1).det ≠ 0}
  have hV : IsOpen V := isOpen_ne.preimage (by fun_prop)
  have hΦ : ContDiffOn ℝ n (jetScalar b) V :=
    fun v hv => ((contDiffAt_jetScalar b hv).of_le (by simp)).contDiffWithinAt
  have hd (p : P) : ContDiffOn ℝ (n + 1) (fderiv ℝ (G p)) U :=
    (hG p).fderiv_of_isOpen hU (by norm_num [add_assoc])
  have hdd (p : P) : ContDiffOn ℝ n (fderiv ℝ (fderiv ℝ (G p))) U :=
    (hd p).fderiv_of_isOpen hU (by simp)
  have hdj (j : ℕ) (hj : j ≤ n + 1) : ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ j (fderiv ℝ (G z.1)) z.2) (univ ×ˢ U) :=
    ContinuousOn.iteratedFDeriv_fderiv j (hGj (j + 1) (by omega))
  have hddj (j : ℕ) (hj : j ≤ n) : ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ (G z.1))) z.2)
      (univ ×ˢ U) := ContinuousOn.iteratedFDeriv_fderiv j (hdj (j + 1) (by omega))
  have hn (p : P) : ContDiffOn ℝ n (G p) U := (hG p).of_le (by norm_cast; omega)
  have hdn (p : P) : ContDiffOn ℝ n (fderiv ℝ (G p)) U := (hd p).of_le (by norm_cast; omega)
  have htail (p : P) := (hdn p).prodMk (hdd p)
  have hk (p : P) : ContDiffOn ℝ n (jet2 (G p)) U := (hn p).prodMk (htail p)
  have hkj (j : ℕ) (hj : j ≤ n) : ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ j (jet2 (G z.1)) z.2) (univ ×ˢ U) := by
    exact continuousOn_iteratedFDeriv_prodMk_of_le n hU hn htail j
      (by exact_mod_cast hj) (hGj j (by omega))
      (continuousOn_iteratedFDeriv_prodMk_of_le n hU hdn hdd j
        (by exact_mod_cast hj) (hdj j (by omega)) (hddj j hj))
  have hkj' (j : ℕ) (hj : (j : ℕ∞) ≤ n) : Continuous (fun z : P × U =>
      iteratedFDerivWithin ℝ j (jet2 (G z.1)) U z.2) := by
    have hc := (hkj j (by exact_mod_cast hj)).comp_continuous
      (continuous_id.prodMap continuous_subtype_val) (fun z => ⟨mem_univ _, z.2.property⟩)
    apply hc.congr
    intro z
    exact (iteratedFDerivWithin_of_isOpen j hU z.2.property).symm
  have hc := continuous_iteratedFDerivWithin_comp_left_of_le n hU hV hΦ hk
    (fun p x hx => hdet p x hx) hkj' n le_rfl
  rw [continuousOn_iff_continuous_domRestrict]
  have hc' := hc.comp ((continuous_subtype_val (p := fun z : P × E => z ∈ univ ×ˢ U)).fst.prodMk
    (continuous_subtype_val.snd.subtype_mk (fun z => z.property.2)))
  apply hc'.congr
  intro z
  exact iteratedFDerivWithin_of_isOpen n hU z.property.2


variable [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

private instance instManifoldOne : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)

/-- The literal scalar curvature bundled in the existing smooth-map carrier. -/
def metricScalarSmoothMap (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩

/-- The bundled function is exactly the pinned intrinsic scalar curvature. -/
@[simp] theorem metricScalarSmoothMap_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) :
    metricScalarSmoothMap g x = metricScalarAt g x := rfl

omit [T2Space M] in
private theorem gramEntry_eq_component (α : M) (i j : Fin (Module.finrank ℝ E))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    EqOn (chartGramOnE g α i j)
      (SmoothTensorTopology.component (SmoothTensorTopology.canonicalChartFrame α)
        (SmoothTensorTopology.coordinateIndexEquiv ![i, j]) (metricTensorField g) ∘
          (chartAt E α).symm) (chartAt E α).target := by
  intro y hy
  rw [Function.comp_apply, SmoothTensorTopology.component_canonicalChartFrame α
    ((chartAt E α).map_target hy), metricTensorField_apply]
  rfl

omit [T2Space M] in
private theorem gram_entry_jet_continuous (α : M) (i j : Fin (Module.finrank ℝ E))
    (n : ℕ) : ContinuousOn (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × E =>
      iteratedFDeriv ℝ n (chartGramOnE z.1 α i j) z.2) (univ ×ˢ (chartAt E α).target) := by
  have hc := (SmoothTensorTopology.continuous_iff_joint_componentJet
    (metricTensorField (I := 𝓘(ℝ, E)) (M := M))).mp
      SmoothRiemannianMetric.continuous_metricTensorField
      (SmoothTensorTopology.canonicalChartFrame α)
      (SmoothTensorTopology.coordinateIndexEquiv ![i, j]) n
  have hc' : Continuous (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M ×
      (chartAt E α).target => iteratedFDeriv ℝ n (chartGramOnE z.1 α i j) z.2) := by
    apply hc.congr
    intro z
    change iteratedFDerivWithin ℝ n _ (chartAt E α).target z.2 = _
    rw [← iteratedFDerivWithin_of_isOpen n (chartAt E α).open_target z.2.property]
    exact (iteratedFDerivWithin_congr (gramEntry_eq_component α i j z.1)
      z.2.property n).symm
  rw [continuousOn_iff_continuous_domRestrict]
  exact hc'.comp (continuous_subtype_val.fst.prodMk
    (continuous_subtype_val.snd.subtype_mk (fun z => z.property.2)))

omit [T2Space M] in
private theorem gram_matrix_jet_continuous (α : M) (n : ℕ) :
    ContinuousOn (fun z : SmoothRiemannianMetric 𝓘(ℝ, E) M × E =>
      iteratedFDeriv ℝ n (chartGramPi z.1 α) z.2) (univ ×ˢ (chartAt E α).target) := by
  apply continuousOn_iteratedFDeriv_pi_of_le ⊤ (chartAt E α).open_target
    (f := fun g => chartGramPi g α) (fun g i => contDiffOn_pi.mpr fun j => ?_)
    (fun i k _ => ?_) n le_top
  · change ContDiffOn ℝ ∞ (chartGramOnE g α i j) (chartAt E α).target
    simpa using chartGramOnE_contDiffOn g α i j
  · exact continuousOn_iteratedFDeriv_pi_of_le ⊤ (chartAt E α).open_target
      (f := fun g y j => chartGramPi g α y i j) (fun g j => by
        change ContDiffOn ℝ ∞ (chartGramOnE g α i j) (chartAt E α).target
        simpa using chartGramOnE_contDiffOn g α i j)
      (fun j k _ => gram_entry_jet_continuous α i j k) k le_top

/-- In a fixed actual chart, scalar jets of order `n` vary jointly continuously
when the original metric Gram jets through `n + 2` do. Individual metrics are
smooth, but joint control is finite; no parameter differentiation is assumed. -/
theorem continuousOn_metricScalar_chartJet_of_gramJets
    {P : Type*} [TopologicalSpace P]
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) (n : ℕ)
    (hGj : ∀ j ≤ n + 2, ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ j (chartGramPi (g z.1) α) z.2)
      (univ ×ˢ (chartAt E α).target)) :
    ContinuousOn (fun z : P × E => iteratedFDeriv ℝ n
      (fun y => metricScalarAt (g z.1) ((extChartAt 𝓘(ℝ, E) α).symm y)) z.2)
      (univ ×ˢ (chartAt E α).target) := by
  have hU : IsOpen (chartAt E α).target := (chartAt E α).open_target
  have hG (p : P) := chartGramPi_contDiffOn (g p) α
  have hdet (p : P) (y : E) (hy : y ∈ (chartAt E α).target) :
      (Matrix.of (chartGramPi (g p) α y)).det ≠ 0 :=
    ne_of_gt (chartGramMatrix_det_pos (g p) α ((chartAt E α).map_target hy))
  have hc := scalarJet_family_continuous_of_order hU n
    (fun p => (hG p).of_le (by simp)) hGj hdet (chartModelBasis E)
  apply hc.congr
  intro z hz
  have he : (fun y => jetScalar (chartModelBasis E) (jet2 (chartGramPi (g z.1) α) y))
      =ᶠ[𝓝 z.2] (fun y => metricScalarAt (g z.1) ((extChartAt 𝓘(ℝ, E) α).symm y)) := by
    filter_upwards [hU.mem_nhds hz.2] with y hy
    exact (metricScalarAt_chart_eq_jetScalar (g z.1) α (by simpa using hy)).symm
  exact ((he.iteratedFDeriv ℝ n).eq_of_nhds).symm

/-- Scalar curvature is continuous from the genuine smooth metric topology to
the genuine smooth-map topology. No compactness or positive dimension is required. -/
theorem continuous_metricScalarSmoothMap :
    Continuous (metricScalarSmoothMap (E := E) (M := M)) := by
  let A : Set (SmoothMapTopology.Chart E M) :=
    Set.range (fun α : M => ⟨chartAt E α, chart_mem_maximalAtlas α⟩)
  apply (SmoothMapTopology.continuous_iff_joint_chartJet_of_cover _ A
    (fun x => ⟨⟨chartAt E x, chart_mem_maximalAtlas x⟩, ⟨x, rfl⟩,
      mem_chart_source E x⟩)).mpr
  rintro _ ⟨α, rfl⟩ n
  have hU : IsOpen (chartAt E α).target := (chartAt E α).open_target
  have hc := continuousOn_metricScalar_chartJet_of_gramJets
    (fun g : SmoothRiemannianMetric 𝓘(ℝ, E) M => g) α n
    (fun j _ => gram_matrix_jet_continuous α j)
  have hc' := hc.comp_continuous
    (continuous_id.prodMap continuous_subtype_val)
    (fun z => ⟨mem_univ _, z.2.property⟩)
  apply hc'.congr
  intro z
  rw [SmoothMapTopology.chartJet_apply,
    iteratedFDerivWithin_of_isOpen n hU z.2.property]
  rfl

/-- Every continuously parametrized actual metric family has continuously
parametrized scalar curvature as a smooth function, with arbitrary parameter topology. -/
theorem continuous_metricScalarSmoothMap_of_continuous {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} (hg : Continuous g) :
    Continuous (fun p => metricScalarSmoothMap (g p)) :=
  continuous_metricScalarSmoothMap.comp hg

/-- Every actual scalar spatial jet in every compatible chart is jointly continuous
for a continuous metric family. No derivative in the parameter is asserted. -/
theorem continuous_metricScalar_chartJet_of_continuous {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} (hg : Continuous g)
    (e : SmoothMapTopology.Chart E M) (n : ℕ) :
    Continuous (fun z : P × e.val.target => iteratedFDerivWithin ℝ n
      (fun y => metricScalarAt (g z.1) (e.val.symm y)) e.val.target z.2) :=
  (SmoothMapTopology.continuous_iff_joint_chartJet _).mp
    (continuous_metricScalarSmoothMap_of_continuous hg) e n

end DifferentialGeometry.Geometry.Curvature
