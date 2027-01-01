/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.ModelOneEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldExterior.RegularEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialScalarDecay

/-! # Spatial limits on the regular locus control the underlying orbifold at infinity

The regular scalar first tends to zero along physically escaping regular points.
Its continuous extension then tends to zero on the entire orbifold. Every singular
point has scalar equal to the same positive Hamilton constant, so eventually all
points are regular. Both remaining curvature ratios now transfer exactly.
-/
noncomputable section
open Set Filter Manifold Bundle Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open BryantLaw BryantBlueprint
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

private theorem regular_infinity_neBot [NoncompactSpace X] :
    NeBot (comap (Subtype.val : A.regularOpen → X) (cocompact X)) := by
  apply comap_neBot_iff.mpr
  intro U hU
  obtain ⟨K,hK,hs⟩ := mem_cocompact.mp hU
  obtain ⟨p,hp,hpr⟩ := A.dense_regularOpen.inter_open_nonempty Kᶜ hK.isClosed.isOpen_compl
    (nonempty_of_mem hK.compl_mem_cocompact)
  exact ⟨⟨p,hpr⟩,hs hp⟩

private theorem tendsto_zero_of_regular (v : X → ℝ) (hv : Continuous v)
    (h : Tendsto (fun x : A.regularOpen => v x.val) (comap Subtype.val (cocompact X)) (𝓝 0)) :
    Tendsto v (cocompact X) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h' := eventually_comap.mp ((Metric.tendsto_nhds.mp h) _ (half_pos hε))
  obtain ⟨K,hK,hsub⟩ := mem_cocompact.mp h'
  have hs : Kᶜ ∩ (A.regularOpen : Set X) ⊆ {p | dist (v p) 0 ≤ ε / 2} := by
    intro p hp
    exact (hsub hp.1 ⟨p,hp.2⟩ rfl).le
  have hh := closure_minimal hs (isClosed_le (hv.dist continuous_const) continuous_const)
  filter_upwards [hK.compl_mem_cocompact] with p hp
  exact (hh (hK.isClosed.isOpen_compl.inter_closure ⟨hp,A.dense_regularOpen p⟩)).trans_lt
    (half_lt_self hε)

/-- Physical gradient energy agrees with the regular manifold at each regular point. -/
theorem RiemannianMetric.regularEnergy [SecondCountableTopology X] (x : A.regularOpen) :
    g.energy f x.val = normGradSqFun g.regularMetric f.regularPotential x := by
  let F := A.regularParam x
  let z := (A.chart x.val).origin
  have hi := A.regularParam_local x z
  have h := normGradSqFun_eq_of_pullback_inner (g.lift x.val) g.regularMetric F z
    (hi.mdifferentiableAt (by simp)) (fun v w => (g.regularMetric_param x z v w).symm)
    (hi.mfderivToContinuousLinearEquiv (by simp)).surjective f.regularPotential
    (f.regularPotential.contMDiff.mdifferentiable (by simp) _)
  rw [show F z = x from A.regularParam_origin x] at h
  exact h

private theorem regular_ratios [SecondCountableTopology X] (x : A.regularOpen) :
    g.scalarLaplacian x.val =
      ΔG g.regularMetric ⟨metricScalarAt g.regularMetric,metricScalar_smooth _⟩ x ∧
    g.ricciNormSq x.val = normSq0S g.regularMetric x 2 (metricRicciAt g.regularMetric x) := by
  let F := A.regularParam x
  let z := (A.chart x.val).origin
  let hF := A.regularParam_local x
  have he : F z = x := A.regularParam_origin x
  have hG : localPullMetric g.regularMetric F hF = g.lift x.val := g.regularPull x
  have hR := laplacian_scalar_eq_of_local_isometry (g.lift x.val) g.regularMetric F hF
    (fun y a b => (g.regularMetric_param x y a b).symm) z
  have hRic := Geometry.Tensor.normSq0S_localPullMetric_cross g.regularMetric F hF z _ _
    (fun v => Geometry.Tensor.metricRicciAt_localPullMetric g.regularMetric F hF z v)
  rw [laplacian_levi_eq _ (metricScalar_smooth _),
    laplacian_levi_eq _ (metricScalar_smooth _),he] at hR
  rw [hG,he] at hRic
  exact ⟨hR,hRic⟩

/-- Scalar decay, both physical curvature ratios, and eventual regularity of
the whole original orbifold follow from subsequential cylindrical charts along
physically escaping regular centers. The removed singular points need not form
a compact set in the hypotheses. -/
theorem CylindricalModel.curvature_and_regularity_of_regular_spatial_charts
    (H : CylindricalModel g f)
    (D : HasSubsequentialScalarCylinderCharts g.regularMetric
      (comap (Subtype.val : A.regularOpen → X) (cocompact X)) id) :
    Tendsto g.scalar (cocompact X) (𝓝 0) ∧
      Tendsto (fun x => g.scalarLaplacian x / g.scalar x ^ 2) (cocompact X) (𝓝 0) ∧
      Tendsto (fun x => g.ricciNormSq x / g.scalar x ^ 2) (cocompact X) (𝓝 (1 / 3 : ℝ)) ∧
      ∀ᶠ x in cocompact X, A.Regular x := by
  let : ConnectedSpace X := H.connected
  let : NoncompactSpace X := H.noncompact
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  let L := comap (Subtype.val : A.regularOpen → X) (cocompact X)
  let : NeBot L := regular_infinity_neBot
  have hcount : (cocompact X).IsCountablyGenerated := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    rw [← comap_dist_left_atTop_eq_cocompact x]
    infer_instance
  let : L.IsCountablyGenerated := inferInstanceAs (comap _ (cocompact X)).IsCountablyGenerated
  obtain ⟨C,hC⟩ := constant_hamilton_energy H.steady
  have hE (x : A.regularOpen) : metricScalarAt g.regularMetric x +
      normGradSqFun g.regularMetric f.regularPotential x = C := by
    rw [g.regularScalar,← RiemannianMetric.regularEnergy]
    exact hC x.val
  have hpos : ∀ᶠ x in L, 0 < metricScalarAt g.regularMetric x := D.eventually_scalar_pos
  have hCpos : 0 < C := by
    obtain ⟨x,hx⟩ := hpos.exists
    rw [← hE x]
    exact add_pos_of_pos_of_nonneg hx (metric_inner_self_nonneg _ _ _)
  have hb : ∀ᶠ x in L, normGradSqFun g.regularMetric f.regularPotential x ≤ C :=
    hpos.mono (fun x hx => by linarith [hE x])
  have hscalar := D.scalar_tendsto_zero (RiemannianMetric.steady_regular_of_lifts H.steady) hb
  have hglob : Tendsto g.scalar (cocompact X) (𝓝 0) :=
    tendsto_zero_of_regular g.scalar g.continuous_scalar
      (hscalar.congr fun x => g.regularScalar x)
  have hreg : ∀ᶠ x in cocompact X, A.Regular x := by
    filter_upwards [hglob.eventually_lt_const hCpos] with p hp
    exact g.regular_of_energy_pos f (by linarith [hC p])
  have hrng : range (Subtype.val : A.regularOpen → X) ∈ cocompact X := by
    rwa [Subtype.range_coe]
  have hmap : map (Subtype.val : A.regularOpen → X) L = cocompact X := map_comap_of_mem hrng
  obtain ⟨hΔ,hRic⟩ := D.curvature_ratios
  refine ⟨hglob,?_,?_,hreg⟩
  · rw [← hmap,tendsto_map'_iff]
    apply hΔ.congr
    intro x
    change _ = g.scalarLaplacian x.val / g.scalar x.val ^ 2
    rw [(regular_ratios x).1,← g.regularScalar]
    rfl
  · rw [← hmap,tendsto_map'_iff]
    apply hRic.congr
    intro x
    change _ = g.ricciNormSq x.val / g.scalar x.val ^ 2
    rw [(regular_ratios x).2,← g.regularScalar]
    rfl

end BryantOrbifold
