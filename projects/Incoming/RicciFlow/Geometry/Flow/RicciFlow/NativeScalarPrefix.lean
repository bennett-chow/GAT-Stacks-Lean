/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator
import RicciFlow.Geometry.Flow.RicciFlow.NativeEvolutionBoundIndependence

/-! # Restriction of the selected conjugate heat path in reverse time -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Keep the reference metric at c. Every selection on the shorter slab
has the same continuous values and the same time Sobolev representative
almost everywhere there. Existence on each shorter slab is included. -/
def nativeScalarPrefixContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (a : ℝ) (ha : 0 < a) (ht : a ≤ T),
      Nonempty (NativeSlabEvolution (c := c) S ha) ∧
      ∀ (G : NativeSlabEvolution (c := c) S ha)
        (h : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))),
        (∀ t : Icc (0 : ℝ) a,
          G.scalarL2 h t = F.scalarL2 h ⟨t, t.property.1, t.property.2.trans ht⟩) ∧
        (fun r => G.scalarH1 h r) =ᵐ[timeMeasure a] (fun r => F.scalarH1 h r)

private lemma prefix_L2 {Y : Type*} [NormedAddCommGroup Y]
    {a T : ℝ} (ht : a ≤ T) (u : timeL2 Y T) :
    ∃ v : timeL2 Y a, v =ᵐ[timeMeasure a] (fun r => u r) := by
  have hm : timeMeasure a ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl ht) le_rfl
  have h := (Lp.memLp u).mono_measure hm
  exact ⟨h.toLp (fun t => u t), h.coeFn_toLp⟩

private lemma prefix_mass {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a T : ℝ} (ht : a ≤ T) (p : timeH1 Y T) :
    ∃ w : timeH1 Y a, w.initial = p.initial ∧
      (∀ t ∈ Icc (0 : ℝ) a, w.toFun t = p.toFun t) ∧
      w.deriv =ᵐ[timeMeasure a] (fun r => p.deriv r) := by
  obtain ⟨d, hd⟩ := prefix_L2 ht p.deriv
  refine ⟨timeH1.mk p.initial d, timeH1.initial_mk _ _, ?_, ?_⟩
  · intro t h
    rw [timeH1.toFun_apply, timeH1.toFun_apply, timeH1.initial_mk, timeH1.deriv_mk]
    have hi : uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) a :=
      uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, h.1.trans h.2⟩ h)
    refine congrArg (p.initial + ·) (intervalIntegral.integral_congr_ae_restrict ?_)
    exact ae_mono (Measure.restrict_mono hi le_rfl) hd
  rw [timeH1.deriv_mk]
  exact hd

private lemma prefix_forms (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {a T C B : ℝ} (ht : a ≤ T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hb' : ∀ t ∈ Icc (0 : ℝ) a, MetricUniformEquivalentOn (univ : Set M) q (g t) B)
    (t : Icc (0 : ℝ) a) :
    let r : Icc (0 : ℝ) T := ⟨t, t.property.1, t.property.2.trans ht⟩
    scalarMetricFamilyMass q g hb' t = scalarMetricFamilyMass q g hb r ∧
    scalarMetricFamilyEnergy q g hb' t = scalarMetricFamilyEnergy q g hb r ∧
    scalarL2MetricFamilyMass q g hb' t = scalarL2MetricFamilyMass q g hb r := by
  intro r
  have he := scalarH1MetricEquiv_independent q (g t) (hb' _ t.property) (hb _ r.property)
  refine ⟨?_, ?_, ?_⟩
  · unfold scalarMetricFamilyMass
    rw [he]
  · unfold scalarMetricFamilyEnergy
    rw [he]
  apply ContinuousLinearMap.ext
  intro f
  apply ContinuousLinearMap.ext
  intro k
  exact (scalarL2MetricFamilyMass_pair q g hb' t f k).2.trans
    (scalarL2MetricFamilyMass_pair q g hb r f k).2.symm

private lemma prefix_weak {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T a : ℝ} {hT : 0 < T} {ha : 0 < a}
    (ht : a ≤ T) (F : NativeSlabEvolution (c := c) S hT)
    (G : NativeSlabEvolution (c := c) S ha)
    (h : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) :
    let q := S.family.metric c
    let g := fun r => S.family.metric (c - r)
    let hb := fun r (hr : r ∈ Icc (0 : ℝ) a) =>
      G.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩
    ∃ (U : timeL2 (TensorH1Compl q 0 0) a)
      (v : C(Icc (0 : ℝ) a, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      HasNativeScalarWeakEvolution q g ha hb h U v ∧
      (∀ t, v t = F.scalarL2 h ⟨t, t.property.1, t.property.2.trans ht⟩) ∧
      U =ᵐ[timeMeasure a] (fun r => F.scalarH1 h r) := by
  intro q g hb
  let hf := fun r (hr : r ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩
  have sub : Icc (0 : ℝ) a ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht
  let ι : C(Icc (0 : ℝ) a, Icc (0 : ℝ) T) :=
    ⟨fun r => ⟨r, sub r.property⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨p, hp, hd, h0, hv, hval⟩ := F.scalarWeak h
  obtain ⟨w, hw0, hw, hwd⟩ := prefix_mass ht p
  have hle : timeMeasure a ≤ timeMeasure T := Measure.restrict_mono sub le_rfl
  obtain ⟨U, hu⟩ := prefix_L2 ht (F.scalarH1 h)
  refine ⟨U, (F.scalarL2 h).comp ι, ⟨w, ?_, ?_, hw0.trans h0, ?_, ?_⟩, fun _ => rfl, hu⟩
  · filter_upwards [ae_mono hle hp, hu, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with r hr he hmem
    rw [projIcc_of_mem hT.le (sub hmem)] at hr
    rw [hw r hmem, hr, he, projIcc_of_mem ha.le hmem,
      (prefix_forms q g ht hf hb ⟨r, hmem⟩).1]
  · filter_upwards [ae_mono hle hd, hwd, hu, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with r hr hw' he hmem
    rw [projIcc_of_mem hT.le (sub hmem)] at hr
    rw [hw', hr, he, projIcc_of_mem ha.le hmem, (prefix_forms q g ht hf hb ⟨r, hmem⟩).2.1]
  · filter_upwards [ae_mono hle hv, hu, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with r hr he hmem
    rw [projIcc_of_mem hT.le (sub hmem)] at hr
    rw [he, projIcc_of_mem ha.le hmem]
    exact hr
  intro r z
  rw [hw r r.property, (prefix_forms q g ht hf hb r).2.2]
  exact hval (ι r) z

open private slab_evolution_of_bounds from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily in
open private scalar_weak_unique from
  RicciFlow.Geometry.Flow.RicciFlow.NativeIndependentSourceComparison in
/-- Reverse heat is independent of the length and the data used to bound
the shorter slab. This gives an identity of continuous paths, including
the endpoints, as well as equality of the spatial energy representatives. -/
theorem native_scalar_prefix {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeScalarPrefixContract S := by
  intro hS c T hT hreg F a ha ht
  have hsub : Icc (c - a) c ⊆ Icc (c - T) c :=
    Icc_subset_Icc (sub_le_sub_left ht c) le_rfl
  refine ⟨slab_evolution_of_bounds S hS ha (hsub.trans hreg) F.metricConstant_ge_one
    F.connectionConstant_nonneg F.curvatureConstant_ge_one
    (fun t hr => F.metricBound t (hsub hr)) (fun t hr => F.connectionBound t (hsub hr))
    (fun t hr => F.ricciBound t (hsub hr)) (fun t hr => F.scalarBound t (hsub hr)), ?_⟩
  intro G h
  obtain ⟨U, v, hw, he, hu⟩ := prefix_weak S ht F G h
  have hm (r : ℝ) (hr : r ∈ Icc (0 : ℝ) a) : c - r ∈ Icc (c - a) c :=
    ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩
  obtain ⟨hv, hU⟩ := scalar_weak_unique S hS ha (zero_le_one.trans G.curvatureConstant_ge_one)
    (fun r hr => hreg (hsub (hm r hr))) (fun r hr => G.metricBound _ (hm r hr))
    (fun r hr => G.scalarBound _ (hm r hr)) h _ U _ v (G.scalarWeak h) hw
  rw [hv, hU]
  exact ⟨he, hu⟩

end DifferentialGeometry.PDE.RicciFlow
end
