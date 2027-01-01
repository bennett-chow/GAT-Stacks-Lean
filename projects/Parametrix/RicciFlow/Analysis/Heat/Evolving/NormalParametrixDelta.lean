/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixUniformEarlierDelta
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixUniformLaterDelta
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixMass

/-! # Both uniform approximate identities for one actual finite parametrix -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original two-sided delta and whole-slab absolute-mass conclusions for
every finite order, using exactly one retained normal atlas and coefficient
sequence. Both time endpoints and all continuous signed tests are included. -/
theorem NormalParametrixAtlas.two_sided_delta_and_absolute_mass
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {a z : ℝ} (haz : a < z) (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) :
    (∃ A ≥ 1, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z →
      (∀ x : M, (∫ y, |normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)|
        ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) ≤ A) ∧
      (∀ y : M, (∫ x, |normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)|
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ A)) ∧
    ∀ φ : M → ℝ, Continuous φ → ∀ ε > 0, ∃ δ > 0, ∀ s t : ℝ,
      a ≤ s → s < t → t ≤ z → t - s < δ →
      (∀ x : M, |(∫ y, normalParametrix g d.coefficients d.domain d.radius N s (t, y, x) * φ y
        ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) - φ x| < ε) ∧
      (∀ y : M, |(∫ x, normalParametrix g d.coefficients d.domain d.radius N s (t, y, x) * φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) - φ y| < ε) := by
  have hloc : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a z := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds
      ⟨hJJ₀ (hKJ hp.1), mem_univ _⟩, fun z => (g z.1).inner z.2,
      hg, fun _ _ _ => rfl⟩
  obtain ⟨A, hA, hm⟩ := d.uniform_absolute_spatial_mass b g N haz hKJ hloc
  refine ⟨⟨A, hA, fun s t has hst htz => ?_⟩, ?_⟩
  · exact ⟨fun x => (hm s t has hst htz s ⟨has, hst.le.trans htz⟩ x).2,
      fun y => (hm s t has hst htz t ⟨has.trans hst.le, htz⟩ y).1⟩
  · intro φ hφ ε hε
    obtain ⟨δE, hδE, hE⟩ := d.earlier_delta_uniform_compact_initial b g hg Q hJ hJJ₀
      N isCompact_Icc hKJ φ hφ ε hε
    have hL := d.later_delta_uniform_compact_terminal b g N isCompact_Icc hKJ φ hφ ε hε
    obtain ⟨δL, hδL, hL⟩ := Metric.mem_nhdsWithin_iff.mp hL
    refine ⟨min δE δL, lt_min hδE hδL, fun s t has hst htz hgap => ?_⟩
    refine ⟨hE s ⟨has, hst.le.trans htz⟩ t hst (lt_min_iff.mp hgap).1, ?_⟩
    have hb : t - s ∈ Metric.ball (0 : ℝ) δL := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hst)]
        using (lt_min_iff.mp hgap).2
    intro y
    simpa only [sub_sub_cancel] using
      hL ⟨hb, sub_pos.mpr hst⟩ t ⟨has.trans hst.le, htz⟩ y

end HeatParametrix
