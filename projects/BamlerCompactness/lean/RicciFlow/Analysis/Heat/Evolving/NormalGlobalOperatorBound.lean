/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorBound
import RicciFlow.Analysis.Heat.Evolving.NormalCoordinateAmplitudes
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import RicciFlow.Analysis.Manifold.ChartJetAssembly

/-!
# A global finite-input estimate for the actual normal parametrix

The actual finite normal atlas and compact preferred input cores are retained.
The complete amplitude regularity, true integrability and local estimates are
derived and assembled for the same actual manifold integral. Only derivatives
through m of the actual input are used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A retained actual finite normal atlas turns the local parametrix estimates
into genuine integrability on all M, global Cm regularity and one uniform
finite-observation-norm estimate, with no positive lower bound on the time gap. -/
theorem normalParametrix_operator_global_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (ψ : ℕ → ℝ × (M × M) → ℝ) {D : Set (ℝ × (M × M))} (hD : IsOpen D)
    (V₀ : Set (ℝ × M)) {ρ : ℝ} (hρ : 0 < ρ) (N m : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V₀ → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    (hbase : ∀ t ∈ J, ∀ y : M, (t, y) ∈ V₀)
    {ι : Type*} [Fintype ι] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hUc : ∀ i, U i ⊆ (extChartAt I (K i).center).target)
    (hKU : ∀ i, (K i).carrier ⊆ U i)
    (T : (i : ι) → NormalChartTube b g J (K i).center)
    (hUT : ∀ i, ∀ t ∈ J, ∀ x ∈ U i, (t, (extChartAt I (K i).center).symm x) ∈ (T i).base)
    (hρr : ∀ i, 3 * ρ < (T i).radius)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ J) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ,
      ∀ p ∈ C, p.1 < p.2 →
        (∀ x : M, Integrable (fun y =>
          normalParametrix g ψ D ρ N p.1 (p.2, y, x) * φ y)
            (riemannianVolumeMeasure (I := I) (M := M) (g p.1))) ∧
        ∃ hT : ContMDiff I 𝓘(ℝ, ℝ) m (normalParametrixOperator g ψ D ρ N p.1 p.2 φ),
          ‖finiteChartJetObservation K m (normalParametrixOperator g ψ D ρ N p.1 p.2 φ) hT‖ ≤
            A * ‖finiteChartJetObservation K m φ hφ‖ := by
  classical
  have hlocal (i : ι) := normalParametrix_operator_chart_bound b
    (coordinateMetricFrame g (K i).center) g ψ hD V₀ hρ N m hS hψ hzero hfinite hJ hbase
    (K i).center (hU i) (hUc i) (hUT i) (hρr i) (by linarith)
    (T i).smooth_map
    (contMDiffOn_normalCoordinateParametrixAmplitude b (coordinateMetricFrame g (K i).center)
      g hJ hg ψ hD V₀ ρ N hS hψ hzero (T i).isOpen_base (T i).time_subset (T i).radius
      (T i).smooth_map (T i).smooth_density
      (fun p hp _ _ => hbase p.1 ((T i).time_subset hp).1 _))
    (T i).image_chart (T i).slice (T i).radial_distance hC hCJ (K i).isCompact (hKU i)
    (fun j => (K j).center) (fun j => (K j).carrier) (fun j => (K j).isCompact)
    (fun j => (K j).subset_target) hcover
  choose d hd hb using hlocal
  have hbound (i : ι) : ∃ A : ℝ, 0 ≤ A ∧ ∀ φ : M → ℝ,
      ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ, ∀ p ∈ C ∩ {p : ℝ × ℝ | p.1 < p.2},
        ContDiffOn ℝ m (normalParametrixOperator g ψ D ρ N p.1 p.2 φ ∘
          (extChartAt I (K i).center).symm) (U i) ∧
        ∀ x ∈ (K i).carrier, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (normalParametrixOperator g ψ D ρ N p.1 p.2 φ ∘
            (extChartAt I (K i).center).symm) x‖ ≤
              A * ‖finiteChartJetObservation K m φ hφ‖ * (fun _ : ℝ × ℝ => (1 : ℝ)) p := by
    refine ⟨d i, hd i, ?_⟩
    intro φ hφ p hp
    refine ⟨((hb i φ hφ).1 p hp.1 hp.2).2, ?_⟩
    intro x hx q hq
    simpa only [mul_one] using (hb i φ hφ).2 _ (norm_nonneg _)
      (fun j y hy k hk => norm_iteratedFDeriv_le_finiteChartJetObservation K m φ hφ j y hy k hk)
      p hp.1 hp.2 x hx q hq
  obtain ⟨A, hA, hglobal⟩ := exists_finiteChartJet_operator_bound K K hcover U hU hKU m
    (C ∩ {p : ℝ × ℝ | p.1 < p.2}) (fun _ => 1) (by intro p hp; norm_num)
    (fun p φ => normalParametrixOperator g ψ D ρ N p.1 p.2 φ) hbound
  refine ⟨A, hA, ?_⟩
  intro φ hφ p hp hst
  constructor
  · intro x
    obtain ⟨i, ξ, hξ, rfl⟩ := hcover x
    exact ((hb i φ hφ).1 p hp hst).1 ξ (hKU i hξ)
  · simpa only [mul_one] using hglobal φ hφ p ⟨hp, hst⟩

end HeatParametrix
