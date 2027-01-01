/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualOperatorBound
import RicciFlow.Analysis.Heat.Evolving.NormalResidualCoordinates
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import RicciFlow.Analysis.Manifold.ChartJetAssembly

/-!
# A global finite-input residual estimate for the actual normal residual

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
open DifferentialGeometry.Geometry.Operator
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

/-- A retained actual finite normal atlas turns the local residual estimates
into genuine integrability on all M, global Cm regularity and one uniform
finite-observation-norm estimate, with no positive lower bound on the time gap. -/
theorem normalResidual_operator_global_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J₀) (V₀ : Set (ℝ × M))
    {ρ : ℝ} (hρ : 0 < ρ) (N m : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (heik : ∀ q ∈ D, (g q.1).inner q.2.2
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2)
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2) =
        4 * (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2)
    (heq0 : ∀ q ∈ D, coefficientTransportOperator g 0 (ψ 0) q = 0)
    (heq : ∀ j < N, ∀ q ∈ D, coefficientTransportOperator g (j + 1) (ψ (j + 1)) q =
      -coefficientHeatOperator g Q (ψ j) q)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V₀ → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀) (hbase : ∀ t ∈ J, ∀ y : M, (t, y) ∈ V₀)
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
          coefficientHeatOperator g Q (normalParametrix g ψ D ρ N p.1) (p.2, y, x) * φ y)
            (riemannianVolumeMeasure (I := I) (M := M) (g p.1))) ∧
        ∃ hT : ContMDiff I 𝓘(ℝ, ℝ) m (normalResidualOperator g Q ψ D ρ N p.1 p.2 φ),
          ‖finiteChartJetObservation K m (normalResidualOperator g Q ψ D ρ N p.1 p.2 φ) hT‖ ≤
            A * ‖finiteChartJetObservation K m φ hφ‖ * (p.2 - p.1) ^ N := by
  classical
  have hAmps (i : ι) := contMDiffOn_normalResidual_coordinate_amplitudes b
    (coordinateMetricFrame g (K i).center) g hJ₀ hg Q hQ ψ hD hDJ V₀ ρ N hS hψ hzero
    (T i).isOpen_base ((T i).time_subset.trans (prod_mono hJJ₀ Subset.rfl)) (T i).radius
    (T i).smooth_map (T i).smooth_density
    (fun p hp _ _ => hbase p.1 ((T i).time_subset hp).1 _)
  have hlocal (i : ι) := normalResidual_operator_chart_bound b
    (coordinateMetricFrame g (K i).center) g hJ₀ hg Q hQ ψ hD hDJ V₀ hρ N m hS hψ
    heik heq0 heq hzero hfinite hJ hbase
    (K i).center (hU i) (hUc i) (hUT i) (hρr i) (by linarith)
    (T i).smooth_map
    ((hAmps i).1.mono (prod_mono hJJ₀ Subset.rfl))
    ((hAmps i).2.mono (prod_mono hJJ₀ Subset.rfl))
    (T i).image_chart (T i).slice (T i).radial_distance hC hCJ (K i).isCompact (hKU i)
    (fun j => (K j).center) (fun j => (K j).carrier) (fun j => (K j).isCompact)
    (fun j => (K j).subset_target) hcover
  choose d hd hb using hlocal
  have hbound (i : ι) : ∃ A : ℝ, 0 ≤ A ∧ ∀ φ : M → ℝ,
      ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ, ∀ p ∈ C ∩ {p : ℝ × ℝ | p.1 < p.2},
        ContDiffOn ℝ m (normalResidualOperator g Q ψ D ρ N p.1 p.2 φ ∘
          (extChartAt I (K i).center).symm) (U i) ∧
        ∀ x ∈ (K i).carrier, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (normalResidualOperator g Q ψ D ρ N p.1 p.2 φ ∘
            (extChartAt I (K i).center).symm) x‖ ≤
              A * ‖finiteChartJetObservation K m φ hφ‖ * (p.2 - p.1) ^ N := by
    refine ⟨d i, hd i, ?_⟩
    intro φ hφ p hp
    refine ⟨((hb i φ hφ).1 p hp.1 hp.2).2, ?_⟩
    intro x hx q hq
    exact (hb i φ hφ).2 _ (norm_nonneg _)
      (fun j y hy k hk => norm_iteratedFDeriv_le_finiteChartJetObservation K m φ hφ j y hy k hk)
      p hp.1 hp.2 x hx q hq
  obtain ⟨A, hA, hglobal⟩ := exists_finiteChartJet_operator_bound K K hcover U hU hKU m
    (C ∩ {p : ℝ × ℝ | p.1 < p.2}) (fun p => (p.2 - p.1) ^ N)
    (fun p hp => pow_nonneg (sub_nonneg.mpr hp.2.le) N)
    (fun p φ => normalResidualOperator g Q ψ D ρ N p.1 p.2 φ) hbound
  refine ⟨A, hA, ?_⟩
  intro φ hφ p hp hst
  constructor
  · intro x
    obtain ⟨i, ξ, hξ, rfl⟩ := hcover x
    exact ((hb i φ hφ).1 p hp hst).1 ξ (hKU i hξ)
  · exact hglobal φ hφ p ⟨hp, hst⟩

end HeatParametrix
