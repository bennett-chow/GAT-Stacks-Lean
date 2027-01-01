/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import RicciFlow.Analysis.Heat.Evolving.NormalGlobalOperatorBound
import RicciFlow.Analysis.Heat.Evolving.NormalGlobalResidualBound
import RicciFlow.Analysis.Heat.Evolving.NormalGlobalOperatorJetLimit

/-!
# Actual global operators for one retained parametrix atlas

The same constructed coefficients, domain, cutoff and observation cores supply
both finite-input bounds and strong fixed-input convergence. No new normal
geometry or independently selected truncation family is introduced.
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
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩



omit [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] in
/-- The same retained actual atlas supplies genuine global U/E integrability,
regularity and uniform finite-input bounds for every truncation and input order. -/
theorem NormalParametrixAtlas.global_bounds
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ J) :
        ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ φ : M → ℝ,
          ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ, ∀ p ∈ C, p.1 < p.2 →
          (∀ x : M, Integrable (fun y =>
            normalParametrix g d.coefficients d.domain d.radius N p.1 (p.2, y, x) * φ y)
              (riemannianVolumeMeasure (I := I) (M := M) (g p.1)) ∧
            Integrable (fun y => coefficientHeatOperator g Q
              (normalParametrix g d.coefficients d.domain d.radius N p.1) (p.2, y, x) * φ y)
              (riemannianVolumeMeasure (I := I) (M := M) (g p.1))) ∧
          ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
            (normalParametrixOperator g d.coefficients d.domain d.radius N p.1 p.2 φ),
          ∃ hE : ContMDiff I 𝓘(ℝ, ℝ) m
            (normalResidualOperator g Q d.coefficients d.domain d.radius N p.1 p.2 φ),
            ‖finiteChartJetObservation d.cores m
              (normalParametrixOperator g d.coefficients d.domain d.radius N p.1 p.2 φ) hU‖ ≤
              A * ‖finiteChartJetObservation d.cores m φ hφ‖ ∧
            ‖finiteChartJetObservation d.cores m
              (normalResidualOperator g Q d.coefficients d.domain d.radius N p.1 p.2 φ) hE‖ ≤
              B * ‖finiteChartJetObservation d.cores m φ hφ‖ * (p.2 - p.1) ^ N := by
  obtain ⟨A, hA, hbU⟩ := normalParametrix_operator_global_bound b g hJ
    (hg.mono (prod_mono hJJ₀ Subset.rfl)) d.coefficients d.isOpen_domain d.base d.radius_pos N m
    d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero d.finite_distance
    d.full_base d.cores d.cover d.neighborhoods d.open_neighborhoods d.neighborhood_target
    d.core_subset d.tubes d.tube_base d.tube_radius hC hCJ
  obtain ⟨B, hB, hbE⟩ := normalResidual_operator_global_bound b g hJ₀ hg Q hQ d.coefficients
    d.isOpen_domain d.domain_time d.base d.radius_pos N m d.smooth_phase
    (fun j _ => d.smooth_coefficients j) d.eikonal d.transport_zero
    (fun j _ => d.transport_succ j) d.cutoff_zero d.finite_distance hJ hJJ₀ d.full_base
    d.cores d.cover d.neighborhoods d.open_neighborhoods d.neighborhood_target d.core_subset
    d.tubes d.tube_base d.tube_radius hC hCJ
  refine ⟨A, B, hA, hB, ?_⟩
  intro φ hφ p hp hst
  obtain ⟨hiU, hU, hnU⟩ := hbU φ hφ p hp hst
  obtain ⟨hiE, hE, hnE⟩ := hbE φ hφ p hp hst
  exact ⟨fun x => ⟨hiU x, hiE x⟩, hU, hE, hnU, hnE⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- Every fixed actual finite-smooth input converges strongly under the same
retained parametrix family, uniformly over its fixed compact base-time set. -/
theorem NormalParametrixAtlas.strong_limit
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ)
    {S : Set ℝ} [CompactSpace S] {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSJ : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ S, s ∈ J ∧ s + h ∈ J)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ∀ ε > 0, ∀ᶠ h : Icc (0 : ℝ) h₀ in
        𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩,
      ∀ s : S, ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
        (normalParametrixOperator g d.coefficients d.domain d.radius N s.val (s.val + h.val) φ),
        ‖finiteChartJetObservation d.cores m
            (normalParametrixOperator g d.coefficients d.domain d.radius N
              s.val (s.val + h.val) φ) hU -
          finiteChartJetObservation d.cores m φ hφ‖ < ε := by
  exact normalParametrix_operator_global_tendsto_jets b g hJ
    (hg.mono (prod_mono hJJ₀ Subset.rfl)) d.coefficients d.isOpen_domain d.base d.radius_pos N m
    d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero d.finite_distance d.full_base
    d.diagonal d.cores d.cover d.neighborhoods d.open_neighborhoods d.neighborhood_target
    d.core_subset d.tubes d.tube_base d.tube_radius hh₀ hSJ φ hφ

end HeatParametrix
