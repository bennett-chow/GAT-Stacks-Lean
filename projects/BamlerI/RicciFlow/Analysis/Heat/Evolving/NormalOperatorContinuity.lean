/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorJoint
import RicciFlow.Analysis.Heat.Evolving.NormalCompactInputLimit
import RicciFlow.Analysis.Normed.Group.ActionContinuity
import DifferentialGeometry.Topology.FiberBundle.Separation
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Joint strong continuity of the actual extended parametrix action

The zero-gap value is the identity on actual observations. A common
input-difference bound and the actual strong limit prove joint continuity
through the diagonal, including the endpoints of a compact coefficient slab.
Inputs need exactly the finite spatial regularity being observed.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Analysis
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual retained action with identity on the diagonal. -/
def NormalParametrixAtlas.extendedOperatorChartJet
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) (p : ℝ × ℝ) :
    FiniteChartJetSpace d.cores m :=
  if p.1 = p.2 then finiteChartJetObservation d.cores m φ hφ else
    d.operatorChartJetCurve b g Q hJ N m p.1 φ hφ.continuous p.2

/-- The diagonal value is exactly the input observation. -/
theorem NormalParametrixAtlas.extendedOperatorChartJet_diag
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) (s : ℝ) :
    d.extendedOperatorChartJet b g Q hJ N m φ hφ (s, s) =
      finiteChartJetObservation d.cores m φ hφ := by
  simp only [extendedOperatorChartJet, ite_true]

/-- At positive gap this is exactly the actual original action observation. -/
theorem NormalParametrixAtlas.extendedOperatorChartJet_pos
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ)
    {s t : ℝ} (ht : t ∈ J) (hst : s < t)
    (hU : ContMDiff I 𝓘(ℝ, ℝ) m
      (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ)) :
    d.extendedOperatorChartJet b g Q hJ N m φ hφ (s, t) =
      finiteChartJetObservation d.cores m _ hU := by
  rw [extendedOperatorChartJet, ite_eq_right hst.ne]
  exact d.operatorChartJetCurve_eq b g Q hJ N m s φ hφ.continuous ht hst hU

/-- A quantitative uniform diagonal limit on any compact set of base times
inside the original coefficient domain. All N, including zero, are allowed. -/
theorem NormalParametrixAtlas.extendedOperatorChartJet_uniform_initial_limit
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ K, ∀ t ∈ K,
      0 < t - s → t - s < δ →
      ‖d.extendedOperatorChartJet b g Q hJ N m φ hφ (s, t) -
        finiteChartJetObservation d.cores m φ hφ‖ < ε := by
  let : NormedAddCommGroup (FiniteChartJetSpace d.cores m) := by
    dsimp only [FiniteChartJetSpace]
    infer_instance
  obtain ⟨h₀, hh₀, hstay⟩ := exists_uniform_positive_time_increment hK hJ hKJ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro ε hε
  let G (h : ℝ) (s : K) : Prop :=
    ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
      (normalParametrixOperator g d.coefficients d.domain d.radius N s.val (s.val + h) φ),
      ‖finiteChartJetObservation d.cores m
        (normalParametrixOperator g d.coefficients d.domain d.radius N s.val (s.val + h) φ) hU -
        finiteChartJetObservation d.cores m φ hφ‖ < ε
  have hl := d.strong_limit b g hg Q hJ hJJ₀ N m hh₀ hstay φ hφ ε hε
  obtain ⟨δ, hδ, hsmall⟩ := exists_delta_of_eventually_pos_Icc hh₀ G hl
  refine ⟨δ, hδ, ?_⟩
  intro s hs t ht hpos hgap
  obtain ⟨hU, hn⟩ := hsmall (t - s) hpos hgap ⟨s, hs⟩
  have he : s + (t - s) = t := by ring
  have hc : ‖d.extendedOperatorChartJet b g Q hJ N m φ hφ (s, s + (t - s)) -
      finiteChartJetObservation d.cores m φ hφ‖ < ε := by
    rw [d.extendedOperatorChartJet_pos b g Q hJ N m φ hφ
      (he.symm ▸ hKJ ht) (by linarith) hU]
    exact hn
  simpa only [he] using hc

/-- Every finite-smooth fixed input has a continuous actual action on the entire
closed time triangle, including the diagonal and compact-slab endpoints. -/
theorem NormalParametrixAtlas.continuousOn_extendedOperatorChartJet
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ) :
    ContinuousOn (d.extendedOperatorChartJet b g Q hJ N m φ hφ)
      {p : ℝ × ℝ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≤ p.2} := by
  apply continuousOn_timeTriangle_of_uniform_diagonal_limit hJ hKJ
    (d.extendedOperatorChartJet b g Q hJ N m φ hφ)
    (finiteChartJetObservation d.cores m φ hφ)
  · apply (d.continuousOn_operator_chartJet_joint b g hJ₀ hg Q hJ hJJ₀ N m φ
      hφ.continuous).congr
    intro p hp
    simp only [extendedOperatorChartJet, ite_eq_right hp.2.2.ne]
  · intro s _
    exact d.extendedOperatorChartJet_diag b g Q hJ N m φ hφ s
  · exact d.extendedOperatorChartJet_uniform_initial_limit b g hg Q hJ hJJ₀ N m hK hKJ φ hφ

/-- One actual input-difference constant works on the whole closed triangle,
including the identity action at the diagonal. -/
theorem NormalParametrixAtlas.extendedOperatorChartJet_difference_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J) :
    ∃ C ≥ 1, ∀ φ ψ : M → ℝ,
      ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ, ∀ hψ : ContMDiff I 𝓘(ℝ, ℝ) m ψ,
      ∀ s ∈ K, ∀ t ∈ K, s ≤ t →
        ‖d.extendedOperatorChartJet b g Q hJ N m φ hφ (s, t) -
          d.extendedOperatorChartJet b g Q hJ N m ψ hψ (s, t)‖ ≤
        C * ‖finiteChartJetObservation d.cores m φ hφ -
          finiteChartJetObservation d.cores m ψ hψ‖ := by
  let : NormedAddCommGroup (FiniteChartJetSpace d.cores m) := by
    dsimp only [FiniteChartJetSpace]
    infer_instance
  obtain ⟨C, hC, hb⟩ := normalParametrix_operator_global_bound b g hJ
    (hg.mono (prod_mono hJJ₀ Subset.rfl)) d.coefficients d.isOpen_domain d.base d.radius_pos N m
    d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero d.finite_distance
    d.full_base d.cores d.cover d.neighborhoods d.open_neighborhoods d.neighborhood_target
    d.core_subset d.tubes d.tube_base d.tube_radius (hK.prod hK) (prod_mono hKJ hKJ)
  refine ⟨C, hC, ?_⟩
  intro φ ψ hφ hψ s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hst
  · rw [d.extendedOperatorChartJet_diag, d.extendedOperatorChartJet_diag]
    exact le_mul_of_one_le_left (norm_nonneg _) hC
  have hp := hb φ hφ (s, t) ⟨hs, ht⟩ hst
  have hq := hb ψ hψ (s, t) ⟨hs, ht⟩ hst
  obtain ⟨_, hr, hn⟩ := hb (φ - ψ) (hφ.sub hψ) (s, t) ⟨hs, ht⟩ hst
  rw [d.extendedOperatorChartJet_pos b g Q hJ N m φ hφ (hKJ ht) hst hp.2.1,
    d.extendedOperatorChartJet_pos b g Q hJ N m ψ hψ (hKJ ht) hst hq.2.1]
  rw [← finiteChartJetObservation_sub d.cores m _ _ hp.2.1 hq.2.1]
  have he := normalParametrixOperator_sub g d.coefficients d.domain d.radius N
    s t φ ψ hp.1 hq.1
  have hj := finiteChartJetObservation_congr d.cores m (hp.2.1.sub hq.2.1) hr he.symm
  have hn' : ‖finiteChartJetObservation d.cores m
      (fun x => normalParametrixOperator g d.coefficients d.domain d.radius N s t φ x -
        normalParametrixOperator g d.coefficients d.domain d.radius N s t ψ x)
      (hp.2.1.sub hq.2.1)‖ ≤
      C * ‖finiteChartJetObservation d.cores m (φ - ψ) (hφ.sub hψ)‖ := by
    rw [hj]
    exact hn
  simp only [finiteChartJetObservation_sub d.cores m φ ψ hφ hψ] at hn'
  exact hn'

/-- Joint continuity of the actual action for every continuously observed
family of finite Cm inputs, on the full closed time triangle. The parameter
space is arbitrary topological; no time derivative of the input is requested. -/
theorem NormalParametrixAtlas.continuousOn_extendedOperatorChartJet_family
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ) {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    {P : Type*} [TopologicalSpace P] (S : Set P)
    (φ : P → M → ℝ) (hφ : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (φ p))
    (hc : ContinuousOn (fun p => finiteChartJetObservation d.cores m (φ p) (hφ p)) S) :
    ContinuousOn (fun z : (ℝ × ℝ) × P =>
      d.extendedOperatorChartJet b g Q hJ N m (φ z.2) (hφ z.2) z.1)
      ({p : ℝ × ℝ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≤ p.2} ×ˢ S) := by
  let : NormedAddCommGroup (FiniteChartJetSpace d.cores m) := by
    dsimp only [FiniteChartJetSpace]
    infer_instance
  obtain ⟨C, _, hb⟩ := d.extendedOperatorChartJet_difference_bound b g hg Q hJ hJJ₀ N m hK hKJ
  apply continuousOn_action_of_observation_bound
    (fun p => finiteChartJetObservation d.cores m (φ p) (hφ p))
    (fun st p => d.extendedOperatorChartJet b g Q hJ N m (φ p) (hφ p) st) hc
  · intro p _
    exact d.continuousOn_extendedOperatorChartJet b g hJ₀ hg Q hJ hJJ₀ N m hK hKJ (φ p) (hφ p)
  · intro st hst p _ q _
    exact hb (φ p) (φ q) (hφ p) (hφ q) st.1 hst.1 st.2 hst.2.1 hst.2.2

end HeatParametrix
