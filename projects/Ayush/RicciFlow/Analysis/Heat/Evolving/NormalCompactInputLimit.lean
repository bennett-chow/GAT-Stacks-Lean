/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlasOperators
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorAlgebra
import RicciFlow.Analysis.Manifold.ChartJetSub
import RicciFlow.Analysis.Normed.Group.CompactParameterLimit

/-!
# Compact-input convergence of the actual parametrix family

The compactness hypothesis is on the image of actual Cm inputs in the exact
finite observation space. Genuine integral linearity and the checked operator
bound derive the common Lipschitz estimate; it is not assumed.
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



omit [NeZero (Module.finrank ℝ E)] in
/-- The same actual parametrix converges uniformly over any family of Cm inputs
whose finite observations have compact image, and uniformly over the fixed
compact base-time set. No operator-norm convergence is asserted. -/
theorem NormalParametrixAtlas.compact_input_limit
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
    {P : Type*} (φ : P → M → ℝ) (hφ : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (φ p))
    (hc : IsCompact (range (fun p => finiteChartJetObservation d.cores m (φ p) (hφ p)))) :
    ∀ ε > 0, ∀ᶠ h : Icc (0 : ℝ) h₀ in
        𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩,
      ∀ s : S, ∀ p : P, ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
        (normalParametrixOperator g d.coefficients d.domain d.radius N
          s.val (s.val + h.val) (φ p)),
        ‖finiteChartJetObservation d.cores m
            (normalParametrixOperator g d.coefficients d.domain d.radius N
              s.val (s.val + h.val) (φ p)) hU -
          finiteChartJetObservation d.cores m (φ p) (hφ p)‖ < ε := by
  classical
  let θ (z : Icc (0 : ℝ) h₀ × S) : ℝ × ℝ := (z.2.val, z.2.val + z.1.val)
  have hθ : Continuous θ := by fun_prop
  have hC : IsCompact (range θ) := isCompact_range hθ
  have hCJ : range θ ⊆ J ×ˢ J := by
    rintro p ⟨z, rfl⟩
    exact hSJ _ z.1.property _ z.2.property
  obtain ⟨A, hA, hb⟩ := normalParametrix_operator_global_bound b g hJ
    (hg.mono (prod_mono hJJ₀ Subset.rfl)) d.coefficients d.isOpen_domain d.base d.radius_pos N m
    d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero d.finite_distance
    d.full_base d.cores d.cover d.neighborhoods d.open_neighborhoods d.neighborhood_target
    d.core_subset d.tubes d.tube_base d.tube_radius hC hCJ
  let W (h : Icc (0 : ℝ) h₀) (s : S) (p : P) : M → ℝ :=
    if h.val = 0 then φ p else normalParametrixOperator g d.coefficients d.domain d.radius N
      s.val (s.val + h.val) (φ p)
  have hW (h : Icc (0 : ℝ) h₀) (s : S) (p : P) :
      ContMDiff I 𝓘(ℝ, ℝ) m (W h s p) := by
    by_cases hh : h.val = 0
    · simpa only [W, ite_eq_left hh] using hφ p
    · have hpos : 0 < h.val := lt_of_le_of_ne h.property.1 (Ne.symm hh)
      obtain ⟨hr, _⟩ := (hb (φ p) (hφ p) (θ (h, s)) (mem_range_self _)
        (by dsimp only [θ]; linarith)).2
      simpa only [W, ite_eq_right hh] using hr
  let f (p : P) := finiteChartJetObservation d.cores m (φ p) (hφ p)
  let F (h : Icc (0 : ℝ) h₀) (s : S) (p : P) :=
    finiteChartJetObservation d.cores m (W h s p) (hW h s p)
  let l := 𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩
  have hpos : ∀ᶠ h : Icc (0 : ℝ) h₀ in l, 0 < h.val := self_mem_nhdsWithin
  have hlip : ∀ᶠ h in l, ∀ s p q, ‖F h s p - F h s q‖ ≤ A * ‖f p - f q‖ := by
    filter_upwards [hpos] with h hh s p q
    have htime : (θ (h, s)).1 < (θ (h, s)).2 := by dsimp only [θ]; linarith
    have hp := hb (φ p) (hφ p) (θ (h, s)) (mem_range_self _) htime
    have hq := hb (φ q) (hφ q) (θ (h, s)) (mem_range_self _) htime
    obtain ⟨_, hr, hn⟩ := hb (φ p - φ q) ((hφ p).sub (hφ q))
      (θ (h, s)) (mem_range_self _) htime
    have hw : W h s p - W h s q =
        normalParametrixOperator g d.coefficients d.domain d.radius N
          s.val (s.val + h.val) (φ p - φ q) := by
      simp only [W, ite_eq_right hh.ne']
      exact (normalParametrixOperator_sub g d.coefficients d.domain d.radius N
        s.val (s.val + h.val) (φ p) (φ q) hp.1 hq.1).symm
    have heq : F h s p - F h s q =
        finiteChartJetObservation d.cores m
          (normalParametrixOperator g d.coefficients d.domain d.radius N
            s.val (s.val + h.val) (φ p - φ q)) hr := by
      change finiteChartJetObservation d.cores m (W h s p) (hW h s p) -
        finiteChartJetObservation d.cores m (W h s q) (hW h s q) = _
      rw [← finiteChartJetObservation_sub d.cores m (W h s p) (W h s q)
        (hW h s p) (hW h s q)]
      exact finiteChartJetObservation_congr d.cores m ((hW h s p).sub (hW h s q)) hr hw
    rw [heq]
    simpa only [finiteChartJetObservation_sub d.cores m (φ p) (φ q) (hφ p) (hφ q)] using hn
  have hstrong : ∀ p, ∀ ε > 0, ∀ᶠ h in l, ∀ s, ‖F h s p - f p‖ < ε := by
    intro p ε hε
    have hs := d.strong_limit b g hg Q hJ hJJ₀ N m hh₀ hSJ (φ p) (hφ p) ε hε
    filter_upwards [hs, hpos] with h hh hp s
    obtain ⟨hr, hn⟩ := hh s
    have hw : W h s p = normalParametrixOperator g d.coefficients d.domain d.radius N
        s.val (s.val + h.val) (φ p) := by simp only [W, ite_eq_right hp.ne']
    have heq := finiteChartJetObservation_congr d.cores m (hW h s p) hr hw
    change ‖finiteChartJetObservation d.cores m (W h s p) (hW h s p) - f p‖ < ε
    rw [heq]
    exact hn
  intro ε hε
  have hu := DifferentialGeometry.Analysis.eventually_uniform_norm_sub_lt_of_isCompact_range
    f F hc (zero_le_one.trans hA) hlip hstrong ε hε
  filter_upwards [hu, hpos] with h hh hp s p
  have hw : W h s p = normalParametrixOperator g d.coefficients d.domain d.radius N
      s.val (s.val + h.val) (φ p) := by simp only [W, ite_eq_right hp.ne']
  have hr := hw ▸ hW h s p
  refine ⟨hr, ?_⟩
  have heq := finiteChartJetObservation_congr d.cores m (hW h s p) hr hw
  change ‖finiteChartJetObservation d.cores m _ hr - f p‖ < ε
  rw [← heq]
  exact hh s p

end HeatParametrix
