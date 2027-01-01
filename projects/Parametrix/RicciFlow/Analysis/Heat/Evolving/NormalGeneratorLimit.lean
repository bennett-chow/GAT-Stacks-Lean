/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGeneratorBounds
import RicciFlow.Analysis.Heat.Evolving.NormalCompactInputLimit
import DifferentialGeometry.Topology.FiberBundle.Separation
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlasOperators
import RicciFlow.Analysis.Manifold.ChartJetOrder
import RicciFlow.Geometry.Operator.ScalarGenerator

/-!
# Uniform diagonal limits of the actual parametrix generator

At N>=1 the actual positive-gap chart derivative converges to the initial
canonical generator. Uniformity holds in compact base times and compact
images of actual C^(m+2) inputs, never all bounded input sets.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual chart-norm time derivative converges to the canonical initial
generator, uniformly in compact base times and compact sets of finite C^(m+2) inputs.
The requirement N>=1 is retained, and no convergence on bounded input sets is asserted. -/
theorem NormalParametrixAtlas.compact_input_generator_limit
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    {K : Set ℝ} (hK : IsCompact K) (hcK : Convex ℝ K) (hKJ : K ⊆ J) (N m : ℕ) (hN : 1 ≤ N)
    {S : Set ℝ} [CompactSpace S] {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSK : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ S, s ∈ K ∧ s + h ∈ K)
    {P : Type*} (φ : P → M → ℝ)
    (hφ : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (φ p))
    (hc : IsCompact (range (fun p => finiteChartJetObservation d.cores (m + 2) (φ p) (hφ p)))) :
    ∀ ε > 0, ∀ᶠ h : Icc (0 : ℝ) h₀ in
        𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩,
      ∀ s : S, ∀ p : P,
        ∃ hR : ContMDiff I 𝓘(ℝ, ℝ) m
          (laplacianSubPotential (g (s.val + h.val)) (Q (s.val + h.val))
            (normalParametrixOperator g d.coefficients d.domain d.radius N
              s.val (s.val + h.val) (φ p)) +
            normalResidualOperator g Q d.coefficients d.domain d.radius N
              s.val (s.val + h.val) (φ p)),
        ∃ hAs : ContMDiff I 𝓘(ℝ, ℝ) m (laplacianSubPotential (g s.val) (Q s.val) (φ p)),
          HasDerivAt (d.operatorChartJetCurve b g Q hJ N m s.val (φ p) (hφ p).continuous)
            (finiteChartJetObservation d.cores m _ hR) (s.val + h.val) ∧
          ‖finiteChartJetObservation d.cores m _ hR -
              finiteChartJetObservation d.cores m _ hAs‖ < ε := by
  classical
  let : NormedAddCommGroup (FiniteChartJetSpace d.cores (m + 2)) := by
    dsimp only [FiniteChartJetSpace]
    infer_instance
  obtain ⟨C, hC, hb⟩ := d.generator_bounds b g hJ₀ hg Q hQ hJ hJJ₀ hK hcK hKJ N m
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (f := id) continuousOn_id
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hinput (p : P) : ‖finiteChartJetObservation d.cores (m + 2) (φ p) (hφ p)‖ ≤ B₀ :=
    (hB _ (mem_range_self p)).trans (le_max_left _ _)
  let z : Icc (0 : ℝ) h₀ := ⟨0, ⟨le_rfl, hh₀.le⟩⟩
  let l := 𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] z
  have hv : Tendsto (fun h : Icc (0 : ℝ) h₀ => h.val) l (𝓝 (0 : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.mono_left inf_le_left
  have hzero : Tendsto (fun h : Icc (0 : ℝ) h₀ => (h.val + h.val ^ N) * B₀) l (𝓝 0) := by
    simpa only [zero_pow (by omega : N ≠ 0), zero_add, zero_mul] using
      (hv.add (hv.pow N)).mul_const B₀
  intro ε hε
  let δ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hCpos)
  have hsmall : ∀ᶠ h : Icc (0 : ℝ) h₀ in l, (h.val + h.val ^ N) * B₀ < δ :=
    hzero.eventually (gt_mem_nhds hδ)
  have hSJ : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ S, s ∈ J ∧ s + h ∈ J :=
    fun h hh s hs => ⟨hKJ (hSK h hh s hs).1, hKJ (hSK h hh s hs).2⟩
  have hstrong := d.compact_input_limit b g hg Q hJ hJJ₀ N (m + 2) hh₀ hSJ φ hφ hc δ hδ
  have hpos : ∀ᶠ h : Icc (0 : ℝ) h₀ in l, 0 < h.val := self_mem_nhdsWithin
  filter_upwards [hsmall, hstrong, hpos] with h hh hl hp s p
  obtain ⟨hU, hR, hAs, hd, _, he⟩ := hb (φ p) (hφ p)
    s.val (hSK h.val h.property s.val s.property).1
    (s.val + h.val) (hSK h.val h.property s.val s.property).2 (by linarith)
  refine ⟨hR, hAs, hd, ?_⟩
  obtain ⟨hUl, hul⟩ := hl s p
  have hterm : (h.val + h.val ^ N) *
      ‖finiteChartJetObservation d.cores (m + 2) (φ p) (hφ p)‖ < δ :=
    (mul_le_mul_of_nonneg_left (hinput p)
      (add_nonneg hp.le (pow_nonneg hp.le _))).trans_lt hh
  simp only [add_sub_cancel_left] at he
  calc
    _ ≤ C * (‖finiteChartJetObservation d.cores (m + 2) _ hU -
        finiteChartJetObservation d.cores (m + 2) (φ p) (hφ p)‖ +
        (h.val + h.val ^ N) * ‖finiteChartJetObservation d.cores (m + 2) (φ p) (hφ p)‖) := he
    _ < C * (δ + δ) := mul_lt_mul_of_pos_left (add_lt_add hul hterm) hCpos
    _ = ε := by dsimp only [δ]; field_simp; ring

end HeatParametrix
