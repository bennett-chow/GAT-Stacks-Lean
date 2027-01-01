/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixGeneratorError
import RicciFlow.Analysis.Heat.Evolving.NormalCompactInputLimit

/-!
# Compact-input diagonal convergence of the actual parametrix generator

The actual positive-gap generator-plus-residual output converges to the
canonical initial generator, uniformly in the compact base-time set and in
any family of actual inputs with compact C(m+2) observation image.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]

/-- Diagonal convergence is uniform over the fixed base times and compact
images of actual finite-regularity inputs. It is not operator-norm convergence. -/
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
    {T : Set ℝ} (hT : IsCompact T) (hTJ : T ⊆ J) (hconv : Convex ℝ T) (N m : ℕ) (hN : 0 < N)
    {S : Set ℝ} [CompactSpace S] {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hST : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ S, s ∈ T ∧ s + h ∈ T)
    {P : Type*} (φ : P → M → ℝ)
    (hφ : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (φ p))
    (hc : IsCompact (range (fun p => finiteChartJetObservation d.cores (m + 2) (φ p) (hφ p)))) :
    ∀ ε > 0, ∀ᶠ h : Icc (0 : ℝ) h₀ in
        𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩,
      ∀ s : S, ∀ p : P,
        let U := normalParametrixOperator g d.coefficients d.domain d.radius N
          s.val (s.val + h.val) (φ p)
        let W := fun x => scalarGenerator (g (s.val + h.val)) (Q (s.val + h.val)) U x +
          normalResidualOperator g Q d.coefficients d.domain d.radius N
            s.val (s.val + h.val) (φ p) x
        ∃ hW : ContMDiff I 𝓘(ℝ, ℝ) m W,
        ∃ hAs : ContMDiff I 𝓘(ℝ, ℝ) m (scalarGenerator (g s.val) (Q s.val) (φ p)),
          ‖finiteChartJetObservation d.cores m W hW -
            finiteChartJetObservation d.cores m (scalarGenerator (g s.val) (Q s.val) (φ p)) hAs‖
            < ε := by
  obtain ⟨C, hC, herr⟩ := d.generator_error_bound b g hJ₀ hg Q hQ hJ hJJ₀ hT hTJ hconv N m
  have hCp : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨R, hR, hnorm⟩ := hc.isBounded.exists_pos_norm_le
  have hSJ : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ S, s ∈ J ∧ s + h ∈ J :=
    fun h hh s hs => ⟨hTJ (hST h hh s hs).1, hTJ (hST h hh s hs).2⟩
  let l := 𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩
  have hsmall : Tendsto (fun h : Icc (0 : ℝ) h₀ => C * (|h.val| + h.val ^ N) * R) l (𝓝 0) := by
    have hcont : Continuous (fun h : Icc (0 : ℝ) h₀ => C * (|h.val| + h.val ^ N) * R) :=
      (continuous_const.mul (continuous_subtype_val.abs.add
        (continuous_subtype_val.pow N))).mul continuous_const
    have hc₀ : ContinuousAt (fun h : Icc (0 : ℝ) h₀ => C * (|h.val| + h.val ^ N) * R)
        (⟨0, ⟨le_rfl, hh₀.le⟩⟩ : Icc (0 : ℝ) h₀) := hcont.continuousAt
    simpa only [abs_zero, zero_pow hN.ne', zero_add, mul_zero, zero_mul] using
      (hc₀.continuousWithinAt (s := {h : Icc (0 : ℝ) h₀ | 0 < h.val})).tendsto
  intro ε hε
  have hu := d.compact_input_limit b g hg Q hJ hJJ₀ N (m + 2) hh₀ hSJ φ hφ hc
    (ε / (2 * C)) (div_pos hε (mul_pos (by norm_num) hCp))
  have he := hsmall.eventually (gt_mem_nhds (half_pos hε))
  have hpos : ∀ᶠ h : Icc (0 : ℝ) h₀ in l, 0 < h.val := self_mem_nhdsWithin
  filter_upwards [hu, he, hpos] with h hU hsmall hpos s p
  obtain ⟨hUs, hUlim⟩ := hU s p
  obtain ⟨hUe, hW, hAs, hb⟩ := herr (φ p) (hφ p) s.val (hST _ h.property _ s.property).1
    (s.val + h.val) (hST _ h.property _ s.property).2 (by linarith)
  refine ⟨hW, hAs, ?_⟩
  have hfirst : C * ‖finiteChartJetObservation d.cores (m + 2)
      (normalParametrixOperator g d.coefficients d.domain d.radius N
        s.val (s.val + h.val) (φ p)) hUe -
      finiteChartJetObservation d.cores (m + 2) (φ p) (hφ p)‖ < ε / 2 := by
    have hh := mul_lt_mul_of_pos_left hUlim hCp
    convert hh using 1
    field_simp
  have hsecond : C * (|s.val + h.val - s.val| + (s.val + h.val - s.val) ^ N) *
      ‖finiteChartJetObservation d.cores (m + 2) (φ p) (hφ p)‖ < ε / 2 := by
    simp only [add_sub_cancel_left]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hnorm _ (mem_range_self p)) ?_) hsmall
    exact mul_nonneg hCp.le (add_nonneg (abs_nonneg _) (pow_nonneg hpos.le N))
  linarith

end HeatParametrix
