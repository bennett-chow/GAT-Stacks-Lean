/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixGenerator

/-!
# Compact-input limits of the original intrinsic parametrix generator

The actual later-time derivative converges to the actual original initial
generator uniformly in compact base times and compact C(m+2) input sets.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual intrinsic derivative converges to the original initial
generator, uniformly over compact base times and compact original C(m+2)
inputs. The finite residual order retains the requirement N at least one. -/
theorem intrinsicNormalCurve_compact_generator_limit
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ}
    (hO₀ : IsOpen O₀) (hO : IsOpen O) (hOO₀ : O ⊆ O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (O₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    {K : Set ℝ} (hK : IsCompact K) (hcK : Convex ℝ K) (hKO : K ⊆ O)
    (N m : ℕ) (hN : 1 ≤ N) {S : Set ℝ} [CompactSpace S] {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSK : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ S, s ∈ K ∧ s + h ∈ K)
    {P : Type*} (f : P → IntrinsicScalarSpace q₀ (m + 2)) (hf : IsCompact (range f)) :
    ∀ ε > 0, ∀ᶠ h : Icc (0 : ℝ) h₀ in
        𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩,
      ∀ s : S, ∀ p : P,
      ∃ hR : ContMDiff I 𝓘(ℝ, ℝ) m
        (laplacianSubPotential (g (s.val + h.val)) (Q (s.val + h.val))
          (intrinsicNormalOperator g d.coefficients d.domain d.radius N
            s.val (s.val + h.val) (f p)) +
          intrinsicResidualOperator g Q d.coefficients d.domain d.radius N
            s.val (s.val + h.val) (f p)),
      ∃ hAs : ContMDiff I 𝓘(ℝ, ℝ) m (laplacianSubPotential (g s.val) (Q s.val) (f p)),
        HasDerivAt (intrinsicNormalCurve q₀ e b g Q hO d N m s.val (f p)
          (IntrinsicScalarSpace.contMDiff q₀ (m + 2) (f p)).continuous)
          (show IntrinsicScalarSpace q₀ m from (⟨_, hR⟩ : C^m⟮I, M; ℝ⟯)) (s.val + h.val) ∧
        finiteCovariantNorm q₀ m
          (laplacianSubPotential (g (s.val + h.val)) (Q (s.val + h.val))
            (intrinsicNormalOperator g d.coefficients d.domain d.radius N
              s.val (s.val + h.val) (f p)) +
            intrinsicResidualOperator g Q d.coefficients d.domain d.radius N
              s.val (s.val + h.val) (f p) -
            laplacianSubPotential (g s.val) (Q s.val) (f p)) (hR.sub hAs) < ε := by
  let J := I.transContinuousLinearEquiv e
  let G := fun r => modelChangeMetric e (g r)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQJ := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  let L := modelObservationCLM q₀ e (m + 2) d.cores d.cover
  have hc : IsCompact (range (fun p => L (f p))) := by
    change IsCompact (range (L ∘ f))
    rw [range_comp]
    exact hf.image L.continuous
  have hfJ (p : P) := scalarContMDiff_modelChange e (m + 2)
    (IntrinsicScalarSpace.contMDiff q₀ (m + 2) (f p))
  have hl := d.compact_input_generator_limit b G hO₀
    (modelChangeMetric_contMDiffOn e g O₀ hg) Q hQJ hO hOO₀ hK hcK hKO N m hN
    hh₀ hSK (fun p => (f p : M → ℝ)) hfJ hc
  obtain ⟨D, hD, hd⟩ := exists_intrinsicNorm_modelObservation_equivalence q₀ e d.cores d.cover m
  intro ε hε
  have hpos : ∀ᶠ h : Icc (0 : ℝ) h₀ in
      𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩, 0 < h.val :=
    self_mem_nhdsWithin
  filter_upwards [hl (ε / D) (div_pos hε hD), hpos] with h hh hp s p
  obtain ⟨hRJ, hAsJ, _, hn⟩ := hh s p
  have hst : s.val < s.val + h.val := by linarith
  have ht : s.val + h.val ∈ O := hKO (hSK h.val h.property s.val s.property).2
  have hfI := IntrinsicScalarSpace.contMDiff q₀ (m + 2) (f p)
  obtain ⟨hR, hder⟩ := intrinsicNormalCurve_hasDerivAt q₀ e b g Q hO d N m
    s.val (f p) hfI.continuous ht hst
  have hRI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr hRJ
  have hAsI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr hAsJ
  have heR := normalGenerator_modelChange e b g Q hO d N ht hst (f p) hfI.continuous
  have heA := laplacianSubPotential_modelChange e (g s.val) (Q s.val) (hfI.of_le (by simp))
  have hAs := heA ▸ hAsI
  refine ⟨hR, hAs, hder, ?_⟩
  have hb := (hd _ (hRI.sub hAsI) (hRJ.sub hAsJ)).1
  have heobs := finiteChartJetObservation_sub d.cores m _ _ hRJ hAsJ
  have hb' := hb.trans_eq (congrArg (fun u : FiniteChartJetSpace d.cores m => D * ‖u‖) heobs)
  have hsmall := mul_lt_mul_of_pos_left hn hD
  have hcε : D * (ε / D) = ε := by field_simp
  rw [hcε] at hsmall
  have hresult := hb'.trans_lt hsmall
  have heN := finiteCovariantNorm_congr q₀ m (hRI.sub hAsI) (hR.sub hAs)
    (congrArg₂ (fun u v : M → ℝ => u - v) heR heA)
  rw [heN] at hresult
  exact hresult

end HeatParametrix
