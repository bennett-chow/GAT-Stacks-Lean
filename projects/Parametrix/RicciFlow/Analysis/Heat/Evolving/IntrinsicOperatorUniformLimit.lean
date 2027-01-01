/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixOperators
import RicciFlow.Analysis.Normed.Group.ActionContinuity

/-! # The actual intrinsic strong limit uniform in both endpoint times -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
open RicciFlow.Analysis
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The finite-parametrix action converges strongly in the original intrinsic
Cm norm, uniformly over compact initial times and all sufficiently small
positive gaps. Exactly m input derivatives suffice for this strong limit. -/
theorem intrinsicNormalOperator_uniform_initial_limit
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ}
    (hO : IsOpen O) (hOO₀ : O ⊆ O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) {S : Set ℝ} (hS : IsCompact S) (hSO : S ⊆ O)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ S, ∀ t : ℝ, s < t → t - s < δ →
      ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
        (intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f),
        finiteCovariantNorm q₀ m
          (intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f - f)
          (hU.sub hf) < ε := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨h₀, hh₀, hstay⟩ := exists_uniform_positive_time_increment hS hO hSO
  let f₀ : IntrinsicScalarSpace q₀ m := (⟨f, hf⟩ : C^m⟮I, M; ℝ⟯)
  have hc : IsCompact (range (fun _ : Unit => f₀)) := (finite_range _).isCompact
  intro ε hε
  let G (h : ℝ) (s : S) : Prop :=
    ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
      (intrinsicNormalOperator g d.coefficients d.domain d.radius N s.val (s.val + h) f),
      finiteCovariantNorm q₀ m
        (intrinsicNormalOperator g d.coefficients d.domain d.radius N s.val (s.val + h) f - f)
        (hU.sub hf) < ε
  have hl := intrinsicNormalOperator_compact_input_limit q₀ e b g hO hOO₀ hg Q d N m
    hh₀ hstay (fun _ : Unit => f₀) hc ε hε
  have hl' : ∀ᶠ h : Icc (0 : ℝ) h₀ in
      𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩, ∀ s, G h.val s := by
    filter_upwards [hl] with h hh s
    exact hh s ()
  obtain ⟨δ, hδ, hd⟩ := exists_delta_of_eventually_pos_Icc hh₀ G hl'
  refine ⟨δ, hδ, fun s hs t hst hgap => ?_⟩
  have h := hd (t - s) (sub_pos.mpr hst) hgap ⟨s, hs⟩
  have he : s + (t - s) = t := by ring
  simpa only [G, he] using h

end HeatParametrix
