/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiniteScalarModelObservation
import RicciFlow.Analysis.Heat.Evolving.NormedNormalParametrix
import RicciFlow.Analysis.Heat.Evolving.NormalCompactInputLimit
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# The actual parametrix in the original intrinsic finite norm

One retained geometric atlas gives the actual original-volume operator,
uniform Cm bounds, and strong diagonal convergence uniform over compact
sets of original Cm inputs and compact base times.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

omit [CompactSpace M] in
private theorem intrinsicNorm_congr (q : SmoothRiemannianMetric I M) (m : ℕ)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) m f) (hh : ContMDiff I 𝓘(ℝ, ℝ) m h)
    (he : f = h) : finiteCovariantNorm q m f hf = finiteCovariantNorm q m h hh := by
  subst h
  rfl

/-- The actual finite parametrix operator integrates against the original
metric at the earlier time, with the original intrinsic normal formula. -/
def intrinsicNormalOperator (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ)
    (N : ℕ) (s t : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  ∫ y, intrinsicNormalParametrix g ψ D ρ N s (t, y, x) * f y
    ∂riemannianVolumeMeasure (I := I) (M := M) (g s)

/-- The constructed Euclidean-model operator is exactly the original integral. -/
theorem normalParametrixOperator_modelChange (e : E ≃L[ℝ] F)
    (g : ℝ → SmoothRiemannianMetric I M)
    (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ)
    (N : ℕ) (s t : ℝ) (f : M → ℝ) :
    normalParametrixOperator (fun r => modelChangeMetric e (g r)) ψ D ρ N s t f =
      intrinsicNormalOperator g ψ D ρ N s t f := by
  funext x
  simp only [normalParametrixOperator, intrinsicNormalOperator, normalParametrix_modelChange,
    modelChangeMetric_volume]

/-- The genuine original-volume parametrix has a uniform bound in the
fixed-background intrinsic Cm norm. Constants precede all actual Cm inputs
and positive-gap pairs in the fixed compact time set. -/
theorem intrinsicNormalOperator_uniform_bound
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
    (N m : ℕ) {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hCO : C ⊆ O ×ˢ O) :
    ∃ A > 0, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) m f,
      ∀ p ∈ C, p.1 < p.2 →
      (∀ x : M, Integrable (fun y =>
        intrinsicNormalParametrix g d.coefficients d.domain d.radius N p.1 (p.2, y, x) * f y)
          (riemannianVolumeMeasure (I := I) (M := M) (g p.1))) ∧
      ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
        (intrinsicNormalOperator g d.coefficients d.domain d.radius N p.1 p.2 f),
        finiteCovariantNorm q₀ m _ hU ≤ A * finiteCovariantNorm q₀ m f hf := by
  let J := I.transContinuousLinearEquiv e
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQJ := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  obtain ⟨A, B, hA, _, h⟩ := d.global_bounds b G hO₀
    (modelChangeMetric_contMDiffOn e g O₀ hg) Q hQJ hO hOO₀ N m hC hCO
  obtain ⟨D, hD, hd⟩ := exists_intrinsicNorm_modelObservation_equivalence q₀ e d.cores d.cover m
  refine ⟨D * A * D, mul_pos (mul_pos hD (zero_lt_one.trans_le hA)) hD, ?_⟩
  intro f hf p hp hst
  have hfJ := scalarContMDiff_modelChange e m hf
  obtain ⟨hi, hUJ, _, hu, _⟩ := h f hfJ p hp hst
  have he := normalParametrixOperator_modelChange e g d.coefficients d.domain d.radius
    N p.1 p.2 f
  have hUI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr hUJ
  have hU := he ▸ hUI
  refine ⟨?_, hU, ?_⟩
  · intro x
    simpa only [G, normalParametrix_modelChange, modelChangeMetric_volume] using (hi x).1
  · have hh := (hd _ hUI hUJ).1
    have hfbound := (hd f hf hfJ).2
    calc
      _ = finiteCovariantNorm q₀ m _ hUI := (intrinsicNorm_congr q₀ m hUI hU he).symm
      _ ≤ D * ‖finiteChartJetObservation d.cores m _ hUJ‖ := hh
      _ ≤ D * (A * ‖finiteChartJetObservation d.cores m f hfJ‖) :=
        mul_le_mul_of_nonneg_left hu hD.le
      _ ≤ D * (A * (D * finiteCovariantNorm q₀ m f hf)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfbound (zero_le_one.trans hA)) hD.le
      _ = _ := by ring

/-- Strong diagonal convergence uses actual original Cm inputs, uniformly
on any compact input set and compact base-time set. The norm is the original
fixed-background intrinsic norm, with no extra derivative on the input. -/
theorem intrinsicNormalOperator_compact_input_limit
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ}
    (hO : IsOpen O) (hOO₀ : O ⊆ O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) {S : Set ℝ} [CompactSpace S] {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hSO : ∀ h ∈ Icc (0 : ℝ) h₀, ∀ s ∈ S, s ∈ O ∧ s + h ∈ O)
    {P : Type*} (f : P → IntrinsicScalarSpace q₀ m) (hf : IsCompact (range f)) :
    ∀ ε > 0, ∀ᶠ h : Icc (0 : ℝ) h₀ in
        𝓝[{h : Icc (0 : ℝ) h₀ | 0 < h.val}] ⟨0, ⟨le_rfl, hh₀.le⟩⟩,
      ∀ s : S, ∀ p : P, ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
        (intrinsicNormalOperator g d.coefficients d.domain d.radius N
          s.val (s.val + h.val) (f p)),
        finiteCovariantNorm q₀ m
          (intrinsicNormalOperator g d.coefficients d.domain d.radius N
            s.val (s.val + h.val) (f p) - f p)
          (hU.sub (IntrinsicScalarSpace.contMDiff q₀ m (f p))) < ε := by
  let J := I.transContinuousLinearEquiv e
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  let : T2Space (TangentBundle J M) := FiberBundle.totalSpace_t2Space
  let L := modelObservationCLM q₀ e m d.cores d.cover
  have hc : IsCompact (range (fun p => L (f p))) := by
    change IsCompact (range (L ∘ f))
    rw [range_comp]
    exact hf.image L.continuous
  have hfJ (p : P) := scalarContMDiff_modelChange e m
    (IntrinsicScalarSpace.contMDiff q₀ m (f p))
  have hlim := d.compact_input_limit b G (modelChangeMetric_contMDiffOn e g O₀ hg)
    Q hO hOO₀ N m hh₀ hSO (fun p => (f p : M → ℝ)) hfJ hc
  obtain ⟨D, hD, hd⟩ := exists_intrinsicNorm_modelObservation_equivalence q₀ e d.cores d.cover m
  intro ε hε
  filter_upwards [hlim (ε / D) (div_pos hε hD)] with h hh s p
  obtain ⟨hUJ, hn⟩ := hh s p
  have he := normalParametrixOperator_modelChange e g d.coefficients d.domain d.radius
    N s.val (s.val + h.val) (f p)
  have hUI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr hUJ
  have hU := he ▸ hUI
  refine ⟨hU, ?_⟩
  have hb := (hd _ (hUI.sub (IntrinsicScalarSpace.contMDiff q₀ m (f p)))
    (hUJ.sub (hfJ p))).1
  have heobs := finiteChartJetObservation_sub d.cores m
    (normalParametrixOperator G d.coefficients d.domain d.radius N s.val (s.val + h.val) (f p))
    (f p) hUJ (hfJ p)
  have hb' := hb.trans_eq (congrArg (fun u : FiniteChartJetSpace d.cores m => D * ‖u‖) heobs)
  have hsmall := mul_lt_mul_of_pos_left hn hD
  have hc : D * (ε / D) = ε := by field_simp
  rw [hc] at hsmall
  have hh := hb'.trans_lt hsmall
  have heN := intrinsicNorm_congr q₀ m
    (hUI.sub (IntrinsicScalarSpace.contMDiff q₀ m (f p)))
    (hU.sub (IntrinsicScalarSpace.contMDiff q₀ m (f p)))
    (congrArg (fun u : M → ℝ => u - (f p : M → ℝ)) he)
  rw [heN] at hh
  exact hh

end HeatParametrix
