/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicCorrectedKernel
import RicciFlow.Analysis.Heat.Evolving.NormalResidualVolterra

/-! # The original signed residual series and its actual Volterra equation -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
open RicciFlow.Analysis.Heat.Evolving
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual original residual iterates are absolutely summable at every
pair of endpoints in the closed coefficient slab. -/
theorem intrinsicResidualIterate_summable_norm
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    {N : ℕ} (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    (p q : ℝ × M) (hp : p.1 ∈ Icc a z) (hq : q.1 ∈ Icc a z) :
    Summable (fun n : ℕ => ‖leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
      (intrinsicNormalResidual g Q d.coefficients d.domain d.radius N) n p q‖) := by
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQG := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  have hNF : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ F : ℝ) / 2 := by
    simpa only [← e.toLinearEquiv.finrank_eq] using hN
  have h := d.residualIterate_summable_norm b (modelChangeMetric e q₀) G hJ₀ hJ
    (modelChangeMetric_contMDiffOn e g J₀ hg) Q hQG hNF hKJ hJJ₀ p q hp hq
  apply h.congr
  intro n
  rw [normalResidualIterate_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀ n p q hp hq]

/-- The genuine alternating original residual series converges uniformly on
the entire closed endpoint slab, including its causal zero face. -/
theorem intrinsicResidualResolvent_uniform_convergence
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    {N : ℕ} (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : TendstoUniformlyOn (fun k => fun w : (ℝ × M) × (ℝ × M) =>
      ∑ n ∈ Finset.range k, (-1 : ℝ) ^ (n + 1) *
        leftKernelIterate (riemannianSpacetimeMeasure q₀ g a z)
          (intrinsicNormalResidual g Q d.coefficients d.domain d.radius N) n w.1 w.2)
      (Function.uncurry
        (intrinsicNormalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z))
      atTop ((Icc a z ×ˢ univ) ×ˢ (Icc a z ×ˢ univ)) := by
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQG := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  have hNF : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ F : ℝ) / 2 := by
    simpa only [← e.toLinearEquiv.finrank_eq] using hN
  have h := d.residualResolvent_tendstoUniformlyOn b (modelChangeMetric e q₀) G hJ₀ hJ
    (modelChangeMetric_contMDiffOn e g J₀ hg) Q hQG hNF hKJ hJJ₀
  apply (h.congr ?_).congr_right
  · intro w hw
    exact (normalResidualResolvent_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
      w.1 w.2 hw.1.1 hw.2.1)
  · filter_upwards [] with k w hw
    apply Finset.sum_congr rfl
    intro n _
    rw [normalResidualIterate_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
      n w.1 w.2 hw.1.1 hw.2.1]

/-- The original differential residual and its actual alternating correction
satisfy E+F+E*F=0 using exactly the original intermediate volume and time integral. -/
theorem intrinsicResidualResolvent_volterra
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    {N : ℕ} (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s ≤ t) (y x : M) :
    intrinsicNormalResidual g Q d.coefficients d.domain d.radius N (t, x) (s, y) +
      intrinsicNormalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
        (t, x) (s, y) +
      intrinsicResidualPotential g Q d.coefficients d.domain d.radius N s t
        (fun r v => intrinsicNormalResidualResolvent q₀ g Q
          d.coefficients d.domain d.radius N a z (r, v) (s, y)) x = 0 := by
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQG := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  have hNF : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ F : ℝ) / 2 := by
    simpa only [← e.toLinearEquiv.finrank_eq] using hN
  have h := d.residualResolvent_volterra b (modelChangeMetric e q₀) G hJ₀ hJ
    (modelChangeMetric_contMDiffOn e g J₀ hg) Q hQG hNF hKJ hJJ₀ hs ht hst y x
  dsimp only [G] at h
  rw [normalResidualKernel_modelAtlas_eq e b g Q hJ d N (t, x) (s, y) (hKJ ht),
    normalResidualResolvent_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
      (t, x) (s, y) ht hs,
    normalResidualCorrectionPotential_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
      hs ht hst y] at h
  exact h

end HeatParametrix
