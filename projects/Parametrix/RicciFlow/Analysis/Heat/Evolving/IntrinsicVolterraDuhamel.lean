/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicCorrectedKernel
import RicciFlow.Analysis.Heat.Evolving.NormalResidualResolventSpatial
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialPointwise

/-! # The genuine signed Duhamel law for the original Volterra correction -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold
open RicciFlow.Geometry.Operator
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

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The actual original correction is a genuine time integral and has the
positive endpoint source F in its Duhamel derivative. The derivative holds
within the full closed slab, including both time faces. -/
theorem intrinsicCorrectionPotential_classical_duhamel
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    {N : ℕ} (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s : ℝ} (hs : s ∈ Icc a z) (hsz : s < z) (y : M) :
    let f := fun r v => intrinsicNormalResidualResolvent q₀ g Q
      d.coefficients d.domain d.radius N a z (r, v) (s, y)
    let V := fun t => intrinsicHeatPotential g d.coefficients d.domain d.radius N s t f
    (∀ r ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) 2 (f r)) ∧
    (∀ t ∈ Icc s z, ∀ x, IntervalIntegrable (fun r =>
      intrinsicNormalOperator g d.coefficients d.domain d.radius N r t (f r) x) volume s t) ∧
    (∀ t ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) 2 (V t)) ∧
    ∀ t ∈ Icc s z, ∀ x, HasDerivWithinAt (fun r => V r x)
      (f t x + laplacianSubPotential (g t) (Q t) (V t) x +
        intrinsicResidualPotential g Q d.coefficients d.domain d.radius N s t f x) (Icc s z) t := by
  let G := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, I.transContinuousLinearEquiv e⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQG := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  have hG := modelChangeMetric_contMDiffOn e g J₀ hg
  have hNF : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ F : ℝ) / 2 := by
    simpa only [← e.toLinearEquiv.finrank_eq] using hN
  have hN1 : 1 ≤ N := by
    have hn : (0 : ℝ) < N := by
      have hd : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
      linarith
    have hn' : 0 < N := by exact_mod_cast hn
    omega
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  let fJ := fun r v => normalResidualResolvent (modelChangeMetric e q₀) G Q
    d.coefficients d.domain d.radius N a z (r, v) (s, y)
  let f := fun r v => intrinsicNormalResidualResolvent q₀ g Q
    d.coefficients d.domain d.radius N a z (r, v) (s, y)
  let V := fun t => intrinsicHeatPotential g d.coefficients d.domain d.radius N s t f
  obtain ⟨hF, hcF⟩ := d.residualResolvent_spatial_observations b (modelChangeMetric e q₀)
    G hJ₀ hJ hG Q hQG (m := 2) hNF hKJ hJJ₀
  have hfJ : ∀ r ∈ Icc s z, ContMDiff (I.transContinuousLinearEquiv e) 𝓘(ℝ, ℝ) 2 (fJ r) :=
    fun r hr => hF (⟨r, hsub hr⟩, (⟨s, hs⟩, y))
  have hcJ : Continuous (fun r : Icc s z => finiteChartJetObservation d.cores 2
      (fJ r.val) (hfJ r.val r.property)) :=
    hcF.comp ((continuous_subtype_val.subtype_mk (fun r : Icc s z => hsub r.property)).prodMk
      (continuous_const (y := ((⟨s, hs⟩ : Icc a z), y))))
  obtain ⟨hVJ, hdJ⟩ := d.heatPotential_pointwise_duhamel b G hJ₀ hG Q hQG hJ hJJ₀
    N 0 hN1 hsz (hsub.trans hKJ) fJ hfJ hcJ
  have heV (t : ℝ) (ht : t ∈ Icc s z) : d.heatPotential b G Q N s t fJ = V t :=
    normalCorrectionPotential_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
      hs (hsub ht) ht.1 y
  have hVI (t : ℝ) (ht : t ∈ Icc s z) : ContMDiff I 𝓘(ℝ, ℝ) 2 (V t) := by
    have h := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr (hVJ t ht)
    exact h.congr (fun x => (congrFun (heV t ht) x).symm)
  have hFI (r : ℝ) (hr : r ∈ Icc s z) : ContMDiff I 𝓘(ℝ, ℝ) 2 (f r) := by
    have h := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr (hfJ r hr)
    apply h.congr
    intro x
    exact (normalResidualResolvent_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
      (r, x) (s, y) (hsub hr) hs).symm
  refine ⟨hFI, ?_, hVI, ?_⟩
  · intro t ht x
    have hi := (d.heatPotential_regular_and_jets b G hJ₀ hG Q hJ hJJ₀ N 2
      (hsub.trans hKJ) ht fJ hfJ hcJ).1 x
    apply hi.congr
    intro r hr
    rw [uIoc_of_le ht.1] at hr
    have hr' : r ∈ Icc a z := hsub ⟨hr.1.le, hr.2.trans ht.2⟩
    change normalParametrixOperator (fun v => modelChangeMetric e (g v))
      d.coefficients d.domain d.radius N r t (fJ r) x =
        intrinsicNormalOperator g d.coefficients d.domain d.radius N r t (f r) x
    rw [normalParametrixOperator_modelChange]
    apply integral_congr_ae
    filter_upwards with v
    dsimp only [fJ, G, f]
    rw [normalResidualResolvent_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
      (r, v) (s, y) hr' hs]
  · intro t ht x
    have hd := hdJ t ht x
    have hef : fJ t x = f t x :=
      normalResidualResolvent_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
        (t, x) (s, y) (hsub ht) hs
    have heR : d.residualPotential b G Q N s t fJ =
        intrinsicResidualPotential g Q d.coefficients d.domain d.radius N s t f :=
      normalResidualCorrectionPotential_modelChange e b q₀ g hJ₀ hJ hg Q d N hKJ hJJ₀
        hs (hsub ht) ht.1 y
    rw [hef, heV t ht, heR, laplacianSubPotential_modelChange e (g t) (Q t) (hVI t ht)] at hd
    apply hd.congr_of_eventuallyEq _ (congrFun (heV t ht) x).symm
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (congrFun (heV r hr) x).symm

/-- The actual differential operator has the positive Duhamel source:
L(P*F)=F+E*F at every strict interior time pair. -/
theorem intrinsicCorrectionPotential_signed_duhamel
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    {N : ℕ} (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (hst : s < t) (htz : t < z) (y x : M) :
    coefficientHeatOperator g Q
        (fun p => intrinsicHeatPotential g d.coefficients d.domain d.radius N s p.1
          (fun r v => intrinsicNormalResidualResolvent q₀ g Q
            d.coefficients d.domain d.radius N a z (r, v) (s, p.2.1)) p.2.2) (t, y, x) =
      intrinsicNormalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
        (t, x) (s, y) +
      intrinsicResidualPotential g Q d.coefficients d.domain d.radius N s t
        (fun r v => intrinsicNormalResidualResolvent q₀ g Q
          d.coefficients d.domain d.radius N a z (r, v) (s, y)) x := by
  have hd := (intrinsicCorrectionPotential_classical_duhamel e b q₀ g hJ₀ hJ hg Q hQ d
    hN hKJ hJJ₀ hs (hst.trans htz) y).2.2.2 t ⟨hst.le, htz.le⟩ x
  have he := (hd.hasDerivAt (Icc_mem_nhds hst htz)).deriv
  dsimp only [coefficientHeatOperator]
  rw [he]
  dsimp only [laplacianSubPotential]
  ring

/-- The inner spatial convolution is genuinely integrable at each positive
integration gap; together with the time-integrability theorem this justifies
the original iterated convolution without a totalized-integral shortcut. -/
theorem intrinsicCorrectionPotential_spatial_integrable
    (e : E ≃L[ℝ] F) (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q J₀ J)
    {N : ℕ} (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s r t : ℝ} (hs : s ∈ Icc a z) (hsr : s ≤ r) (hrt : r < t) (ht : t ≤ z)
    (y x : M) :
    Integrable (fun v => intrinsicNormalParametrix g d.coefficients d.domain d.radius N
      r (t, v, x) * intrinsicNormalResidualResolvent q₀ g Q
        d.coefficients d.domain d.radius N a z (r, v) (s, y))
      (riemannianVolumeMeasure (I := I) (M := M) (g r)) := by
  have hsz : s < z := (hsr.trans_lt hrt).trans_le ht
  have hf := (intrinsicCorrectionPotential_classical_duhamel e b q₀ g hJ₀ hJ hg Q hQ d
    hN hKJ hJJ₀ hs hsz y).1 r ⟨hsr, hrt.le.trans ht⟩
  have hm : ContMDiff I (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) ∞
      (fun v : M => (r, (t, v, x))) :=
    contMDiff_const.prodMk (contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const))
  have hp := (intrinsicNormalParametrix_contMDiffOn_of_modelAtlas e b g d N).comp
    hm.contMDiffOn (fun _ (_ : _ ∈ (univ : Set M)) =>
      ⟨hrt, hKJ ⟨hs.1.trans (hsr.trans hrt.le), ht⟩⟩)
  have hc := (contMDiffOn_univ.mp hp).continuous.mul hf.continuous
  exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)

end HeatParametrix
