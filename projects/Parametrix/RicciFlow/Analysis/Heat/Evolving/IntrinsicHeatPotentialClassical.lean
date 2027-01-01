/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicHeatPotentialFormula

/-!
# Classical heat potentials in the actual original intrinsic norm

Actual original potentials are continuous in Cm+2 and C1 in Cm. The
Duhamel derivative is retained within both endpoints of the closed slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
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
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual original heat potential is continuous in intrinsic Cm+2 and
C1 in intrinsic Cm. Its actual differential Duhamel right side is the
derivative within the whole closed slab, including both endpoints. -/
theorem intrinsicHeatPotential_C1_duhamel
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
    (N m : ℕ) (hN : 1 ≤ N) {a z : ℝ} (haz : a < z) (hKO : Icc a z ⊆ O)
    (f : ℝ → IntrinsicScalarSpace q₀ (m + 2)) (hf : ContinuousOn f (Icc a z)) :
    let V := fun t => intrinsicHeatPotential g d.coefficients d.domain d.radius N a t
      (fun r => f r)
    let R := fun t => (f t : M → ℝ) + laplacianSubPotential (g t) (Q t) (V t) +
      intrinsicResidualPotential g Q d.coefficients d.domain d.radius N a t (fun r => f r)
    ∃ hV : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (V t),
      ContinuousOn (intrinsicScalarFamily q₀ (m + 2) (Icc a z) V hV) (Icc a z) ∧
      ∃ hR : ∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) m (R t),
        ContinuousOn (intrinsicScalarFamily q₀ m (Icc a z) R hR) (Icc a z) ∧
        ContDiffOn ℝ 1 (intrinsicScalarFamily q₀ m (Icc a z) V
          (fun t ht => (hV t ht).of_le (by simp))) (Icc a z) ∧
        ∀ t ∈ Icc a z, HasDerivWithinAt (intrinsicScalarFamily q₀ m (Icc a z) V
          (fun t ht => (hV t ht).of_le (by simp)))
          (intrinsicScalarFamily q₀ m (Icc a z) R hR t) (Icc a z) t := by
  let G := fun r => modelChangeMetric e (g r)
  let Φ := e.toTransContinuousLinearEquiv (n := (∞ : ℕ∞ω)) I M
  have hΦ : ∀ x, Φ x = x := fun _ => rfl
  have hQJ := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (by intro p; exact Prod.ext rfl (hΦ p.2)) le_rfl).mp hQ
  let f₀ : ℝ → M → ℝ := fun r => f r
  let hfJ (r : ℝ) (_hr : r ∈ Icc a z) :=
    scalarContMDiff_modelChange e (m + 2) (IntrinsicScalarSpace.contMDiff q₀ (m + 2) (f r))
  have hc : Continuous (fun r : Icc a z =>
      finiteChartJetObservation d.cores (m + 2) (f₀ r.val) (hfJ r.val r.property)) := by
    have hh := (modelObservationCLM q₀ e (m + 2) d.cores d.cover).continuous
      |>.comp_continuousOn hf
    exact hh.comp_continuous continuous_subtype_val (fun r => r.property)
  obtain ⟨hVJ, hcVJ, hRJ, hcRJ, hC1, hdJ⟩ := d.heatPotential_C1_duhamel b G hO₀
    (modelChangeMetric_contMDiffOn e g O₀ hg) Q hQJ hO hOO₀ N m hN haz hKO f₀ hfJ hc
  let V := fun t => intrinsicHeatPotential g d.coefficients d.domain d.radius N a t f₀
  let R := fun t => f₀ t + laplacianSubPotential (g t) (Q t) (V t) +
    intrinsicResidualPotential g Q d.coefficients d.domain d.radius N a t f₀
  have heV (t : ℝ) : d.heatPotential b G Q N a t f₀ = V t :=
    heatPotential_modelChange e b g Q d N a t f₀
  have hVI (t : ℝ) (ht : t ∈ Icc a z) : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (V t) := by
    have hh := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr (hVJ t ht)
    exact hh.congr (fun x => (congrFun (heV t) x).symm)
  have heR (t : ℝ) (ht : t ∈ Icc a z) :
      f₀ t + laplacianSubPotential (G t) (Q t) (d.heatPotential b G Q N a t f₀) +
        d.residualPotential b G Q N a t f₀ = R t := by
    rw [heV t, laplacianSubPotential_modelChange e (g t) (Q t)
      ((hVI t ht).of_le (by simp)), residualPotential_modelChange e b g Q hO d N ht.1
        (hKO ht) f₀]
  have hRI (t : ℝ) (ht : t ∈ Icc a z) : ContMDiff I 𝓘(ℝ, ℝ) m (R t) := by
    have hh := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr (hRJ t ht)
    exact hh.congr (fun x => (congrFun (heR t ht) x).symm)
  let Vm := intrinsicScalarFamily q₀ m (Icc a z) V
    (fun t ht => (hVI t ht).of_le (by simp))
  let Rm := intrinsicScalarFamily q₀ m (Icc a z) R hRI
  have eV2 (t : ℝ) := modelObservation_intrinsicScalarFamily_congr q₀ e (m + 2) d.cores
    d.cover (Icc a z) V (fun t => d.heatPotential b G Q N a t f₀) hVI hVJ
    (fun t _ => (heV t).symm) t
  have eVm (t : ℝ) := modelObservation_intrinsicScalarFamily_congr q₀ e m d.cores
    d.cover (Icc a z) V (fun t => d.heatPotential b G Q N a t f₀)
    (fun t ht => (hVI t ht).of_le (by simp))
    (fun t ht => (hVJ t ht).of_le (by simp)) (fun t _ => (heV t).symm) t
  have eRm (t : ℝ) := modelObservation_intrinsicScalarFamily_congr q₀ e m d.cores
    d.cover (Icc a z) R _ hRI hRJ (fun t ht => (heR t ht).symm) t
  have hcV2 : ContinuousOn (intrinsicScalarFamily q₀ (m + 2) (Icc a z) V hVI) (Icc a z) := by
    have emb := modelObservationCLM_isUniformEmbedding q₀ e (m + 2) d.cores d.cover
    have he := emb.isEmbedding.isInducing
    apply he.continuousOn_iff.mpr
    exact hcVJ.congr (fun t _ => eV2 t)
  have hcVm : ContinuousOn Vm (Icc a z) := by
    have emb := modelObservationCLM_isUniformEmbedding q₀ e m d.cores d.cover
    have he := emb.isEmbedding.isInducing
    apply he.continuousOn_iff.mpr
    exact hC1.continuousOn.congr (fun t _ => eVm t)
  have hcRm : ContinuousOn Rm (Icc a z) := by
    have emb := modelObservationCLM_isUniformEmbedding q₀ e m d.cores d.cover
    have he := emb.isEmbedding.isInducing
    apply he.continuousOn_iff.mpr
    exact hcRJ.congr (fun t _ => eRm t)
  have hd (t : ℝ) (ht : t ∈ Icc a z) : HasDerivWithinAt Vm (Rm t) (Icc a z) t := by
    apply (hasDerivWithinAt_modelObservation_iff q₀ e m d.cores d.cover Vm (Rm t) ht).mpr
    have ev : (fun s => modelObservationCLM q₀ e m d.cores d.cover (Vm s)) =
        finiteChartJetFamily d.cores m (Icc a z) (fun t => d.heatPotential b G Q N a t f₀)
          (fun t ht => (hVJ t ht).of_le (by simp)) := funext eVm
    rw [ev, eRm t, finiteChartJetFamily_eq d.cores m (Icc a z) _ hRJ ht (hRJ t ht)]
    exact hdJ t ht
  refine ⟨hVI, hcV2, hRI, hcRm, ?_, hd⟩
  exact RicciFlow.Analysis.Calculus.contDiffOn_one_Icc_of_continuous_derivative
    haz hcVm hcRm (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))

end HeatParametrix
