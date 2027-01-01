/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectionAction
import RicciFlow.Analysis.Heat.Evolving.NormalResidualConvolution
import RicciFlow.Analysis.IntegralKernel.ContinuousKernelAction

/-!
# Actual Volterra cancellation for continuous initial data

Integrating the original correction in its earlier pole against the fixed
original slice volume produces a genuine finite-smooth forcing. Continuous
initial data require no spatial derivatives. Causality gives the zero initial
forcing and continuous actual spatial observations on the original closed slab.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- The actual correction applied to continuous data cancels the original
residual operator and its own original residual time potential. All product
and spacetime integrability used in the interchange is proved from compact
continuity; no regularity of the input beyond continuity is assumed. -/
theorem NormalParametrixAtlas.correctionAction_volterra
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc a z) (hst : s < t)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x +
      d.correctionAction b q₀ g Q N a z s t φ x +
      d.residualPotential b g Q N s t (fun r => d.correctionAction b q₀ g Q N a z s r φ) x =
      0 := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let Y := Icc a z × M
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g s)
  let μ₀ := riemannianVolumeMeasure (I := I) (M := M) q₀
  let ρ := riemannianSpacetimeDensity q₀ g a z
  let ν := timeSlabMeasure μ₀ a z ρ a z
  let ι := timeSlabEmbedding (M := M) a z
  let R := normalResidualKernel g Q d.coefficients d.domain d.radius N
  let F := normalResidualResolvent q₀ g Q d.coefficients d.domain d.radius N a z
  let A := d.correctionAction b q₀ g Q N a z s
  obtain ⟨V, _, hmass⟩ := exists_riemannianSpacetimeDensity_mass_bound q₀ g hJ₀ hg
    (hKJ.trans hJJ₀)
  let : IsFiniteMeasure ν := timeSlabMeasure_isFiniteMeasure μ₀ a z V ρ
    (measurable_riemannianSpacetimeDensity q₀ g hJ₀ hg (hKJ.trans hJJ₀)) hmass a z
  have hι : Continuous ι := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hR : Continuous (fun r : Y => R (t, x) (ι r)) :=
    ((d.contMDiffOn_residualKernel b g hJ₀ hJ hg Q hQ (q := 0) (N := N)
      (by simpa only [Nat.cast_zero] using hN)).continuousOn).comp_continuous
      (continuous_const.prodMk hι) (fun _ => hKJ ht)
  have hF : Continuous (fun w : Y × M => F (ι w.1) (s, w.2)) :=
    (d.continuousOn_residualResolvent b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀).comp_continuous
      ((hι.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
      (fun w => ⟨⟨w.1.1.property, mem_univ _⟩, ⟨hs, mem_univ _⟩⟩)
  have hA : Continuous (fun r : Y => A r.1.val φ r.2) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (μ := μ) (k := univ) isCompact_univ
    · exact ((hφ.comp continuous_snd).mul hF).continuousOn
    · intro p y _ hy
      exact (hy (mem_univ y)).elim
  have hRA : Integrable (fun r : Y => R (t, x) (ι r) * A r.1.val φ r.2) ν :=
    integrableOn_univ.mp ((hR.mul hA).continuousOn.integrableOn_compact isCompact_univ)
  have hRA' : Integrable (fun r => R (t, x) r * A r.1 φ r.2)
      (riemannianSpacetimeMeasure q₀ g a z) :=
    (integrable_timeSlabMeasure_iff μ₀ a z ρ a z Subset.rfl
      (fun r => R (t, x) r * A r.1 φ r.2)).mp hRA
  have hp : (∫ r : Y, R (t, x) (ι r) * A r.1.val φ r.2 ∂ν) =
      d.residualPotential b g Q N s t (fun r => A r φ) x := by
    refine (integral_timeSlabMeasure μ₀ a z ρ a z Subset.rfl
      (F := ℝ) (fun r => R (t, x) r * A r.1 φ r.2)).trans ?_
    exact d.residualConvolution_eq_potential b q₀ g hJ₀ hg Q N hKJ hJJ₀ hs ht hst.le
      (fun r => A r φ) (fun r hr => d.correctionAction_eq_zero_of_le b q₀ g Q N a z s r φ hr)
      x hRA'
  have he (y : M) : (∫ r : Y, R (t, x) (ι r) * F (ι r) (s, y) ∂ν) =
      -(R (t, x) (s, y) + F (t, x) (s, y)) := by
    rw [integral_timeSlabMeasure μ₀ a z ρ a z Subset.rfl
      (F := ℝ) (fun r => R (t, x) r * F r (s, y))]
    have h := (d.residualResolvent_identity b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
      (t, x) (s, y) ht hs).2
    change R (t, x) (s, y) + F (t, x) (s, y) +
      (∫ r, R (t, x) r * F r (s, y) ∂spacetimeMeasure μ₀ a z ρ) = 0 at h
    linarith
  have hiR : Integrable (fun y => φ y * R (t, x) (s, y)) μ := by
    have hc := hR.comp ((continuous_const (y := (⟨s, hs⟩ : Icc a z))).prodMk continuous_id)
    exact integrableOn_univ.mp ((hφ.mul hc).continuousOn.integrableOn_compact isCompact_univ)
  have hiF : Integrable (fun y => φ y * F (t, x) (s, y)) μ := by
    have hc := hF.comp ((continuous_const (y := ((⟨t, ht⟩, x) : Y))).prodMk continuous_id)
    exact integrableOn_univ.mp ((hφ.mul hc).continuousOn.integrableOn_compact isCompact_univ)
  have hv : d.residualPotential b g Q N s t (fun r => A r φ) x =
      -((∫ y, φ y * R (t, x) (s, y) ∂μ) + A t φ x) := by
    rw [← hp]
    change (∫ r, R (t, x) (ι r) * (∫ y, φ y * F (ι r) (s, y) ∂μ) ∂ν) = _
    rw [integral_continuous_kernel_action_swap μ ν _ _ φ hR hF hφ]
    change (∫ y, φ y * (∫ r : Y, R (t, x) (ι r) * F (ι r) (s, y) ∂ν) ∂μ) = _
    simp_rw [he, mul_neg, mul_add]
    rw [integral_neg, integral_add hiR hiF]
    rfl
  have hE : (∫ y, φ y * R (t, x) (s, y) ∂μ) =
      normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    simp only [R, normalResidualKernel, normalCausalResidual, ite_eq_left hst]
    exact mul_comm _ _
  rw [hE] at hv
  change _ + A t φ x + _ = 0
  rw [hv]
  ring

end HeatParametrix
