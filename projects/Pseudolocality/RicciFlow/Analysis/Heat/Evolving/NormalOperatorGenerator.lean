/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.CompactManifoldDerivatives
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlas
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorBound
import RicciFlow.Analysis.Heat.Evolving.NormalResidualIntegral

/-!
# The actual parametrix generator at a positive time gap

For one retained geometric atlas and each continuous input, the actual
parametrix integral is jointly smooth in later time and output. Its pointwise
time derivative is the canonical generator plus the actual residual operator.
The earlier-time measure and input are held fixed. No diagonal estimate or
Banach-valued jet derivative is claimed in this module.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Integration
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem NormalParametrixAtlas.smooth_kernel_fixed_earlier
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) (s : ℝ) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × M) × M =>
        normalParametrix g d.coefficients d.domain d.radius N s (z.1.1, z.2, z.1.2))
      (((J ∩ Ioi s) ×ˢ univ) ×ˢ univ) := by
  have h := contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base d.radius N
    d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero
  exact h.comp (contMDiffOn_const.prodMk
    ((contMDiff_fst.comp contMDiff_fst).contMDiffOn.prodMk
      (contMDiffOn_snd.prodMk (contMDiff_snd.comp contMDiff_fst).contMDiffOn)))
    (fun z hz => ⟨hz.1.1.2, d.full_base _ hz.1.1.1 _⟩)

/-- The actual parametrix integral is jointly smooth in later time and output,
at fixed earlier time, for every continuous input. -/
theorem NormalParametrixAtlas.contMDiffOn_operator_fixed_earlier
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (s : ℝ) (φ : M → ℝ) (hφ : Continuous φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M =>
        normalParametrixOperator g d.coefficients d.domain d.radius N s p.1 φ p.2)
      ((J ∩ Ioi s) ×ˢ univ) := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  have h := (d.smooth_kernel_fixed_earlier b g Q N s).integral_smul_continuous
    ((hJ.inter isOpen_Ioi).prod isOpen_univ)
    (riemannianVolumeMeasure (I := I) (M := M) (g s)) _ φ hφ
  simpa only [normalParametrixOperator, smul_eq_mul, mul_comm] using h

/-- The genuine later-time derivative equals the canonical generator plus the actual residual,
with the earlier-time measure and the input held fixed. -/
theorem NormalParametrixAtlas.hasDerivAt_operator_generator
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N : ℕ) (s : ℝ) (φ : M → ℝ) (hφ : Continuous φ)
    {t : ℝ} (ht : t ∈ J) (hst : s < t) (x : M) :
    HasDerivAt
      (fun r => normalParametrixOperator g d.coefficients d.domain d.radius N s r φ x)
      (laplacian (LeviCivita (g t)) (g t)
          (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) x -
        Q t x * normalParametrixOperator g d.coefficients d.domain d.radius N s t φ x +
        normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x) t := by
  let : SecondCountableTopology M := by
    let := I.secondCountableTopology
    exact ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g s)
  let P (r : ℝ) (y z : M) := normalParametrix g d.coefficients d.domain d.radius N s (r, y, z)
  have htime : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => P p.1 p.2 x) ((J ∩ Ioi s) ×ˢ univ) :=
    (d.smooth_kernel_fixed_earlier b g Q N s).comp
      ((contMDiffOn_fst.prodMk contMDiffOn_const).prodMk contMDiffOn_snd)
      (fun p hp => ⟨⟨hp.1, mem_univ _⟩, hp.2⟩)
  have hspace : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : M × M => P t p.2 p.1) (univ ×ˢ univ) :=
    (d.smooth_kernel_fixed_earlier b g Q N s).comp
      ((contMDiffOn_const.prodMk contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun p _ => ⟨⟨⟨ht, hst⟩, mem_univ _⟩, mem_univ _⟩)
  have hiP : Integrable (fun y => φ y * P t y x) μ := by
    have hc : Continuous (fun y => φ y * P t y x) := by
      rw [← continuousOn_univ]
      exact (hφ.continuousOn.mul (htime.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨⟨ht, hst⟩, mem_univ _⟩)))
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  have hiD := integrable_mul_deriv_continuous (hJ.inter isOpen_Ioi) μ _ htime φ hφ ⟨ht, hst⟩
  have hiL := integrable_mul_laplacian_continuous isOpen_univ (g t) μ _ hspace φ hφ
    (x := x) (mem_univ _)
  have hL := laplacian_integral_mul_continuous isOpen_univ (g t) μ _ hspace φ hφ
    (x := x) (mem_univ _)
  have hd := hasDerivAt_integral_mul_continuous (hJ.inter isOpen_Ioi) μ _ htime φ hφ ⟨ht, hst⟩
  have hE : normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x =
      (∫ y, φ y * deriv (fun r => P r y x) t ∂μ) -
        (∫ y, φ y * laplacian (LeviCivita (g t)) (g t) (fun z => P t y z) x ∂μ) +
        Q t x * (∫ y, φ y * P t y x ∂μ) := by
    change (∫ y, (deriv (fun r => P r y x) t -
      laplacian (LeviCivita (g t)) (g t) (fun z => P t y z) x + Q t x * P t y x) * φ y ∂μ) = _
    simp_rw [add_mul, sub_mul]
    rw [integral_add, integral_sub]
    · simp_rw [mul_comm _ (φ _), ← mul_assoc]
      congr 1
      calc
        _ = ∫ y, Q t x * (φ y * P t y x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with y
          ring
        _ = _ := integral_const_mul _ _
    · simpa only [mul_comm] using hiD
    · simpa only [mul_comm] using hiL
    · convert hiD.sub hiL using 1
      funext y
      simp only [Pi.sub_apply, mul_comm]
    · convert hiP.const_mul (Q t x) using 1
      funext y
      ring
  have hU : normalParametrixOperator g d.coefficients d.domain d.radius N s t φ =
      (fun z => ∫ y, φ y * P t y z ∂μ) := by
    funext z
    simp only [normalParametrixOperator, P, μ, mul_comm]
  have hder : (∫ y, φ y * deriv (fun r => P r y x) t ∂μ) =
      laplacian (LeviCivita (g t)) (g t)
          (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) x -
        Q t x * normalParametrixOperator g d.coefficients d.domain d.radius N s t φ x +
        normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x := by
    rw [hU, hL, hE]
    ring
  rw [hder] at hd
  convert hd using 1
  funext r
  simp only [normalParametrixOperator, P, μ, mul_comm]

end HeatParametrix
