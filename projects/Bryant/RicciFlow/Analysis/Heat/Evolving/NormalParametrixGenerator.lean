/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlasOperators
import RicciFlow.Analysis.Heat.Evolving.KernelGeneratorIntegral

/-!
# Actual positive-gap regularity and generator identity of the parametrix

One retained geometric atlas supplies the kernel and residual. The earlier time,
its Riemannian volume and the continuous input remain fixed. The output is jointly
smooth at every positive gap, and its actual time derivative is the canonical
scalar generator plus the actual residual integral. No diagonal assertion follows
from positive-gap smoothness alone.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem NormalParametrixAtlas.smooth_fixed_earlier_kernel
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) (s : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (normalParametrix g d.coefficients d.domain d.radius N s)
      ((J ∩ Ioi s) ×ˢ univ) := by
  have h := contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base
    d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero
  exact h.comp (contMDiffOn_const.prodMk contMDiffOn_id)
    (fun p hp => ⟨hp.1.2, d.full_base p.1 hp.1.1 p.2.1⟩)

/-- At positive gaps, the actual finite parametrix acting on a continuous input
is jointly smooth in later time and point. The earlier volume is held fixed. -/
theorem NormalParametrixAtlas.contMDiffOn_operator_fixed_earlier
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J)
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) (s : ℝ)
    (φ : M → ℝ) (hφ : Continuous φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => normalParametrixOperator g d.coefficients d.domain
        d.radius N s p.1 φ p.2) ((J ∩ Ioi s) ×ˢ univ) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g s)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  let k : (ℝ × M) × M → ℝ := fun p => normalParametrix g d.coefficients d.domain
    d.radius N s (p.1.1, p.2, p.1.2)
  have hk : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞ k
      (((J ∩ Ioi s) ×ˢ univ) ×ˢ univ) :=
    (d.smooth_fixed_earlier_kernel b g Q N s).comp
      (contMDiff_fst.fst.prodMk (contMDiff_snd.prodMk contMDiff_fst.snd)).contMDiffOn
      (fun p hp => ⟨hp.1.1, mem_univ _⟩)
  have h := ContMDiffOn.integral_smul_continuous ((hJ.inter isOpen_Ioi).prod isOpen_univ)
    μ k hk φ hφ
  simpa only [normalParametrixOperator, k, μ, smul_eq_mul, mul_comm] using h

/-- The later time derivative of the actual parametrix operator is its canonical
generator plus the actual residual operator, for every continuous input and every
positive gap. Actual residual integrability is also produced. -/
theorem NormalParametrixAtlas.hasDerivAt_operator
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J)
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) (s : ℝ)
    (φ : M → ℝ) (hφ : Continuous φ) {t : ℝ} (ht : t ∈ J) (hst : s < t) (x : M) :
    Integrable (fun y => coefficientHeatOperator g Q
      (normalParametrix g d.coefficients d.domain d.radius N s) (t, y, x) * φ y)
      (riemannianVolumeMeasure (I := I) (M := M) (g s)) ∧
    HasDerivAt (fun r => normalParametrixOperator g d.coefficients d.domain d.radius N s r φ x)
      (scalarGenerator (g t) (Q t)
          (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) x +
        normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x) t := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g s)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  exact hasDerivAt_kernel_integral_eq_generator_add_residual g Q μ (hJ.inter isOpen_Ioi)
    (normalParametrix g d.coefficients d.domain d.radius N s)
    (d.smooth_fixed_earlier_kernel b g Q N s) φ hφ ⟨ht, hst⟩ x

end HeatParametrix
