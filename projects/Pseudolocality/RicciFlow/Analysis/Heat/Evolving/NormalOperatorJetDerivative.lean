/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetTimeDerivative
import RicciFlow.Analysis.Manifold.ChartJetSub
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorGenerator

/-!
# The actual positive-gap generator in the retained chart Banach space

The joint smoothing and pointwise generator identity determine a genuine
time derivative of the actual retained chart observations. Every continuous
input is allowed. Uniform bounds and the diagonal limit are separate results.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual parametrix action observed in its retained finite chart family.
It is totalized by zero outside the open positive-gap time set. -/
def NormalParametrixAtlas.operatorChartJetCurve
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (s : ℝ) (φ : M → ℝ) (hφ : Continuous φ) :
    ℝ → FiniteChartJetSpace d.cores m :=
  finiteChartJetCurve d.cores m (J ∩ Ioi s)
    (fun r => normalParametrixOperator g d.coefficients d.domain d.radius N s r φ)
    ((d.contMDiffOn_operator_fixed_earlier b g Q hJ N s φ hφ).of_le (by simp))

/-- The positive-gap curve is exactly the observation of the actual parametrix action. -/
theorem NormalParametrixAtlas.operatorChartJetCurve_eq
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (s : ℝ) (φ : M → ℝ) (hφ : Continuous φ)
    {t : ℝ} (ht : t ∈ J) (hst : s < t)
    (hU : ContMDiff I 𝓘(ℝ, ℝ) m
      (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ)) :
    d.operatorChartJetCurve b g Q hJ N m s φ hφ t =
      finiteChartJetObservation d.cores m
        (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) hU :=
  finiteChartJetCurve_eq _ _ _ _ _ (show t ∈ J ∩ Ioi s from ⟨ht, hst⟩) hU

/-- The genuine Banach-valued time derivative of all retained chart jets is the
observation of the actual canonical generator plus residual, for continuous input. -/
theorem NormalParametrixAtlas.hasDerivAt_operator_chartJet
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J) (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (s : ℝ) (φ : M → ℝ) (hφ : Continuous φ)
    {t : ℝ} (ht : t ∈ J) (hst : s < t) :
    ∃ hR : ContMDiff I 𝓘(ℝ, ℝ) m
      (fun x => laplacian (LeviCivita (g t)) (g t)
          (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) x -
        Q t x * normalParametrixOperator g d.coefficients d.domain d.radius N s t φ x +
        normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x),
      HasDerivAt (d.operatorChartJetCurve b g Q hJ N m s φ hφ)
        (finiteChartJetObservation d.cores m _ hR) t := by
  let U : ℝ → M → ℝ :=
    fun r => normalParametrixOperator g d.coefficients d.domain d.radius N s r φ
  have hU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (m + 1 : ℕ)
      (Function.uncurry U) ((J ∩ Ioi s) ×ˢ univ) :=
    (d.contMDiffOn_operator_fixed_earlier b g Q hJ N s φ hφ).of_le (by simp)
  have hD := contMDiffOn_time_derivative (hJ.inter isOpen_Ioi) m hU
  have hDt : ContMDiff I 𝓘(ℝ, ℝ) m (fun x => deriv (fun r => U r x) t) := by
    rw [← contMDiffOn_univ]
    exact hD.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ⟨⟨ht, hst⟩, mem_univ _⟩)
  have he : (fun x => deriv (fun r => U r x) t) =
      (fun x => laplacian (LeviCivita (g t)) (g t) (U t) x -
        Q t x * U t x +
        normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x) :=
    funext fun x => (d.hasDerivAt_operator_generator b g Q hJ N s φ hφ ht hst x).deriv
  have hR := he ▸ hDt
  refine ⟨hR, ?_⟩
  have hd := hasDerivAt_finiteChartJetCurve d.cores m (hJ.inter isOpen_Ioi) U hU ⟨ht, hst⟩
  rw [finiteChartJetCurve_eq d.cores m (J ∩ Ioi s)
    (fun r x => deriv (fun u => U u x) r) hD ⟨ht, hst⟩ hDt] at hd
  rw [finiteChartJetObservation_congr d.cores m hDt hR he] at hd
  exact hd

end HeatParametrix
