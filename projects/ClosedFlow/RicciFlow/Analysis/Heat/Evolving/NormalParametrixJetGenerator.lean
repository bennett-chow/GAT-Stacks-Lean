/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixGenerator
import RicciFlow.Analysis.Manifold.ChartJetTime
import RicciFlow.Analysis.Manifold.ChartJetSub

/-!
# Positive-gap parametrix differentiation in the finite chart-jet norm

The curve and its derivative contain the actual jets of the retained parametrix
operator and its canonical generator plus actual residual. No derivative family
or compatible-jet assertion is supplied as a hypothesis. This module makes no
assertion about the auxiliary zero extension at the time diagonal.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private theorem NormalParametrixAtlas.smooth_operator_slice
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J)
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ) (s : ℝ)
    (φ : M → ℝ) (hφ : Continuous φ) {t : ℝ} (ht : t ∈ J ∩ Ioi s) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) := by
  apply contMDiffOn_univ.mp
  exact (d.contMDiffOn_operator_fixed_earlier b g Q hJ N s φ hφ).comp
    (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩)

/-- The actual finite chart-jet curve of the retained parametrix at positive
gaps, with an auxiliary zero value outside the open positive-gap time domain. -/
def NormalParametrixAtlas.operatorJetCurve
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (s : ℝ)
    (φ : M → ℝ) (hφ : Continuous φ) : ℝ → FiniteChartJetSpace d.cores m :=
  finiteChartJetObservationOn d.cores m
    (fun t => normalParametrixOperator g d.coefficients d.domain d.radius N s t φ)
    (fun _ ht => (d.smooth_operator_slice b g Q hJ N s φ hφ ht).of_le (by simp))

/-- On the positive-gap domain the curve is the observation of the actual
operator, with output regularity produced by the smooth kernel integral. -/
theorem NormalParametrixAtlas.operatorJetCurve_of_mem
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (s : ℝ)
    (φ : M → ℝ) (hφ : Continuous φ) {t : ℝ} (ht : t ∈ J) (hst : s < t) :
    ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
        (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ),
      d.operatorJetCurve b g Q hJ N m s φ hφ t = finiteChartJetObservation d.cores m
        (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) hU := by
  refine ⟨(d.smooth_operator_slice b g Q hJ N s φ hφ ⟨ht, hst⟩).of_le (by simp), ?_⟩
  exact finiteChartJetObservationOn_of_mem _ _ _ _
    (show t ∈ J ∩ Ioi s from ⟨ht, hst⟩)

/-- The genuine derivative in the finite chart-jet Banach norm is the observation
of the actual canonical generator plus the actual residual operator. Only
continuity of the fixed input is needed at positive gaps. -/
theorem NormalParametrixAtlas.hasDerivAt_operatorJetCurve
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {J₀ J : Set ℝ} (hJ : IsOpen J)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (s : ℝ)
    (φ : M → ℝ) (hφ : Continuous φ) {t : ℝ} (ht : t ∈ J) (hst : s < t) :
    ∃ hAE : ContMDiff I 𝓘(ℝ, ℝ) m
        (fun x => scalarGenerator (g t) (Q t)
            (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) x +
          normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x),
      HasDerivAt (d.operatorJetCurve b g Q hJ N m s φ hφ)
        (finiteChartJetObservation d.cores m
          (fun x => scalarGenerator (g t) (Q t)
              (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) x +
            normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x) hAE) t := by
  let U := fun r => normalParametrixOperator g d.coefficients d.domain d.radius N s r φ
  have hUs (r : ℝ) (hr : r ∈ J ∩ Ioi s) : ContMDiff I 𝓘(ℝ, ℝ) m (U r) :=
    (d.smooth_operator_slice b g Q hJ N s φ hφ hr).of_le (by simp)
  obtain ⟨hd, hh⟩ := hasDerivAt_finiteChartJetObservationOn d.cores m (hJ.inter isOpen_Ioi)
    U (d.contMDiffOn_operator_fixed_earlier b g Q hJ N s φ hφ) hUs ⟨ht, hst⟩
  have he : (fun x => deriv (fun r => U r x) t) =
      (fun x => scalarGenerator (g t) (Q t) (U t) x +
        normalResidualOperator g Q d.coefficients d.domain d.radius N s t φ x) := by
    funext x
    exact (d.hasDerivAt_operator b g Q hJ N s φ hφ ht hst x).2.deriv
  have hAE := hd.congr (congrFun he.symm)
  refine ⟨hAE, ?_⟩
  have ho := finiteChartJetObservation_congr d.cores m hd hAE he
  rw [ho] at hh
  exact hh

end HeatParametrix
