/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.ReferenceWeightedOperator
import RicciFlow.Analysis.Sobolev.SpectralCoefficientMultiplier
import RicciFlow.Analysis.Sobolev.SpectralJointRegularity
import RicciFlow.Geometry.Operator.AtlasLaplacianFamily
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetime

/-! Smooth dependence of a varying metric's normalized weighted operator
in the operator norm between two fixed reference Sobolev spaces. -/

noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open RicciFlow.Geometry
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- A varying geometric Laplacian is smooth in operator norm on the fixed
reference scale, with precisely two derivatives lost. -/
theorem contDiffOn_scalarHsReferenceLaplacian (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (k : ℕ) :
    ContDiffOn ℝ ∞ (fun r => scalarHsReferenceLaplacian q (g r) k) J := by
  classical
  unfold scalarHsReferenceLaplacian
  refine ContDiffOn.sum fun p _ => ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  apply ContDiffOn.sub
  · exact (contDiffOn_appHs_scalarCc q hJ (fun r => atlasLaplacianPrincipal (g r) p i j)
      (atlasLaplacianPrincipal_contMDiffOn g hg p i j) k).clm_comp contDiffOn_const
  · refine ContDiffOn.sum fun l _ => ?_
    exact (contDiffOn_appHs_scalarCc q hJ (fun r => atlasLaplacianCorrection (g r) p i j l)
      (atlasLaplacianCorrection_contMDiffOn g hJ.uniqueDiffOn hg p i j l) k).clm_comp
        contDiffOn_const

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem direction_family (q : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    {U : Set V} (hU : IsOpen U) (f : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => tangentSectionAction X (f z.1) z.2) (U ×ˢ univ) := by
  exact contMDiffOn_uncurry_of_smoothScalarToHs q U
    (fun p => ⟨tangentSectionAction X (f p), tangentSectionAction_contMDiff X (f p).contMDiff⟩)
    (fun k => contDiffOn_smoothScalarToHs_tangentSectionAction q X k U f
      (contDiffOn_smoothScalarToHs q hU f hf (k + 1)))

/-- The metric may vary through time while the weight depends on any finite-
dimensional parameter. Both differential and averaging terms vary smoothly
between the same fixed reference Sobolev spaces. -/
theorem contDiffOn_referenceWeightedPoissonHsOperator
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {U : Set V} (hU : IsOpen U) (r : V → ℝ) (hr : ContDiffOn ℝ ∞ r U)
    (hrJ : MapsTo r U J) (f : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => f z.1 z.2) (U ×ˢ univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p => referenceWeightedPoissonHsOperator q (g (r p)) (f p) k) U := by
  classical
  have hσ : ContMDiffOn (𝓘(ℝ, V).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : V × M => (r z.1, z.2)) (U ×ˢ univ) :=
    (hr.contMDiffOn.comp (contMDiffOn_fst (I := 𝓘(ℝ, V)) (J := I))
      (fun _ hz => hz.1)).prodMk (contMDiffOn_snd (I := 𝓘(ℝ, V)) (J := I))
  have hmap : MapsTo (fun z : V × M => (r z.1, z.2)) (U ×ˢ univ) (J ×ˢ univ) :=
    fun _ hz => ⟨hrJ hz.1, mem_univ _⟩
  let ρ : V → C^∞⟮I, M; ℝ⟯ := fun p =>
    riemannianVolumeDensitySmoothMap q (g (r p)) * expNegDensity (f p)
  have hρ : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => ρ z.1 z.2) (U ×ˢ univ) :=
    ((contMDiffOn_riemannianVolumeDensity_fixed q g hJ hg).comp hσ hmap).mul
      (Real.contDiff_exp.contMDiff.comp_contMDiffOn hf.neg)
  have hm := contDiffOn_scalarHsMean q hU ρ hρ
    (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
  have havg := ((ContinuousLinearMap.smulRightL ℝ (TensorHs q 0 0 ((k + 2 : ℕ) : ℝ))
    (TensorHs q 0 0 (k : ℝ))).contDiff.comp_contDiffOn hm).clm_apply
      (contDiffOn_const (c := smoothScalarToHs q (k : ℝ) 1))
  have hL := (contDiffOn_scalarHsReferenceLaplacian q g hJ hg k).comp hr hrJ
  unfold referenceWeightedPoissonHsOperator
  refine (hL.neg.add ?_).add havg
  refine ContDiffOn.sum fun p _ => ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  let a : V → C^∞⟮I, M; ℝ⟯ := fun z => atlasLaplacianPrincipal (g (r z)) p i j *
    ⟨tangentSectionAction (atlasDirectionalField (I := I) p i) (f z),
      tangentSectionAction_contMDiff _ (f z).contMDiff⟩
  have ha : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : V × M => a z.1 z.2) (U ×ˢ univ) :=
    ((atlasLaplacianPrincipal_contMDiffOn g hg p i j).comp hσ hmap).mul
      (direction_family q (atlasDirectionalField (I := I) p i) hU f hf)
  exact (contDiffOn_appHs_scalarCc q hU a ha k).clm_comp contDiffOn_const

end RicciFlow.Analysis
