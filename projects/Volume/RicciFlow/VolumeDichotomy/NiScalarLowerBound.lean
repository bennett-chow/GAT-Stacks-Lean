/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ChowLuYang
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialIntegralCurve

/-! Ni's positive scalar lower bound for nonGaussian complete shrinkers with
nonnegative Ricci tensor. The normalization is `Ric + Hess f = g / 2` and
`R + |∇f|² = f`, as in the pinned normalized-shrinker API.
See also *Ricci Solitons in Low Dimensions*, GSM235, `GRS-Chap-4.tex`,
theorem `grater than delty`, equation `WeMadeItReal-WhatsUpWithTheGlove`;
that theorem explicitly removes the preceding lemma's bounded-Ricci assumption. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A low scalar sublevel contains a point where the normalized potential
agrees with the scalar curvature. -/
private theorem exists_potential_eq_scalar_le
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f)
    (hRic : ∀ x, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v) (x : M) :
    ∃ y : M, f y = metricScalarAt g y ∧ metricScalarAt g y ≤ metricScalarAt g x := by
  let R : M → ℝ := fun y => metricScalarAt g y
  let K : Set M := (f : M → ℝ) ⁻¹' Icc 0 (f x) ∩ {y | R y ≤ R x}
  have hK : IsCompact K :=
    ((normalizedGradientRicciSoliton_potential_isProperMap h).isCompact_preimage
      isCompact_Icc).inter_right
        (isClosed_le (metricScalar_smooth g).continuous continuous_const)
  have hx : x ∈ K := ⟨⟨normalizedGradientRicciSoliton_potential_nonneg h x, le_rfl⟩,
    show R x ≤ R x from le_rfl⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨x, hx⟩ f.contMDiff.continuous.continuousOn
  obtain ⟨γ, hγ0, hγ⟩ := gradientRicciSoliton_exists_globalIntegralCurve_potential
    g f 1 h.1 h.2.1 z
  let F : ℝ → ℝ := (f : M → ℝ) ∘ γ
  have hFderiv (t : ℝ) : HasDerivAt F
      (g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t))) t :=
    DifferentialGeometry.Analysis.ODE.hasDerivAt_comp_integralCurve_gradientFun
      g f f.contMDiff hγ t
  have hFmono : Monotone F := by
    apply monotone_of_hasDerivAt_nonneg hFderiv
    intro t
    change 0 ≤ g.inner (γ t) (gradFun g f (γ t)) (gradFun g f (γ t))
    exact normGradSqFun_nonneg g (f : M → ℝ) (γ t)
  have hRmono := gradientRicciSoliton_scalar_comp_integralCurve_monotone_of_ricci_nonneg
    h.2.1 hRic hγ
  have hmem (t : ℝ) (ht : t ≤ 0) : γ t ∈ K := by
    refine ⟨⟨normalizedGradientRicciSoliton_potential_nonneg h _, ?_⟩, ?_⟩
    · have hh := hFmono ht
      change f (γ t) ≤ f (γ 0) at hh
      rw [hγ0] at hh
      exact hh.trans hz.1.2
    · have hh := hRmono ht
      change R (γ t) ≤ R (γ 0) at hh
      rw [hγ0] at hh
      exact hh.trans hz.2
  have hFconst (t : ℝ) (ht : t ≤ 0) : F t = f z := by
    apply le_antisymm
    · simpa [F, hγ0] using hFmono ht
    · exact hmin (hmem t ht)
  have hlocal : IsLocalMin F (-1) := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    rw [hFconst _ (by norm_num), hFconst t ht.le]
  have hzero := hlocal.hasDerivAt_eq_zero (hFderiv (-1))
  refine ⟨γ (-1), ?_, (hmem (-1) (by norm_num)).2⟩
  have hpot := normalizedGradientRicciSoliton_potential_equation h (γ (-1))
  linarith

/-- Ni's Proposition 1.1: a normalized complete nonGaussian shrinking gradient
Ricci soliton with nonnegative Ricci curvature has a uniform positive scalar
curvature lower bound. -/
theorem normalizedGradientRicciSoliton_scalar_uniform_pos_of_ricci_nonneg
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f)
    (hRic : ∀ x, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v)
    (hnot : ¬ isGaussianGradientRicciSoliton (E := E) g f 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : M, δ ≤ metricScalarAt g x := by
  classical
  let p : M := Classical.choice (inferInstance : Nonempty M)
  let A : ℝ := max 1 (f p)
  let K : Set M := (f : M → ℝ) ⁻¹' Icc 0 A
  have hK : IsCompact K :=
    (normalizedGradientRicciSoliton_potential_isProperMap h).isCompact_preimage isCompact_Icc
  have hp : p ∈ K := ⟨normalizedGradientRicciSoliton_potential_nonneg h p,
    le_max_right _ _⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨p, hp⟩
    (metricScalar_smooth g).continuous.continuousOn
  have hzpos := normalizedGradientRicciSoliton_scalar_pos_of_not_isGaussian h hnot z
  refine ⟨min 1 (metricScalarAt g z), lt_min (by norm_num) hzpos, ?_⟩
  intro x
  by_cases hx : metricScalarAt g x ≤ 1
  · obtain ⟨y, hy, hyx⟩ := exists_potential_eq_scalar_le h hRic x
    have hyK : y ∈ K := by
      refine ⟨normalizedGradientRicciSoliton_potential_nonneg h y, ?_⟩
      rw [hy]
      exact hyx.trans (hx.trans (le_max_left _ _))
    exact (min_le_right _ _).trans ((hmin hyK).trans hyx)
  · exact (min_le_left _ _).trans (le_of_lt (lt_of_not_ge hx))

end RicciFlow.VolumeDichotomy
