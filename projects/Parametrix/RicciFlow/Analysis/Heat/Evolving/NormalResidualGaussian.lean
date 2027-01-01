/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualTwoTerm
import RicciFlow.Analysis.Heat.Evolving.NormalLocalAmplitudes
import RicciFlow.Analysis.Heat.Parametrix.GaussianTwoTermSpatialBound

/-!
# Spatial Gaussian bounds for the actual finite parametrix residual

The retained geometric amplitudes are bounded on the compact time slab and
spatial product. Their exact two-term formula gives the time power and retained spatial Gaussian
for every finite truncation order, without an operator-norm hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

omit [I.Boundaryless] [T2Space M] in
private theorem residual_spatial_gaussian_bound_of_amplitudes
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J)
    (hA : ContinuousOn (fun q : ℝ × (M × M) => normalCutoff g d.domain d.radius q *
      coefficientHeatOperator g Q (d.coefficients N) q) (Icc a z ×ˢ univ))
    (hB : ContinuousOn (fun q : ℝ × (ℝ × (M × M)) =>
      normalAnnularAmplitude g d.coefficients d.domain d.radius N q.1 q.2)
      (Icc a z ×ˢ (Icc a z ×ˢ univ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |coefficientHeatOperator g Q
        (normalParametrix g d.coefficients d.domain d.radius N s) (t, y, x)| ≤
        C * (t - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g t) y x).toReal ^ 2 / (8 * (t - s))) := by
  let A (q : ℝ × (M × M)) :=
    normalCutoff g d.domain d.radius q * coefficientHeatOperator g Q (d.coefficients N) q
  let B (q : ℝ × (ℝ × (M × M))) :=
    normalAnnularAmplitude g d.coefficients d.domain d.radius N q.1 q.2
  have hcompact : IsCompact (Icc a z ×ˢ (univ : Set (M × M))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨CA, hCA⟩ := hcompact.exists_bound_of_continuousOn (f := A)
      hA
  obtain ⟨CB, hCB⟩ := (isCompact_Icc.prod hcompact).exists_bound_of_continuousOn (f := B)
      hB
  obtain ⟨C, hC, hbound⟩ := exists_gaussian_two_term_spatial_bound (Module.finrank ℝ E) N (z - a)
    (sq_pos_of_pos d.radius_pos) (le_max_left 0 CA) (le_max_left 0 CB)
  refine ⟨C, hC, ?_⟩
  intro s t has hst htz x y
  have ht : t ∈ Icc a z := ⟨has.trans hst.le, htz⟩
  have hs : s ∈ Icc a z := ⟨has, hst.le.trans htz⟩
  rw [normalParametrix_residual_two_terms g Q d.coefficients d.isOpen_domain d.base
    d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j) d.eikonal
    d.transport_zero (fun j _ => d.transport_succ j) d.cutoff_zero hst
    (d.full_base t (hKJ ht) y)]
  apply hbound (t - s) _ _ _ (sub_pos.mpr hst) (by linarith) (sq_nonneg _)
  · exact (hCA (t, y, x) ⟨ht, mem_univ _⟩).trans (le_max_right _ _)
  · exact (hCB (s, t, y, x) ⟨hs, ht, mem_univ _⟩).trans (le_max_right _ _)
  · intro hphase
    apply (normalAnnularAmplitude_eventually_zero g d.coefficients d.isOpen_domain d.base
      d.radius_pos d.smooth_phase.continuousOn d.cutoff_zero N s
      (d.full_base t (hKJ ht) y) ?_).eq_of_nhds
    intro h
    nlinarith [h.2.1, d.radius_pos]

/-- Every finite truncation of the original atlas has a genuine uniform
spatial Gaussian residual bound on a compact time slab. The potential, cutoff and
coefficient sequence remain those of the supplied atlas. -/
theorem NormalParametrixAtlas.residual_spatial_gaussian_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |coefficientHeatOperator g Q
        (normalParametrix g d.coefficients d.domain d.radius N s) (t, y, x)| ≤
        C * (t - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g t) y x).toReal ^ 2 / (8 * (t - s))) := by
  have hA := contMDiffOn_normalCutoff_heatAmplitude g hJ₀ hg d.isOpen_domain
    d.domain_time d.base d.radius d.smooth_phase d.cutoff_zero Q hQ (d.smooth_coefficients N)
  have hB := contMDiffOn_normalAnnularAmplitude g hJ₀ hg d.coefficients d.isOpen_domain
    d.domain_time d.base d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j)
    d.cutoff_zero
  exact residual_spatial_gaussian_bound_of_amplitudes b g Q d N hKJ
    (hA.continuousOn.mono (fun q hq => d.full_base q.1 (hKJ hq.1) q.2.1))
    (hB.continuousOn.mono (fun q hq => d.full_base q.2.1 (hKJ hq.2.1) q.2.2.1))

/-- Every finite truncation has the spatial Gaussian residual power under precisely
the original local smooth-extension hypothesis on the metric slab. -/
theorem NormalParametrixAtlas.residual_spatial_gaussian_bound_of_locallySmooth
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) (N : ℕ)
    {a z : ℝ} (haz : a ≤ z) (hKJ : Icc a z ⊆ J)
    (hg : MetricFamilyLocallySmoothOn g a z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |coefficientHeatOperator g (fun _ _ => 0)
        (normalParametrix g d.coefficients d.domain d.radius N s) (t, y, x)| ≤
        C * (t - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g t) y x).toReal ^ 2 / (8 * (t - s))) := by
  obtain ⟨hA, hB⟩ := d.continuousOn_residual_amplitudes_of_locallySmooth b g N haz hKJ hg
  exact residual_spatial_gaussian_bound_of_amplitudes b g (fun _ _ => 0) d N hKJ hA hB

end HeatParametrix
