/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixGapBound

/-!
# The actual parametrix mass and its diagonal generator

Applying the retained parametrix to the constant one gives its mass function.
The right derivative at equal times is minus the actual potential. Spatial
observation norms and the positive-gap time derivative are uniformly bounded.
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
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]

/-- For the actual constant-one input, both the right derivative at equal
times and the limit of the positive-gap derivative are minus the potential. -/
theorem NormalParametrixAtlas.mass_diagonal_generator
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    (N m : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ∈ J) :
    ∃ hnegQ : ContMDiff I 𝓘(ℝ, ℝ) m (fun x => -Q s x),
      HasDerivWithinAt
        (d.operatorJetCurveWithDiagonal b g Q hJ N m s (fun _ => 1) contMDiff_const)
        (finiteChartJetObservation d.cores m (fun x => -Q s x) hnegQ) (Ici s) s ∧
      Tendsto (deriv (d.operatorJetCurve b g Q hJ N m s (fun _ => 1) continuous_const))
        (𝓝[>] s) (𝓝 (finiteChartJetObservation d.cores m (fun x => -Q s x) hnegQ)) := by
  obtain ⟨_, hAs, hd⟩ := d.hasDerivWithinAt_operatorJetCurveWithDiagonal
    b g hJ₀ hg Q hQ hJ hJJ₀ N m hN s hs (fun _ => 1) contMDiff_const
  obtain ⟨hAs', hl⟩ := d.tendsto_deriv_operatorJetCurve_right
    b g hJ₀ hg Q hQ hJ hJJ₀ N m hN s hs (fun _ => 1) contMDiff_const
  have he : scalarGenerator (g s) (Q s) (fun _ => 1) = (fun x => -Q s x) := by
    funext x
    simp only [scalarGenerator, laplacian_const, mul_one, zero_sub]
  have hnegQ := hAs.congr (congrFun he.symm)
  have heobs := finiteChartJetObservation_congr d.cores m hAs hnegQ he
  rw [heobs] at hd hl
  exact ⟨hnegQ, hd, hl⟩

omit [T2Space (TangentBundle I M)] in
/-- On the same fixed compact time slab, the actual mass has uniformly bounded
spatial jets of every prescribed finite order and uniformly bounded later-time
derivative. At equal times its value is the original constant input. -/
theorem NormalParametrixAtlas.exists_uniform_mass_jet_bounds
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    {T : Set ℝ} (hT : IsCompact T) (hTJ : T ⊆ J) (hconv : Convex ℝ T) (N m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
      ‖d.operatorJetCurveWithDiagonal b g Q hJ N m s (fun _ => 1) contMDiff_const t‖ ≤ C ∧
      (s < t →
        ‖deriv (d.operatorJetCurve b g Q hJ N m s (fun _ => 1) continuous_const) t‖ ≤ C) := by
  obtain ⟨A, _, hA, _, hop⟩ := d.global_bounds b g hJ₀ hg Q hQ hJ hJJ₀ N m
    (hT.prod hT) (prod_mono hTJ hTJ)
  obtain ⟨D, hD, hder⟩ := d.exists_uniform_operatorJetCurve_derivative_bound
    b g hJ₀ hg Q hQ hJ hJJ₀ hT hTJ hconv N m
  have hOne₀ : ContMDiff I 𝓘(ℝ, ℝ) m (fun _ : M => (1 : ℝ)) := contMDiff_const
  have hOne₂ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (fun _ : M => (1 : ℝ)) := contMDiff_const
  let B₀ : ℝ := ‖finiteChartJetObservation d.cores m (fun _ : M => (1 : ℝ)) hOne₀‖
  let B₂ : ℝ := ‖finiteChartJetObservation d.cores (m + 2) (fun _ : M => (1 : ℝ)) hOne₂‖
  have hB₀ : 0 ≤ B₀ := norm_nonneg _
  have hB₂ : 0 ≤ B₂ := norm_nonneg _
  refine ⟨A * B₀ + D * B₂, by positivity, ?_⟩
  intro s hs t ht hst
  constructor
  · by_cases he : t = s
    · subst t
      simp only [operatorJetCurveWithDiagonal, Function.update_self]
      calc
        B₀ ≤ A * B₀ := by nlinarith
        _ ≤ A * B₀ + D * B₂ := le_add_of_nonneg_right (mul_nonneg hD hB₂)
    · have hst' : s < t := lt_of_le_of_ne hst (Ne.symm he)
      obtain ⟨_, hU, _, hnU, _⟩ := hop (fun _ => 1) contMDiff_const (s, t) ⟨hs, ht⟩ hst'
      obtain ⟨_, hv⟩ := d.operatorJetCurve_of_mem b g Q hJ N m s (fun _ => 1)
        continuous_const (hTJ ht) hst'
      simp only [operatorJetCurveWithDiagonal, Function.update_of_ne he, hv]
      exact hnU.trans (le_add_of_nonneg_right (mul_nonneg hD hB₂))
  · intro hst'
    obtain ⟨_, hd, hn⟩ := hder (fun _ => 1) contMDiff_const s hs t ht hst'
    rw [hd.deriv]
    exact hn.trans (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hA) hB₀))

end HeatParametrix
