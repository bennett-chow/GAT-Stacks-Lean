/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCorrectionPotentialBound
import RicciFlow.Analysis.Heat.Evolving.NormalContinuousDataSolution
import RicciFlow.Analysis.Heat.Evolving.NormalInitialGenerator
import RicciFlow.Analysis.Manifold.ChartJetUniformConvergence

/-! # Uniform diagonal bounds for the actual complete parametrix solution -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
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

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    Norm (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- The actual complete solution, including its identity initial value, is
uniformly bounded on Cm with exactly Cm input. The same constant works for all
inputs and both endpoint times on the whole original closed triangle. -/
theorem NormalParametrixAtlas.continuousDataSolution_uniform_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : ∃ C ≥ 1, ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ,
      ∀ s ∈ Icc a z, ∀ t ∈ Icc a z, s ≤ t →
      ∃ hS : ContMDiff I 𝓘(ℝ, ℝ) m (d.continuousDataSolution b q₀ g Q N a z s t φ),
        ‖finiteChartJetObservation d.cores m (d.continuousDataSolution b q₀ g Q N a z s t φ) hS‖
          ≤ C * ‖finiteChartJetObservation d.cores m φ hφ‖ := by
  obtain ⟨A, _, hA, _, hbU⟩ := d.global_bounds b g hJ₀ hg Q hQ hJ hJJ₀ N m
    (isCompact_Icc.prod isCompact_Icc) (prod_mono hKJ hKJ)
  obtain ⟨C, hC, hbV⟩ := d.correctionPotential_uniform_gap_bound b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀
  refine ⟨max 1 (A + C * max (z - a) 0), le_max_left _ _, ?_⟩
  intro φ hφ s hs t ht hst
  let B := ‖finiteChartJetObservation d.cores m φ hφ‖
  have hB : 0 ≤ B := norm_nonneg _
  have hbound (x : M) : |φ x| ≤ B := by
    simpa only [Real.norm_eq_abs] using norm_apply_le_finiteChartJetObservation d.cores d.cover
      m φ hφ x
  rcases lt_or_eq_of_le hst with hst | heq
  · obtain ⟨_, hU, _, hnU, _⟩ := hbU φ hφ (s, t) ⟨hs, ht⟩ hst
    obtain ⟨hV, hnV⟩ := hbV s hs t ⟨hst.le, ht.2⟩ φ hφ.continuous B hB hbound
    let U := normalParametrixOperator g d.coefficients d.domain d.radius N s t φ
    let V := d.heatPotential b g Q N s t (fun r => d.correctionAction b q₀ g Q N a z s r φ)
    have he : d.continuousDataSolution b q₀ g Q N a z s t φ = U + V := by
      funext x
      simp only [continuousDataSolution, extendedAction, ite_eq_right hst.ne, U, V, Pi.add_apply]
    have hS := (hU.add hV).congr (fun x => congrFun he x)
    refine ⟨hS, ?_⟩
    rw [finiteChartJetObservation_congr d.cores m hS (hU.add hV) he,
      finiteChartJetObservation_add d.cores m U V hU hV]
    calc
      _ ≤ ‖finiteChartJetObservation d.cores m U hU‖ +
          ‖finiteChartJetObservation d.cores m V hV‖ := norm_add_le _ _
      _ ≤ A * B + C * (t - s) * B := add_le_add hnU hnV
      _ = (A + C * (t - s)) * B := by ring
      _ ≤ (A + C * max (z - a) 0) * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_left
          ((sub_le_sub ht.2 hs.1).trans (le_max_left _ _)) (by linarith)
      _ ≤ max 1 (A + C * max (z - a) 0) * B :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  · subst t
    have he := d.continuousDataSolution_initial b q₀ g Q N a z s φ
    have hS := hφ.congr (fun x => congrFun he x)
    refine ⟨hS, ?_⟩
    rw [finiteChartJetObservation_congr d.cores m hS hφ he]
    exact le_mul_of_one_le_left hB (le_max_left _ _)

/-- The actual complete solution has a uniform first-order time-gap error
in Cm for C^(m+2) input. In particular every fixed smooth input has the original
linear-gap estimate, uniformly over both endpoint times. -/
theorem NormalParametrixAtlas.continuousDataSolution_uniform_gap_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {m N : ℕ}
    (hN : (m : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : ∃ C ≥ 1, ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ,
      ∀ s ∈ Icc a z, ∀ t ∈ Icc a z, s ≤ t →
      ∃ hS : ContMDiff I 𝓘(ℝ, ℝ) m (d.continuousDataSolution b q₀ g Q N a z s t φ),
        ‖finiteChartJetObservation d.cores m (d.continuousDataSolution b q₀ g Q N a z s t φ) hS -
            finiteChartJetObservation d.cores m φ (hφ.of_le (by simp))‖ ≤
          C * (t - s) * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖ := by
  classical
  let : NormedAddCommGroup (FiniteChartJetSpace d.cores m) := by
    dsimp only [FiniteChartJetSpace]
    infer_instance
  have hN1 : 1 ≤ N := by
    have hn : (0 : ℝ) < N := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hd : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
      linarith
    have hn' : 0 < N := by exact_mod_cast hn
    omega
  obtain ⟨A, hA, hbU⟩ := d.initial_generator_and_gap_bound b g hJ₀ hg Q hQ hJ hJJ₀
    isCompact_Icc (convex_Icc a z) hKJ N m hN1
  obtain ⟨C, hC, hbV⟩ := d.correctionPotential_uniform_gap_bound b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀
  obtain ⟨_, _, _, _, hregU⟩ := d.global_bounds b g hJ₀ hg Q hQ hJ hJJ₀ N m
    (isCompact_Icc.prod isCompact_Icc) (prod_mono hKJ hKJ)
  refine ⟨A + C, by linarith, ?_⟩
  intro φ hφ s hs t ht hst
  let hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ := hφ.of_le (by simp)
  let B := ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖
  have hB : 0 ≤ B := norm_nonneg _
  have hbound (x : M) : |φ x| ≤ B := by
    simpa only [Real.norm_eq_abs] using norm_apply_le_finiteChartJetObservation d.cores d.cover
      (m + 2) φ hφ x
  rcases lt_or_eq_of_le hst with hst | heq
  · obtain ⟨_, hU, _, _, _⟩ := hregU φ hφm (s, t) ⟨hs, ht⟩ hst
    obtain ⟨hV, hnV⟩ := hbV s hs t ⟨hst.le, ht.2⟩ φ hφ.continuous B hB hbound
    have hstay : ∀ h ∈ Icc (0 : ℝ) (t - s), s + h ∈ Icc a z := by
      intro h hh
      exact ⟨by linarith [hs.1, hh.1], by linarith [ht.2, hh.2]⟩
    obtain ⟨_, _, hgap⟩ := hbU φ hφ s hs (t - s) (sub_pos.mpr hst) hstay
    have hn := hgap (t - s) ⟨(sub_pos.mpr hst).le, le_rfl⟩
    have heTime : s + (t - s) = t := by ring
    have hU' : ContMDiff I 𝓘(ℝ, ℝ) m
        (normalParametrixOperator g d.coefficients d.domain d.radius N s (s + (t - s)) φ) := by
      simpa only [heTime] using hU
    rw [d.initialChartJetCurve_pos b g Q hJ N m s φ hφm (sub_pos.mpr hst)
      (by simpa only [heTime] using hKJ ht) hU'] at hn
    have heU : normalParametrixOperator g d.coefficients d.domain d.radius N s
        (s + (t - s)) φ = normalParametrixOperator g d.coefficients d.domain d.radius N s t φ :=
      congrArg (fun r => normalParametrixOperator g d.coefficients d.domain d.radius N s r φ)
        heTime
    rw [finiteChartJetObservation_congr d.cores m hU' hU heU] at hn
    have hnU : ‖finiteChartJetObservation d.cores m
        (normalParametrixOperator g d.coefficients d.domain d.radius N s t φ) hU -
        finiteChartJetObservation d.cores m φ hφm‖ ≤ A * (t - s) * B := hn
    let U := normalParametrixOperator g d.coefficients d.domain d.radius N s t φ
    let V := d.heatPotential b g Q N s t (fun r => d.correctionAction b q₀ g Q N a z s r φ)
    have he : d.continuousDataSolution b q₀ g Q N a z s t φ = U + V := by
      funext x
      simp only [continuousDataSolution, extendedAction, ite_eq_right hst.ne, U, V, Pi.add_apply]
    have hS := (hU.add hV).congr (fun x => congrFun he x)
    refine ⟨hS, ?_⟩
    rw [finiteChartJetObservation_congr d.cores m hS (hU.add hV) he,
      finiteChartJetObservation_add d.cores m U V hU hV]
    calc
      _ = ‖(finiteChartJetObservation d.cores m U hU -
          finiteChartJetObservation d.cores m φ hφm) +
          finiteChartJetObservation d.cores m V hV‖ := by congr 1; abel
      _ ≤ ‖finiteChartJetObservation d.cores m U hU -
          finiteChartJetObservation d.cores m φ hφm‖ +
          ‖finiteChartJetObservation d.cores m V hV‖ := norm_add_le _ _
      _ ≤ A * (t - s) * B + C * (t - s) * B := add_le_add hnU hnV
      _ = (A + C) * (t - s) * B := by ring
  · subst t
    have he := d.continuousDataSolution_initial b q₀ g Q N a z s φ
    have hS := hφm.congr (fun x => congrFun he x)
    refine ⟨hS, ?_⟩
    rw [finiteChartJetObservation_congr d.cores m hS hφm he]
    simp only [sub_self, norm_zero, mul_zero, zero_mul, le_refl]

end HeatParametrix
