/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixUniformBound
import RicciFlow.Analysis.Heat.Evolving.NormalResidualGaussian

/-!
# Actual finite parametrices and residuals retain a common Gaussian width

Every finite truncation uses the supplied atlas, cutoff and coefficient sequence.
The compact amplitude estimate is uniform in both times and both spatial points.
-/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

/-- The actual finite parametrix has one spatial Gaussian bound at width eight,
uniform in both times, both spatial points, and every positive gap in the slab. -/
theorem NormalParametrixAtlas.parametrix_spatial_gaussian_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g Q J₀ J) (N : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) :
    ∃ C ≥ 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
        C * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
          Real.exp (-(riemannianEDistOf (g t) y x).toReal ^ 2 / (8 * (t - s))) := by
  have hamp := d.continuousOn_terminal_family_amplitude b g N
  have hcompact : IsCompact (Icc a z ×ˢ (Icc (0 : ℝ) (z - a) ×ˢ (univ : Set (M × M)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
  obtain ⟨D, hD⟩ := hcompact.exists_bound_of_continuousOn
    (hamp.mono (fun _ hq => ⟨hKJ hq.1, mem_univ _⟩))
  let α := (Module.finrank ℝ E : ℝ) / 2
  let C := (4 * Real.pi) ^ (-α) * max 0 D
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro s t has hst htz x y
  have hh : 0 < t - s := sub_pos.mpr hst
  have ht : t ∈ Icc a z := ⟨has.trans hst.le, htz⟩
  have hH : t - s ∈ Icc (0 : ℝ) (z - a) := ⟨hh.le, by linarith⟩
  have hb := (hD (t, t - s, y, x) ⟨ht, hH, mem_univ _⟩).trans (le_max_right 0 D)
  simp only [sub_sub_cancel, Real.norm_eq_abs] at hb
  let S := (riemannianEDistOf (g t) y x).toReal ^ 2
  have hS : 0 ≤ S := sq_nonneg _
  have hexp : Real.exp (-S / (4 * (t - s))) ≤ Real.exp (-S / (8 * (t - s))) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  rw [normalParametrix_eq_gaussian_mul_amplitude, gaussianPhase, abs_mul,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)),
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi) hh.le]
  have hαeq : -(Module.finrank ℝ E : ℝ) / 2 = -α := by dsimp only [α]; ring
  rw [hαeq]
  calc
    _ ≤ (4 * Real.pi) ^ (-α) * (t - s) ^ (-α) *
        Real.exp (-S / (8 * (t - s))) * max 0 D := by
      gcongr
    _ = _ := by dsimp only [C, α, S]; ring

variable [I.Boundaryless] [T2Space M]

/-- One common constant bounds the actual zero-potential parametrix and its
actual differential residual, with the same width and the same retained atlas. -/
theorem NormalParametrixAtlas.parametrix_residual_gaussian_bounds_of_locallySmooth
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) (N : ℕ)
    {a z : ℝ} (haz : a ≤ z) (hKJ : Icc a z ⊆ J)
    (hg : RicciFlow.Analysis.Heat.Evolving.MetricFamilyLocallySmoothOn g a z) :
    ∃ B ≥ 1, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |normalParametrix g d.coefficients d.domain d.radius N s (t, y, x)| ≤
        B * (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
          Real.exp (-(riemannianEDistOf (g t) y x).toReal ^ 2 / (8 * (t - s))) ∧
      |coefficientHeatOperator g (fun _ _ => 0)
        (normalParametrix g d.coefficients d.domain d.radius N s) (t, y, x)| ≤
        B * (t - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-(riemannianEDistOf (g t) y x).toReal ^ 2 / (8 * (t - s))) := by
  obtain ⟨CP, _, hP⟩ := d.parametrix_spatial_gaussian_bound b g N hKJ
  obtain ⟨CR, _, hR⟩ := d.residual_spatial_gaussian_bound_of_locallySmooth b g N haz hKJ hg
  refine ⟨max 1 (max CP CR), le_max_left _ _, fun s t has hst htz x y => ?_⟩
  have hCP : CP ≤ max 1 (max CP CR) := (le_max_left CP CR).trans (le_max_right _ _)
  have hCR : CR ≤ max 1 (max CP CR) := (le_max_right CP CR).trans (le_max_right _ _)
  have hh : 0 ≤ t - s := (sub_pos.mpr hst).le
  constructor
  · exact (hP s t has hst htz x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCP (Real.rpow_nonneg hh _)) (Real.exp_pos _).le)
  · exact (hR s t has hst htz x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCR (Real.rpow_nonneg hh _)) (Real.exp_pos _).le)

end HeatParametrix
