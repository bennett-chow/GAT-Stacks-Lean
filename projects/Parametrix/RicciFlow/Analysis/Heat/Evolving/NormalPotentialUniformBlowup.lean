/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialCorrectionBound
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixUniformBlowup

/-! # Uniform leading Gaussian for the actual general-potential kernel -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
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

/-- The original corrected kernel for any smooth scalar potential has the
same normalized leading Gaussian, uniformly over the closed coefficient slab,
all admissible earlier endpoints and bounded actual metric tangent balls. -/
theorem NormalParametrixAtlas.potential_correctedKernel_normalized_gaussian_uniform
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {R : ℝ} (hR : 0 < R) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ Icc a z, a ≤ T - τ →
      ∀ p : M, ∀ v : TangentSpace I p, (g T).inner p v v ≤ R ^ 2 →
      |Real.exp (-(g T).inner p v v / 4) -
        (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          d.correctedKernel b q₀ g Q N a z (T - τ)
            (T, expMap (g T) p (Real.sqrt τ • v), p)| < ε := by
  obtain ⟨C, hC, hb⟩ := d.correctedKernel_uniform_gap_remainder b q₀ g hJ₀ hJ hg Q hQ
    hN hKJ hJJ₀
  let α : ℝ := (Module.finrank ℝ E : ℝ) / 2
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hlim : Tendsto (fun τ : ℝ => (4 * Real.pi * τ) ^ α * (C * τ))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun τ : ℝ => (4 * Real.pi * τ) ^ α * (C * τ)) :=
      ((Real.continuous_rpow_const hα).comp (continuous_const.mul continuous_id)).mul
        (continuous_const.mul continuous_id)
    simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [d.normalized_gaussian_uniform_compact_terminal b g N hJ₀ hg
    isCompact_Icc hKJ hR (ε / 2) hhalf,
    hlim.eventually (gt_mem_nhds hhalf), self_mem_nhdsWithin] with τ hP hsmall hτ T hT ha p v hv
  have hτ0 : 0 < τ := hτ
  have hdiff : T - (T - τ) = τ := by ring
  have hcorr := hb (T - τ) ⟨ha, by linarith [hT.2]⟩ T ⟨by linarith, hT.2⟩ p
    (expMap (g T) p (Real.sqrt τ • v))
  rw [hdiff] at hcorr
  have hcorr' : |(4 * Real.pi * τ) ^ α *
      normalParametrix g d.coefficients d.domain d.radius N (T - τ)
        (T, expMap (g T) p (Real.sqrt τ • v), p) -
      (4 * Real.pi * τ) ^ α * d.correctedKernel b q₀ g Q N a z (T - τ)
        (T, expMap (g T) p (Real.sqrt τ • v), p)| < ε / 2 := by
    rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact (mul_le_mul_of_nonneg_left hcorr (Real.rpow_nonneg (by positivity) _)).trans_lt hsmall
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hP T hT p v hv) hcorr').trans_eq
    (by ring))

end HeatParametrix
