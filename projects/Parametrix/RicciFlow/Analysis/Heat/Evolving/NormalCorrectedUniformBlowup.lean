/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalGaussianRemainder
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixUniformBlowup

/-!
# Uniform normal-coordinate leading term of the existing corrected kernel

The Gaussian remainder vanishes after normalization uniformly over every
admissible endpoint pair. Combine it with the retained parametrix limit.
-/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Riemannian.Exponential
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Metric.Family
open HeatKernel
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
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

variable [PreconnectedSpace M] [NeZero (Module.finrank ℝ E)]

/-- The normalized correction tends to zero uniformly over the whole
positive-gap closed slab, with an explicit integer power of the gap. -/
theorem NormalParametrixAtlas.correctedKernel_normalized_remainder_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (haz : a < z) :
    ∃ C ≥ 0, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ x y : M,
      |(4 * Real.pi * (t - s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (d.correctedKernel b q g (fun _ _ => 0) N a z s (t, y, x) -
          normalParametrix g d.coefficients d.domain d.radius N s (t, y, x))| ≤
        C * (t - s) ^ (N + 1) := by
  obtain ⟨B, hB, c, hc, A, hA, hb⟩ :=
    d.correctedKernel_gaussian_remainder b q g hJ₀ hJ hg hN hKJ hJJ₀ haz
  let α : ℝ := (Module.finrank ℝ E : ℝ) / 2
  let D : ℝ := B * (A * B * 2 ^ α) * Real.exp ((A * B * 2 ^ α) * (z - a) ^ (N + 1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨(4 * Real.pi) ^ α * D, by positivity, fun s t has hst htz x y => ?_⟩
  have hh : 0 < t - s := sub_pos.mpr hst
  have he : Real.exp (-(riemannianEDistOf q x y).toReal ^ 2 / (2 * c * (t - s))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hcancel : (t - s) ^ α * (t - s) ^ (-α) = 1 := by
    rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
  have hb' := hb s t has hst htz x y
  change _ ≤ D * (t - s) ^ (N + 1) * _ at hb'
  rw [Real.norm_eq_abs] at hb'
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc
    _ ≤ (4 * Real.pi * (t - s)) ^ α *
        (D * (t - s) ^ (N + 1) * riemannianGaussian q (2 * c) (t - s) x y) :=
      mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg (by positivity) _)
    _ = (4 * Real.pi) ^ α * D * (t - s) ^ (N + 1) *
        Real.exp (-(riemannianEDistOf q x y).toReal ^ 2 / (2 * c * (t - s))) := by
      rw [riemannianGaussian, Real.mul_rpow (by positivity) hh.le]
      change (4 * Real.pi) ^ α * (t - s) ^ α *
        (D * (t - s) ^ (N + 1) * ((t - s) ^ (-α) * _)) = _
      calc
        _ = ((4 * Real.pi) ^ α * D * (t - s) ^ (N + 1) *
            Real.exp (-(riemannianEDistOf q x y).toReal ^ 2 / (2 * c * (t - s)))) *
              ((t - s) ^ α * (t - s) ^ (-α)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he
        (show 0 ≤ (4 * Real.pi) ^ α * D * (t - s) ^ (N + 1) by positivity)

/-- The same corrected kernel has its leading Gaussian uniformly over all
admissible terminal times, poles and bounded actual metric tangent balls. -/
theorem NormalParametrixAtlas.correctedKernel_normalized_gaussian_uniform
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g (fun _ _ => 0) J₀ J) {N : ℕ}
    (hN : (0 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) (haz : a < z) {R : ℝ} (hR : 0 < R) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ T ∈ Icc a z, a ≤ T - τ →
      ∀ p : M, ∀ v : TangentSpace I p, (g T).inner p v v ≤ R ^ 2 →
      |Real.exp (-(g T).inner p v v / 4) -
        (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          d.correctedKernel b q g (fun _ _ => 0) N a z (T - τ)
            (T, expMap (g T) p (Real.sqrt τ • v), p)| < ε := by
  obtain ⟨C, _hC, hb⟩ :=
    d.correctedKernel_normalized_remainder_bound b q g hJ₀ hJ hg hN hKJ hJJ₀ haz
  have hlim : Tendsto (fun τ : ℝ => C * τ ^ (N + 1)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (Nat.succ_ne_zero N), mul_zero] using (h0.pow (N + 1)).const_mul C
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [d.normalized_gaussian_uniform_compact_terminal b g N hJ₀ hg
    isCompact_Icc hKJ hR (ε / 2) hhalf,
    hlim.eventually (gt_mem_nhds hhalf), self_mem_nhdsWithin] with τ hP hCτ hτ T hT ha p v hv
  have hτ0 : 0 < τ := hτ
  have hdiff : T - (T - τ) = τ := by ring
  have hcorr := hb (T - τ) T ha (by linarith) hT.2 p
    (expMap (g T) p (Real.sqrt τ • v))
  rw [hdiff] at hcorr
  have hcorr' : |(4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      normalParametrix g d.coefficients d.domain d.radius N (T - τ)
        (T, expMap (g T) p (Real.sqrt τ • v), p) -
      (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        d.correctedKernel b q g (fun _ _ => 0) N a z (T - τ)
          (T, expMap (g T) p (Real.sqrt τ • v), p)| < ε / 2 := by
    rw [← mul_sub, abs_mul, abs_sub_comm, ← abs_mul]
    exact hcorr.trans_lt hCτ
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hP T hT p v hv) hcorr').trans_eq
    (by ring))

end HeatParametrix
