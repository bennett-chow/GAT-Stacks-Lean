import Continuation.DiracL2TimeDerivative.MeanValue

/-! Time differentiation in the original smooth-spinor L2 norm and its actual completion. -/

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (s : TangentSpinLift I M)

local notation "S" => Fin 4 → ℂ

private local instance pointwiseSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance pointwiseSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance pointwiseSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance pointwiseSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance pointwiseSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
private local instance pointwiseSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance timeSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance timeSpinorReal (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)

omit [MeasurableSpace M] [BorelSpace M] in
private theorem eventually_uniform_derivative_energy
    (f' : ℝ → s.SmoothSpinorL2) (t₀ : ℝ)
    (hc : ∀ x, ContinuousAt (fun q : ℝ × M =>
      TotalSpace.mk' S q.2 (s.toSpinorSection (f' q.1) q.2)) (t₀, x))
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ t in 𝓝 t₀, ∀ x, (s.spinorHermitianFiber x
      (s.toSpinorSection (f' t) x - s.toSpinorSection (f' t₀) x)
      (s.toSpinorSection (f' t) x - s.toSpinorSection (f' t₀) x)).re ≤ C ^ 2 := by
  have he (x : M) : ContinuousAt (fun q : ℝ × M =>
      (s.spinorHermitianFiber q.2
        (s.toSpinorSection (f' q.1) q.2 - s.toSpinorSection (f' t₀) q.2)
        (s.toSpinorSection (f' q.1) q.2 - s.toSpinorSection (f' t₀) q.2)).re) (t₀, x) := by
    have hf : ContinuousAt (fun q : ℝ × M =>
        TotalSpace.mk' S q.2 (s.toSpinorSection (f' t₀) q.2)) (t₀, x) :=
      ((s.toSpinorSection (f' t₀)).contMDiff.continuous.comp continuous_snd).continuousAt
    have h₁ := s.continuousAt_spinorHermitianFiber_totalSpace (hc x) (hc x)
    have h₂ := s.continuousAt_spinorHermitianFiber_totalSpace hf (hc x)
    have h₃ := s.continuousAt_spinorHermitianFiber_totalSpace (hc x) hf
    have h₄ := s.continuousAt_spinorHermitianFiber_totalSpace hf hf
    simpa only [map_sub, LinearMap.sub_apply, Function.comp_def, Pi.sub_apply] using
      Complex.continuous_re.continuousAt.comp ((h₁.sub h₂).sub (h₃.sub h₄))
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (x₀ := t₀) (P := fun t x => (s.spinorHermitianFiber x
      (s.toSpinorSection (f' t) x - s.toSpinorSection (f' t₀) x)
      (s.toSpinorSection (f' t) x - s.toSpinorSection (f' t₀) x)).re ≤ C ^ 2) (by
      intro x _
      have hlt : (s.spinorHermitianFiber x
          (s.toSpinorSection (f' t₀) x - s.toSpinorSection (f' t₀) x)
          (s.toSpinorSection (f' t₀) x - s.toSpinorSection (f' t₀) x)).re < C ^ 2 := by
        simpa only [sub_self, map_zero, Complex.zero_re] using sq_pos_of_pos hC
      exact ((he x).eventually (eventually_lt_nhds hlt)).mono fun _ hz => hz.le)
  simpa only [mem_univ, forall_true_left] using h

/-- Fixed-fiber derivatives that are jointly continuous near the time slice give the actual
original L2 derivative. The derivative is derived from the original pointwise equations. -/
theorem hasDerivAt_smoothSpinorL2_of_pointwise
    (f f' : ℝ → s.SmoothSpinorL2) {t₀ : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t₀)
    (hd : ∀ t ∈ U, ∀ x, HasDerivAt (fun u => s.toSpinorSection (f u) x)
      (s.toSpinorSection (f' t) x) t)
    (hc : ∀ x, ContinuousAt (fun q : ℝ × M =>
      TotalSpace.mk' S q.2 (s.toSpinorSection (f' q.1) q.2)) (t₀, x)) :
    HasDerivAt f (f' t₀) t₀ := by
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  let V := Real.sqrt (s.metricVolume univ).toReal
  let C := ε / (2 * V + 1)
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hden : 0 < 2 * V + 1 := by positivity
  have hC : 0 < C := div_pos hε hden
  have hcoef : 2 * C * V ≤ ε := by
    have hmul : C * (2 * V + 1) = ε := div_mul_cancel₀ ε hden.ne'
    nlinarith
  have he := eventually_uniform_derivative_energy s f' t₀ hc hC
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU he)
  let g : ℝ → s.SmoothSpinorL2 := fun t => f t - f t₀ - (t - t₀) • f' t₀
  let g' : ℝ → s.SmoothSpinorL2 := fun t => f' t - f' t₀
  have hg (t : ℝ) (ht : t ∈ Metric.ball t₀ δ) (x : M) :
      HasDerivAt (fun u => s.toSpinorSection (g u) x) (s.toSpinorSection (g' t) x) t := by
    change HasDerivAt (fun u => s.toSpinorSection (f u) x -
      s.toSpinorSection (f t₀) x - (u - t₀) • s.toSpinorSection (f' t₀) x)
      (s.toSpinorSection (f' t) x - s.toSpinorSection (f' t₀) x) t
    have h := ((hd t (hball ht).1 x).sub_const (s.toSpinorSection (f t₀) x)).sub
      (((hasDerivAt_id t).sub_const t₀).smul_const (s.toSpinorSection (f' t₀) x))
    simpa only [Pi.sub_def, id_eq, one_smul] using! h
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
  have h := s.norm_spinorL2Embedding_sub_le_of_pointwise_hasDerivAt g g'
    (convex_ball t₀ δ) hg hC.le (fun u hu => (hball hu).2)
    (a := t₀) (by simpa using hδ) ht
  have hg0 : g t₀ = 0 := by simp [g]
  rw [hg0, map_zero, sub_zero, LinearIsometry.norm_map] at h
  exact h.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

/-- The same actual derivative passes through the original isometric Hilbert completion. -/
theorem hasDerivAt_spinorL2Embedding_of_pointwise
    (f f' : ℝ → s.SmoothSpinorL2) {t₀ : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t₀)
    (hd : ∀ t ∈ U, ∀ x, HasDerivAt (fun u => s.toSpinorSection (f u) x)
      (s.toSpinorSection (f' t) x) t)
    (hc : ∀ x, ContinuousAt (fun q : ℝ × M =>
      TotalSpace.mk' S q.2 (s.toSpinorSection (f' q.1) q.2)) (t₀, x)) :
    HasDerivAt (fun t => s.spinorL2Embedding (f t)) (s.spinorL2Embedding (f' t₀)) t₀ := by
  exact (s.spinorL2Embedding.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀
    (s.hasDerivAt_smoothSpinorL2_of_pointwise f f' hU hd hc)

end Smoothability.TangentSpinLift
