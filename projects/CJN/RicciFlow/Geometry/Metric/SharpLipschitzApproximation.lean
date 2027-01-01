/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.EuclideanChart
import DifferentialGeometry.Analysis.Calculus.LipschitzApproximation
import DifferentialGeometry.Geometry.Metric.LipschitzApproximation
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.DistanceComparison

/-!
# Smooth approximation with sharp Lipschitz control

Local chart distortion and the partition-of-unity error can both be made arbitrarily
small. The global approximation has differential norm at most `1 + δ`.
-/

noncomputable section
open Bundle Manifold Filter Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem norm_mvfderiv_model_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : F → ℝ} {C : ℝ≥0} (hq : LipschitzWith C q) (z : F)
    (v : TangentSpace 𝓘(ℝ, F) z) :
    |mvfderiv (I := 𝓘(ℝ, F)) q z v| ≤ (C : ℝ) * ‖(v : F)‖ := by
  unfold mvfderiv
  rw [mfderiv_eq_fderiv]
  change |fderiv ℝ q z (v : F)| ≤ (C : ℝ) * ‖(v : F)‖
  calc
    _ ≤ ‖fderiv ℝ q z‖ * ‖(v : F)‖ := by
      exact (fderiv ℝ q z).le_opNorm (v : F)
    _ ≤ (C : ℝ) * ‖(v : F)‖ :=
      mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hq) (norm_nonneg _)


/-- Local smoothing of an intrinsic Lipschitz function with arbitrarily small chart distortion. -/
theorem exists_contMDiffOn_lipschitz_approx_with_factor [RegularSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y)
    (p : M) (K : ℝ≥0) (hK : (1 : ℝ) < K) :
    ∃ U : TopologicalSpace.Opens M, p ∈ U ∧ ∀ ε : ℝ, 0 < ε →
      ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U ∧
        (∀ x ∈ U, |u x - f x| < ε) ∧
        ∀ x ∈ U, ∀ v : TangentSpace I x,
          |mvfderiv (I := I) u x v| ≤ (K : ℝ) ^ 2 * Real.sqrt (g.inner x v v) := by
  obtain ⟨U₀, hp₀, hsrc, hdist⟩ := exists_open_riemannianEDistOf_comparison g p hK
  have hforward := eventually_norm_mfderiv_metricChartEuclideanEquiv_extChartAt_le g p hK
  obtain ⟨V, hV, hopenV, hpV⟩ := mem_nhds_iff.mp hforward
  let U : TopologicalSpace.Opens M := ⟨(U₀ : Set M) ∩ V, U₀.isOpen.inter hopenV⟩
  let A := metricChartEuclideanEquiv g p
  let φ := extChartAt I p
  let Φ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x => A (φ x)
  let Ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M := fun z => φ.symm (A.symm z)
  have hinv (x : M) (hx : x ∈ U) : Ψ (Φ x) = x := by
    dsimp only [Ψ, Φ]
    rw [A.symm_apply_apply]
    exact φ.left_inv (by simpa only [φ, extChartAt_source] using hsrc hx.1)
  have hΦsmooth : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ Φ U := by
    exact A.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt.mono (fun _ hx => hsrc hx.1))
  have hlip : LipschitzOnWith K (f ∘ Ψ) (Φ '' (U : Set M)) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [Function.comp_apply, hinv x hx, hinv y hy]
    calc
      edist (f x) (f y) ≤ riemannianEDistOf g x y := hf x y
      _ ≤ (K : ℝ≥0∞) * edist (Φ x) (Φ y) := by
        rw [show edist (Φ x) (Φ y) = _ from edist_metricChartEuclideanEquiv g p x y]
        simpa only [ENNReal.ofReal_coe_nnreal] using (hdist x hx.1 y hy.1).2
  refine ⟨U, ⟨hp₀, hpV⟩, ?_⟩
  intro ε hε
  obtain ⟨q, hq, hqLip, hqapprox⟩ := hlip.exists_contDiff_lipschitz_approx hε
  refine ⟨q ∘ Φ, hq.contMDiff.comp_contMDiffOn hΦsmooth, ?_, ?_⟩
  · intro x hx
    have h := hqapprox (Φ x) ⟨x, hx, rfl⟩
    simpa only [Function.comp_apply, hinv x hx, Real.dist_eq] using h
  · intro x hx v
    have hPhiDiff := (hΦsmooth x hx).contMDiffAt (U.isOpen.mem_nhds hx)
    rw [mvfderiv_comp_apply x
      (hq.contMDiff.mdifferentiableAt (by simp)) (hPhiDiff.mdifferentiableAt (by simp))]
    have hbound := norm_mvfderiv_model_le hqLip (Φ x)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) Φ x v)
    have hfwd := (hV hx.2).2 v
    change ‖mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) Φ x v‖ ≤
      (K : ℝ) * Real.sqrt (g.inner x v v) at hfwd
    refine hbound.trans ((mul_le_mul_of_nonneg_left hfwd K.coe_nonneg).trans ?_)
    exact le_of_eq (by ring)

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Geometry.Operator

private theorem scaled_gluing (g : SmoothRiemannianMetric I M) (f : M → ℝ) (L : ℝ)
    (hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ δ : ℝ, 0 < δ → ∃ u : M → ℝ,
        ContMDiffOn I 𝓘(ℝ) ∞ u U ∧
        (∀ y ∈ U, |u y - f y| ≤ δ) ∧
        ∀ y ∈ U, ∀ v : TangentSpace I y,
          |mvfderiv I u y v| ≤ L * Real.sqrt (g.inner y v v))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧
      (∀ x, |F x - f x| ≤ ε) ∧
      ∀ x, ∀ v : TangentSpace I x,
        |mvfderiv I F x v| ≤ (L + η) * Real.sqrt (g.inner x v v) := by
  have hlocal' : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ δ : ℝ, 0 < δ → ∃ u : M → ℝ,
        ContMDiffOn I 𝓘(ℝ) ∞ u U ∧
        (∀ y ∈ U, |u y - η⁻¹ * f y| ≤ δ) ∧
        ∀ y ∈ U, ∀ v : TangentSpace I y,
          |mvfderiv I u y v| ≤ (η⁻¹ * L) * Real.sqrt (g.inner y v v) := by
    intro x
    obtain ⟨U, hU, hx, hl⟩ := hlocal x
    refine ⟨U, hU, hx, fun δ hδ => ?_⟩
    obtain ⟨u, hu, ha, hd⟩ := hl (η * δ) (mul_pos hη hδ)
    refine ⟨fun y => η⁻¹ * u y, contMDiffOn_const.mul hu, ?_, ?_⟩
    · intro y hy
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hη)]
      have H := mul_le_mul_of_nonneg_left (ha y hy) (inv_nonneg.mpr hη.le)
      simpa only [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] using H
    · intro y hy v
      rw [mvfderiv_const_mul_apply η⁻¹ v
        (((hu y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)),
        abs_mul, abs_of_pos (inv_pos.mpr hη)]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hd y hy v) (inv_nonneg.mpr hη.le)
  obtain ⟨F, hs, ha, hd⟩ := exists_contMDiff_approx_with_mvfderiv_bound_of_local
    g (fun x => η⁻¹ * f x) (η⁻¹ * L) hlocal' (div_pos hε hη)
  refine ⟨fun x => η * F x, contMDiff_const.mul hs, ?_, ?_⟩
  · intro x
    have he : η * F x - f x = η * (F x - η⁻¹ * f x) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul]
    rw [he, abs_mul, abs_of_pos hη]
    have H := mul_le_mul_of_nonneg_left (ha x) hη.le
    simpa only [mul_div_cancel₀ _ hη.ne'] using H
  · intro x v
    rw [mvfderiv_const_mul_apply η v (hs.mdifferentiable (by simp) x), abs_mul, abs_of_pos hη]
    have H := mul_le_mul_of_nonneg_left (hd x v) hη.le
    convert H using 1
    field_simp

/-- Uniform smooth approximation of an intrinsic 1-Lipschitz function, with differential
bound arbitrarily close to one. No completeness or curvature assumption is needed. -/
theorem exists_contMDiff_approx_of_riemannian_lipschitz_sharp
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ F : C^∞⟮I, M; ℝ⟯, (∀ x, |F x - f x| ≤ ε) ∧
      ∀ x, ∀ v : TangentSpace I x,
        |mvfderiv I F x v| ≤ (1 + δ) * Real.sqrt (g.inner x v v) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let K : ℝ≥0 := ⟨Real.sqrt (1 + δ / 2), Real.sqrt_nonneg _⟩
  have hKsq : (K : ℝ) ^ 2 = 1 + δ / 2 := Real.sq_sqrt (by linarith)
  have hK : (1 : ℝ) < K := by nlinarith [K.coe_nonneg]
  have hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ ε' : ℝ, 0 < ε' → ∃ u : M → ℝ,
        ContMDiffOn I 𝓘(ℝ) ∞ u U ∧ (∀ y ∈ U, |u y - f y| ≤ ε') ∧
        ∀ y ∈ U, ∀ v : TangentSpace I y,
          |mvfderiv I u y v| ≤ (K : ℝ) ^ 2 * Real.sqrt (g.inner y v v) := by
    intro x
    obtain ⟨U, hx, hU⟩ := exists_contMDiffOn_lipschitz_approx_with_factor g hf x K hK
    refine ⟨U, U.isOpen, hx, fun ε' hε' => ?_⟩
    obtain ⟨u, hu, ha, hd⟩ := hU ε' hε'
    exact ⟨u, hu, fun y hy => (ha y hy).le, hd⟩
  obtain ⟨F, hF, ha, hd⟩ := scaled_gluing g f ((K : ℝ) ^ 2) hlocal hε
    (show 0 < δ / 2 by linarith)
  refine ⟨⟨F, hF⟩, ha, ?_⟩
  intro x v
  change |mvfderiv I F x v| ≤ _
  simpa only [hKsq, show 1 + δ / 2 + δ / 2 = 1 + δ by ring] using hd x v

end DifferentialGeometry.Geometry.Metric

end
