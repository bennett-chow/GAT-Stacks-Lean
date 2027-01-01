/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.Distance.Approximation
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Smooth intrinsic slice tests with arbitrarily small loss of slope

The local construction adapts the metric-normalized charts of
`Geometry/Metric/Approximation/LocalLipschitz` to a variable distortion.
Rescaling the local data before applying the partition of unity makes its
additive derivative loss arbitrarily small. Completeness is unnecessary.
-/
noncomputable section
open Bundle Manifold Filter Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem chartDerivativeBound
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


private theorem localSharpApprox [RegularSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y) (p : M)
    (K : ℝ≥0) (hK : 1 < (K : ℝ)) :
    ∃ U : TopologicalSpace.Opens M, p ∈ U ∧ ∀ ε : ℝ, 0 < ε →
      ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U ∧
        (∀ x ∈ U, |u x - f x| < ε) ∧
        ∀ x ∈ U, ∀ v : TangentSpace I x,
          |mvfderiv (I := I) u x v| ≤ ((K : ℝ) * K) * Real.sqrt (g.inner x v v) := by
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
    have hbound := chartDerivativeBound hqLip (Φ x)
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) Φ x v)
    have hfwd := (hV hx.2).2 v
    change ‖mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) Φ x v‖ ≤
      (K : ℝ) * Real.sqrt (g.inner x v v) at hfwd
    exact hbound.trans
      ((mul_le_mul_of_nonneg_left hfwd K.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)

variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

/-- Smooth a real observation which is one-Lipschitz for the possibly
incomplete Riemannian length metric. The uniform error and excess gradient
bound can be prescribed independently. -/
theorem closedSlice_exists_smooth_test_of_intrinsic_lipschitz
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (lip : ∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, |u x - f x| ≤ ε) ∧
      ∀ x, Real.sqrt (normGradSqFun g u x) ≤ 1 + η := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let δ := η / 2
  have hδ : 0 < δ := half_pos hη
  let K : ℝ≥0 := ⟨Real.sqrt (1+δ),Real.sqrt_nonneg _⟩
  have sq : (K : ℝ) * K = 1 + δ := by
    change Real.sqrt (1 + δ) * Real.sqrt (1 + δ) = 1 + δ
    exact Real.mul_self_sqrt (by linarith)
  have hK : 1 < (K : ℝ) := by
    by_contra! small
    have le := mul_le_mul small small K.coe_nonneg zero_le_one
    linarith
  let F (x : M) := δ⁻¹ * f x
  let L := δ⁻¹ * ((K : ℝ) * K)
  have localData (x : M) := localSharpApprox g lip x K hK
  obtain ⟨u,su,approx,deriv⟩ := exists_contMDiff_approx_with_mvfderiv_bound_of_local g F L (by
    intro x
    obtain ⟨U,hx,localTest⟩ := localData x
    refine ⟨U,U.isOpen,hx,?_⟩
    intro d hd
    obtain ⟨v,sv,av,dv⟩ := localTest (δ*d) (mul_pos hδ hd)
    refine ⟨fun y => δ⁻¹ * v y,contMDiffOn_const.mul sv,?_,?_⟩
    · intro y hy
      change |δ⁻¹ * v y - δ⁻¹ * f y| ≤ d
      rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hδ)]
      calc
        _ ≤ δ⁻¹ * (δ*d) := mul_le_mul_of_nonneg_left (av y hy).le (inv_nonneg.mpr hδ.le)
        _ = d := by field_simp
    · intro y hy w
      rw [mvfderiv_const_mul_apply _ w (((sv y hy).contMDiffAt
        (U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp))]
      rw [abs_mul,abs_of_pos (inv_pos.mpr hδ)]
      exact (mul_le_mul_of_nonneg_left (dv y hy w) (inv_nonneg.mpr hδ.le)).trans_eq
        (mul_assoc _ _ _).symm) (div_pos hε hδ)
  refine ⟨fun x => δ * u x,contMDiff_const.mul su,?_,?_⟩
  · intro x
    have eq : δ * u x - f x = δ * (u x - F x) := by dsimp only [F]; field_simp
    rw [eq,abs_mul,abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (approx x) hδ.le).trans_eq (by field_simp)
  · intro x
    apply grad_norm_le_of_mvfderiv_bound g (by linarith : 0 ≤ 1+η)
    intro w
    rw [mvfderiv_const_mul_apply δ w (su.mdifferentiableAt (by simp)),abs_mul,abs_of_pos hδ]
    have coeff : δ * (L+1) = 1+η := by
      simp only [L,mul_add,← mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul,mul_one,sq]
      dsimp only [δ]
      ring
    exact (mul_le_mul_of_nonneg_left (deriv x w) hδ.le).trans_eq (by rw [← mul_assoc,coeff])

end RicciFlow.VolumeDichotomy
