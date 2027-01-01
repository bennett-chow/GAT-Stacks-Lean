import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.QuadraticVariation

/-! Quantitative nearly isometric small coordinate balls in an elliptic harmonic chart. -/

noncomputable section
open Manifold Set Metric
open scoped Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A smooth parametrization of its exact coordinate ball with two-sided
pointwise length bounds. The inverse is smooth on the actual open image. -/
structure IsMetricBallChart (g : SmoothRiemannianMetric (𝓡 n) M)
    (x : M) (r m L : ℝ) (φ : OpenPartialHomeomorph (Coordinates n) M) : Prop where
  source_eq : φ.source = ball 0 r
  center : φ 0 = x
  smooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ φ.source
  smooth_inverse : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ.symm φ.target
  ellipticity : IsUniformlyEllipticOn g φ φ.source m L

universe u

/-- A chart contributing to the fixed elliptic harmonic radius yields a nearly
isometric coordinate chart at a positive radius depending only on its size,
the dimension and the chosen accuracy. No second derivative bound is used. -/
theorem exists_uniform_near_isometric_chart_radius (n : ℕ) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ < r ∧ ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (x : M), HasEllipticChart g (1 / 2) 2 x r →
      ∃ ψ, IsMetricBallChart g x ρ (1 - ε) (1 + ε) ψ := by
  obtain ⟨ρ, hρ, hρr, hnormal⟩ := exists_uniform_linearized_chart_radius.{u} n hr hε
  refine ⟨ρ, hρ, hρr, ?_⟩
  intro M _ _ _ g x H
  obtain ⟨φ, H⟩ := H
  obtain ⟨A, hA, hQ⟩ := hnormal g x φ H
  let Φ := A.toHomeomorph.transOpenPartialHomeomorph φ
  let ψ := Φ.restr (ball 0 ρ)
  have hmap : MapsTo A (ball 0 ρ) (ball 0 r) := by
    intro z hz
    exact mem_ball_zero_iff.mpr ((hA z).trans_lt (by linarith only [mem_ball_zero_iff.mp hz, hρr]))
  have hsrc : ψ.source = ball 0 ρ :=
    (Φ.restr_source' _ isOpen_ball).trans
      (inter_eq_right.mpr (fun _ hz => H.chart.source_subset (hmap hz)))
  have hf : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ ψ.source := by
    rw [hsrc]
    exact H.chart.smooth.comp A.contDiff.contMDiff.contMDiffOn hmap
  have htarget : ψ.target ⊆ φ '' ball 0 r := by
    rw [← ψ.image_source_eq_target, hsrc]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨A z, hmap hz, rfl⟩
  have hi : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ.symm ψ.target :=
    A.symm.contDiff.contMDiff.comp_contMDiffOn (H.chart.smooth_inverse.mono htarget)
  have hmf (z) (hz : z ∈ ψ.source) (v : Coordinates n) :
      mfderiv (𝓡 n) (𝓡 n) ψ z v = mfderiv (𝓡 n) (𝓡 n) φ (A z) (A v) := by
    change mfderiv (𝓡 n) (𝓡 n) (φ ∘ A) z v = _
    rw [mfderiv_comp_apply z ((H.chart.smooth.contMDiffAt
      (isOpen_ball.mem_nhds (hmap (hsrc ▸ hz)))).mdifferentiableAt (by simp))
      (A.toDiffeomorph.mdifferentiable (by simp) z) v]
    congr 1
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun w => A w) z v = A v
    rw [A.hasFDerivAt.fderiv]
    rfl
  have hc : ψ 0 = x := by change φ (A 0) = x; rw [map_zero, H.chart.center]
  refine ⟨ψ, hsrc, hc, hf, hi, by linarith, by linarith, ?_, ?_⟩
  · intro z hz v
    rw [hmf z hz v]
    have HH := (abs_le.mp (hQ z (hsrc ▸ hz) v)).1
    change (1 - ε) ^ 2 * ‖v‖ ^ 2 ≤ pullbackLengthSq g φ (A z) (A v)
    have he : (1 - ε) ^ 2 ≤ 1 - ε := by nlinarith [mul_nonneg hε.le (by linarith : 0 ≤ 1 - ε)]
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)]
  · intro z hz v
    rw [hmf z hz v]
    have HH := (abs_le.mp (hQ z (hsrc ▸ hz) v)).2
    change pullbackLengthSq g φ (A z) (A v) ≤ (1 + ε) ^ 2 * ‖v‖ ^ 2
    have he : 1 + ε ≤ (1 + ε) ^ 2 := by nlinarith [sq_nonneg ε]
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖)]

end DifferentialGeometry.HarmonicRadius
