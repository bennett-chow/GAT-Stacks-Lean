import RicciFlow.CheegerNaber2015.CodimensionTwo.DiskEstimates.Distances

/-! Uniform original and coordinate gradient bounds on interior comparison disks. -/
noncomputable section
open Manifold Set Metric Bundle
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
variable {n : ℕ}
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Euc n) M ∞} {r m L : ℝ}

theorem embedded_disk_gradient_bound [NeZero (Module.finrank ℝ (Euc n))]
    [SigmaCompactSpace M] [ConnectedSpace M] (hg : RiemannianMetricComplete g)
    {s t b A : ℝ} (hs : 0 < s) (hsr : s < r) (ht : 0 ≤ t) (htr : t < r)
    (hb : 0 < b) (hgap : L * t + 4 * b ≤ s * m) (hA : 0 ≤ A)
    (hsrc : ball (0 : Euc n) r ⊆ Φ.source)
    (hE : HarmonicRadius.IsUniformlyEllipticOn g Φ (ball 0 r) m L)
    {w : M → ℝ} (hw : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ w (Φ '' ball 0 s))
    (hbound : ∀ x ∈ Φ '' ball 0 s, |w x| ≤ A)
    (hharm : ∀ x ∈ Φ '' ball 0 s, laplacian (LeviCivita g) g w x = 0)
    (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ))) {z : Euc n} (hz : z ∈ closedBall 0 t) :
    Real.sqrt (normGradSqFun g w (Φ z)) ≤
      Real.sqrt (4 * chengYauEnergyConstant n * (b⁻¹ ^ 2 + 1) * A ^ 2) := by
  have hbsub := embedded_disk_movingBall_subset hs hsr ht htr
    (show 0 ≤ 4 * b by positivity) hgap hsrc hE hz
  have hloc : ricciBoundedBelowOn g (riemannianBallOf g (Φ z) (4 * b))
      (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-(1 ^ 2))) := by
    simpa only [finrank_euclideanSpace_fin, one_pow, mul_neg, mul_one] using
      (ricciBoundedBelowOn_of_global (s := riemannianBallOf g (Φ z) (4 * b)) hRic)
  have h := normGradSq_le_chengYau_of_harmonic_bound g hg (Φ z) (c := 0) hb
    (show (0 : ℝ) ≤ 1 by norm_num)
    hA (hw.mono hbsub) (fun y hy => by simpa using hbound y (hbsub hy))
    (fun y hy => hharm y (hbsub hy)) hloc (y := Φ z) (by
      change riemannianEDistOf g _ _ ≤ _
      rw [riemannianEDistOf_self]
      exact zero_le)
  apply Real.sqrt_le_sqrt
  simpa only [finrank_euclideanSpace_fin, one_pow] using h

omit [T2Space M] in
theorem embedded_disk_lipschitzOn_of_gradient {t A : ℝ} (hA : 0 ≤ A)
    (ht : t ≤ r) (hsrc : ball (0 : Euc n) r ⊆ Φ.source)
    (hE : HarmonicRadius.IsUniformlyEllipticOn g Φ (ball 0 r) m L)
    {w : M → ℝ} (hw : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ w (Φ '' ball 0 t))
    (hgrad : ∀ z ∈ ball 0 t, Real.sqrt (normGradSqFun g w (Φ z)) ≤ A) :
    LipschitzOnWith (Real.toNNReal (A * L)) (w ∘ Φ) (ball 0 t) := by
  have hs := (ball_subset_ball ht).trans hsrc
  have hop : IsOpen (Φ '' ball 0 t) := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    isOpen_ball hs
  have hf := (Φ.contMDiffOn_toFun.mono hs)
  have hdiff := contMDiffOn_iff_contDiffOn.mp (hw.comp hf (mapsTo_image ..))
  apply (convex_ball _ _).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z hz => (hdiff.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
  intro z hz
  apply NNReal.coe_le_coe.mp
  apply (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hA hE.upper_nonneg) _).trans
    (Real.le_coe_toNNReal _)
  intro v
  have hws := (hw.contMDiffAt (hop.mem_nhds ⟨z,hz,rfl⟩)).mdifferentiableAt (by simp)
  have hΦ := Φ.mdifferentiableAt (by simp) (hs hz)
  have hd := mfderiv_comp_apply z hws hΦ v
  rw [mfderiv_eq_fderiv] at hd
  change fderiv ℝ (w ∘ Φ) z v = _ at hd
  change |fderiv ℝ (w ∘ Φ) z v| ≤ _
  rw [hd]
  rw [← inner_gradFun g w (Φ z) (mfderiv (𝓡 n) (𝓡 n) Φ z v)]
  have hcs := g.abs_metric_inner_le_sqrt_metric_quadratic (Φ z) (gradFun g w (Φ z))
    (mfderiv (𝓡 n) (𝓡 n) Φ z v)
  have hl := Real.sqrt_le_sqrt (hE.upper z (ball_subset_ball ht hz) v)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hE.upper_nonneg, Real.sqrt_sq (norm_nonneg _)] at hl
  exact hcs.trans ((mul_le_mul (hgrad z hz) hl (Real.sqrt_nonneg _) hA).trans_eq
    (mul_assoc ..).symm)

end DifferentialGeometry
