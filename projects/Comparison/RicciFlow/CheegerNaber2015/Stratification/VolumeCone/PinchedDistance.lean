/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.OriginalContraction

/-! Vanishing normalized quadratic distance distortion on each fixed rescaled observation ball. -/
noncomputable section

open Manifold Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Connection Geometry.Operator Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.L2 Analysis
  Analysis.Parabolic.TensorSpectral

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩


/-- From the original two Bishop ratios one obtains a common family of radial
contractions. For each fixed dilation and ball their scaled squared-distance
defect converges to zero in product-volume mean. The sharp contraction
comparison is retained for recovering outward rays in the limit. -/
theorem exists_radial_contractions_of_pinched_window (hn : 2 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (o : ∀ i, M i)
    {t L δ : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hδlim : Tendsto δ atTop (𝓝 0))
    (hpin : ∀ i, logVolumeRatio (g i) 1 (o i) (L i * t i) -
      logVolumeRatio (g i) 1 (o i) (t i / L i) ≤ δ i) :
    let d := fun i (x y : M i) => (riemannianEDistOf (g i) x y).toReal
    let B := fun i => riemannianBallOf (g i) (o i)
    let μ := fun i => riemannianVolumeMeasure (𝓡 n) (M i) (g i)
    let m := n - 1
    ∃ P : ∀ i, ℝ → M i → M i, (∀ i a, AEMeasurable (P i a) (μ i)) ∧
      (∀ i a, a ∈ Icc (0 : ℝ) 1 → ∀ x, d i (o i) (P i a x) = a*d i (o i) x) ∧
      (∀ i a, a ∈ Ioc (0 : ℝ) 1 → ∀ R (e : M i → ℝ≥0∞), Measurable e →
        (∫⁻ x in B i R, e (P i a x) ∂μ i) ≤ ENNReal.ofReal (a⁻¹^n * Real.exp ((m : ℝ)*R)) *
          ∫⁻ z in B i (a*R), e z ∂μ i) ∧
      ∀ a ∈ Ioc (0 : ℝ) 1, ∀ R > 0, ∀ ε > 0, ∀ᶠ i in atTop,
        let S := B i (t i * R)
        (∫⁻ p in S ×ˢ S, ‖quadraticContractionError (d i) (o i) a (P i a) p.1 p.2‖ₑ
          ∂(μ i).prod (μ i)) ≤ ENNReal.ofReal (ε * t i ^ 2) * ((μ i) S)^2 := by
  intro d B μ m
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (show n ≠ 0 by omega)⟩
  have hp (i : ℕ) := exists_original_radial_contraction (g i) (hg i)
    (by simpa only [finrank_euclideanSpace_fin] using hn) (o i) (q := 1) zero_le_one
    (by simpa only [finrank_euclideanSpace_fin, one_pow, mul_neg, mul_one] using hRic i)
  simp only [finrank_euclideanSpace_fin, one_mul] at hp
  choose P hrad hmeas hcon hdist using hp
  refine ⟨P, hmeas, hrad, hcon, ?_⟩
  intro a ha R hR ε hε
  let r := fun i => t i * R
  let S := fun i => B i (r i)
  let U := fun i => B i (6*r i)
  let T := fun i => B i (3*r i)
  let A := fun i => (μ i).real (S i)
  let V := fun i => (μ i).real (U i)
  let D := fun i => (μ i).real (T i)
  have hr i : 0 < r i := mul_pos (ht i) hR
  have hA i : 0 < A i := riemannianBall_volume_real_pos _ (hg i) _ (hr i)
  have hV i : 0 < V i := riemannianBall_volume_real_pos _ (hg i) _ (by positivity [hr i])
  have hD i : 0 < D i := riemannianBall_volume_real_pos _ (hg i) _ (by positivity [hr i])
  obtain ⟨f, hf, hval, hgrad, _, hhess⟩ := exists_radial_potentials_tendsto_hessian_of_pinching M hn
    g hg hRic o ht htlim hL hδlim hpin (R := 6*R) (by positivity)
  have h6 (i : ℕ) : t i * (6*R) = 6*r i := by dsimp [r]; ring
  have h3 (i : ℕ) : (6*r i)/2 = 3*r i := by ring
  simp only [h6, h3] at hf hval hgrad hhess
  let z := fun i => (∫ x in U i, (f i x - d i (o i) x ^ 2)^2 ∂μ i) / ((6*r i)^4 * V i)
  let w := fun i => (∫ x in U i, (g i).inner x
    (gradFun (g i) (f i) x - gradFun (g i) (fun y => d i (o i) y ^ 2) x)
    (gradFun (g i) (f i) x - gradFun (g i) (fun y => d i (o i) y ^ 2) x) ∂μ i) /
      ((6*r i)^2 * V i)
  let h := fun i => (∫ x in T i, normSq0S (g i) x 2
    (hessTensorAt (g i) (f i) x - (2 : ℝ) • metricTensor0S (g i) x) ∂μ i) / D i
  change Tendsto z atTop (𝓝 0) at hval
  change Tendsto w atTop (𝓝 0) at hgrad
  change Tendsto h atTop (𝓝 0) at hhess
  let η := fun i => 36 * Real.sqrt (max (z i) (max (w i) (h i)))
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η, max_self, Real.sqrt_zero, mul_zero] using
      ((hval.max (hgrad.max hhess)).sqrt.const_mul 36)
  let K := fun i => a⁻¹^n * Real.exp ((m : ℝ)*r i)
  let C := fun i => 8 * (2:ℝ)^m * Real.exp ((m : ℝ)*(2*r i)) + 4
  let bound := fun i => a⁻¹ * K i * C i * η i * R^2 * (V i / A i)
  have hrs : Tendsto r atTop (𝓝 0) := by simpa [r] using htlim.mul_const R
  have hK : Tendsto K atTop (𝓝 (a⁻¹^n)) := by
    have H := Real.continuous_exp.continuousAt.tendsto.comp (hrs.const_mul (m : ℝ))
    simpa only [K, Function.comp_apply, mul_zero, Real.exp_zero, mul_one] using H.const_mul (a⁻¹^n)
  have hC : Tendsto C atTop (𝓝 (8*(2:ℝ)^m+4)) := by
    have H := Real.continuous_exp.continuousAt.tendsto.comp ((hrs.const_mul 2).const_mul (m : ℝ))
    simpa only [C, Function.comp_apply, mul_zero, Real.exp_zero, mul_one] using
      ((H.const_mul (8*(2:ℝ)^m)).add_const 4)
  have hrat := tendsto_ball_volume_ratio_of_pinched_window M (by omega) g hg hRic o ht htlim hL
    hδlim hpin hR (show 0 < 6*R by positivity)
  have hrat' : Tendsto (fun i => V i / A i) atTop (𝓝 (((6*R) / R)^n)) := by
    simpa only [V, A, U, S, B, μ, r, ← h6] using hrat
  have hbound : Tendsto bound atTop (𝓝 0) := by
    simpa only [bound, mul_zero, zero_mul] using
      (((((hK.const_mul a⁻¹).mul hC).mul hη).mul_const (R^2)).mul hrat')
  filter_upwards [hf, hbound.eventually_le_const hε] with i hi hsmall
  have hξ : 0 ≤ max (z i) (max (w i) (h i)) := le_trans
    (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity [hV i] : 0 ≤ (6*r i)^4 * V i))
    (le_max_left _ _)
  let ξ := Real.sqrt (max (z i) (max (w i) (h i)))
  have hξ0 : 0 ≤ ξ := Real.sqrt_nonneg _
  have hξ2 : ξ^2 = max (z i) (max (w i) (h i)) := Real.sq_sqrt hξ
  have hηi : 0 ≤ η i := mul_nonneg (by norm_num) hξ0
  have hH := (div_le_iff₀ (hD i)).mp
    ((le_max_right (w i) (h i)).trans ((le_max_right _ _).trans_eq hξ2.symm))
  have hW := (div_le_iff₀ (mul_pos (sq_pos_of_pos (by positivity [hr i])) (hV i))).mp
    ((le_max_left (w i) (h i)).trans ((le_max_right _ _).trans_eq hξ2.symm))
  have hZ := (div_le_iff₀ (mul_pos (pow_pos (by positivity [hr i]) 4) (hV i))).mp
    ((le_max_left (z i) _).trans_eq hξ2.symm)
  have hE := hdist i a ha (r i) (hr i) (f i) hi.1 hi.2.2.2.2 hi.2.2.2.1 hi.2.2.1
    (η i) hηi (hH.trans (by
      change ξ^2 * D i ≤ (36*ξ)^2 * D i
      gcongr; nlinarith))
    (hW.trans (by
      change ξ^2 * ((6*r i)^2 * V i) ≤ ((36*ξ)*r i)^2 * V i
      nlinarith [mul_nonneg (sq_nonneg (ξ*r i)) (hV i).le]))
    (hZ.trans_eq (by change ξ^2 * ((6*r i)^4 * V i) = ((36*ξ)*r i^2)^2 * V i; ring))
  apply hE.trans
  have hmss : (μ i) (S i) = ENNReal.ofReal (A i) :=
    (ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp (hA i)).2.ne).symm
  change ENNReal.ofReal (a⁻¹ * K i * C i * η i * r i^2 * A i * V i) ≤
    ENNReal.ofReal (ε*t i^2) * (μ i (S i))^2
  rw [hmss, ← ENNReal.ofReal_pow (hA i).le, ← ENNReal.ofReal_mul (mul_nonneg hε.le (sq_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hfac : a⁻¹ * K i * C i * η i * r i^2 * A i * V i =
      bound i * (t i^2 * A i^2) := by
    dsimp only [bound, r]
    field_simp [(hA i).ne']
  rw [hfac]
  exact (mul_le_mul_of_nonneg_right hsmall (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
    (mul_assoc _ _ _).symm

end DifferentialGeometry
