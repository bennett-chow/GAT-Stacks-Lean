/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Normed.Ring.ScaleGrowth
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.BallGradientComparison
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientBounds
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.GradientComparison
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! Growth of actual splitting transformations over all admissible radii.
Source: CN15 published Section 3.2, Claim 1, (3.53). -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Matrix Finset MeasureTheory Set
open Geometry.Operator Geometry.Riemannian.VolumeComparison Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory Matrix.Norms.Operator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual local gradient Gram errors and a Ricci lower bound give power
bounds for a positive triangular normalization family and its inverses, over
all available real radii. The normalization at radius two is the identity. -/
theorem linfty_norm_gradient_normalizations_le_rpow_of_ricci_lower
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (hn : 2 ≤ Module.finrank ℝ E) {a R₀ ρ ε : ℝ}
    (ha : 0 ≤ a) (hRρ : R₀ < ρ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p R₀) (-a / R₀ ^ 2))
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (u i) (riemannianBallOf g p ρ))
    (hε : 0 ≤ ε) (hsmall : (k : ℝ) * (doublingConstant (Module.finrank ℝ E) a * ε) ≤ 1 / 2)
    (A : ℝ → Matrix (Fin k) (Fin k) ℝ) (hA₂ : A 2 = 1)
    (hAt : ∀ r ∈ Icc (2 : ℝ) R₀, (A r).IsLowerTriangular)
    (hAp : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ i, 0 < A r i i)
    (hA : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ b, A r i b * u b y) x)
      (gradFun g (fun y => ∑ b, A r j b * u b y) x) - if i = j then 1 else 0|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤ ε)
    {r : ℝ} (hr : r ∈ Icc (2 : ℝ) R₀) :
    let β := (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
      (doublingConstant (Module.finrank ℝ E) a * ε) / Real.log 2
    ‖A r‖ ≤ r ^ β ∧ ‖(A r)⁻¹‖ ≤ r ^ β := by
  classical
  dsimp only
  by_cases hk : k = 0
  · subst k
    have hz (T : Matrix (Fin 0) (Fin 0) ℝ) : T = 0 := Subsingleton.elim _ _
    rw [hz ((A r)⁻¹), hz (A r), norm_zero]
    exact ⟨Real.rpow_nonneg (by linarith [hr.1]) _, Real.rpow_nonneg (by linarith [hr.1]) _⟩
  let : NeZero k := ⟨hk⟩
  let η := (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
    (doublingConstant (Module.finrank ℝ E) a * ε)
  have hη : 0 ≤ η := by
    have hD := (doublingConstant_pos (Module.finrank ℝ E) a hn ha).le
    positivity
  have hpair {s t : ℝ} (hs : s ∈ Icc (2 : ℝ) R₀)
      (ht : t ∈ Icc s (min (2 * s) R₀)) :
      ‖A s * (A t)⁻¹ - 1‖ ≤ η ∧ ‖A t * (A s)⁻¹ - 1‖ ≤ η := by
    have hs0 : 0 < s := by linarith [hs.1]
    have ht0 : 0 < t := hs0.trans_le ht.1
    have htR : t ≤ R₀ := ht.2.trans (min_le_right _ _)
    have htrange : t ∈ Icc (2 : ℝ) R₀ := ⟨hs.1.trans ht.1, htR⟩
    have hRic' : ricciBoundedBelowOn g (riemannianBallOf g p t) (-a / t ^ 2) := by
      have hc : -a / t ^ 2 ≤ -a / R₀ ^ 2 := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        apply div_le_div_of_nonneg_left ha (sq_pos_of_pos ht0)
        nlinarith
      intro x hx v
      exact (mul_le_mul_of_nonneg_right hc (metric_inner_self_nonneg g x v)).trans
        (hRic x (riemannianBallOf_mono g p htR hx) v)
    exact linfty_norm_gradient_transitions_sub_one_le_of_ricci_lower g hg p hn ha hs0
      ht.1 (ht.2.trans (min_le_left _ _)) (htR.trans_lt hRρ) hRic' u hu hε hsmall
      (hAt s hs) (hAt t htrange) (hAp s hs) (hAp t htrange) (hA s hs) (hA t htrange)
  have hunit (s : ℝ) (hs : s ∈ Icc (2 : ℝ) R₀) : IsUnit (A s) := by
    apply (Matrix.isUnit_iff_isUnit_det (A s)).mpr
    apply isUnit_iff_ne_zero.mpr
    apply ne_of_gt
    rw [Matrix.det_of_isLowerTriangular (A s) (hAt s hs)]
    exact Finset.prod_pos fun i _ => hAp s hs i
  let b : ℝ → (Matrix (Fin k) (Fin k) ℝ)ˣ := fun s =>
    if hs : s ∈ Icc (2 : ℝ) R₀ then (hunit s hs).unit else 1
  have hb (s : ℝ) (hs : s ∈ Icc (2 : ℝ) R₀) : (b s : Matrix (Fin k) (Fin k) ℝ) = A s := by
    simp only [b, dite_eq_left hs, IsUnit.unit_spec]
  have hbinv (s : ℝ) (hs : s ∈ Icc (2 : ℝ) R₀) :
      (↑((b s)⁻¹) : Matrix (Fin k) (Fin k) ℝ) = (A s)⁻¹ := by
    rw [Matrix.coe_units_inv, hb s hs]
  have hb₂ : (b 2 : Matrix (Fin k) (Fin k) ℝ) = 1 :=
    (hb 2 ⟨le_rfl, hr.1.trans hr.2⟩).trans hA₂
  have hbi₂ : (↑((b 2)⁻¹) : Matrix (Fin k) (Fin k) ℝ) = 1 := by
    simp only [Matrix.coe_units_inv, hb₂, inv_one]
  have h := Units.norm_and_inv_le_rpow_of_scale_transition_bounds b
    (q := 2) (r₀ := 2) (r₁ := R₀) (by norm_num) (by norm_num) hη
    (fun s hs t ht => by
      rw [hb t ⟨hs.1.trans ht.1, ht.2.trans (min_le_right _ _)⟩, hbinv s hs]
      exact (hpair hs ht).2)
    (fun s hs t ht => by
      rw [hb s hs, hbinv t ⟨hs.1.trans ht.1, ht.2.trans (min_le_right _ _)⟩]
      exact (hpair hs ht).1) hr
  rw [hb r hr, hbinv r hr, hb₂, hbi₂, norm_one, one_mul] at h
  simpa only [show (2 : ℝ) * (r / 2) = r by ring] using h
/-- The actual gradients inherit sublinear power growth from the normalizations,
with no additional dimension factor in the pointwise row estimate. -/
theorem sqrt_inner_gradFun_le_rpow_of_ricci_lower
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (hn : 2 ≤ Module.finrank ℝ E) {a R₀ ρ ε : ℝ}
    (ha : 0 ≤ a) (hRρ : R₀ < ρ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p R₀) (-a / R₀ ^ 2))
    {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) 1 (u i) (riemannianBallOf g p ρ))
    (hε : 0 ≤ ε) (hsmall : (k : ℝ) * (doublingConstant (Module.finrank ℝ E) a * ε) ≤ 1 / 2)
    (A : ℝ → Matrix (Fin k) (Fin k) ℝ) (hA₂ : A 2 = 1)
    (hAt : ∀ r ∈ Icc (2 : ℝ) R₀, (A r).IsLowerTriangular)
    (hAp : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ i, 0 < A r i i)
    (hA : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ i j, (∫ x, |g.inner x
      (gradFun g (fun y => ∑ b, A r i b * u b y) x)
      (gradFun g (fun y => ∑ b, A r j b * u b y) x) - if i = j then 1 else 0|
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤ ε)
    (hgrad : ∀ r ∈ Icc (2 : ℝ) R₀, ∀ x ∈ riemannianBallOf g p r, ∀ j,
      Real.sqrt (g.inner x (gradFun g (fun y => ∑ b, A r j b * u b y) x)
        (gradFun g (fun y => ∑ b, A r j b * u b y) x)) ≤ 1 + ε)
    {r : ℝ} (hr : r ∈ Icc (2 : ℝ) R₀) {x : M} (hx : x ∈ riemannianBallOf g p r)
    (i : Fin k) :
    let β := (8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) *
      (doublingConstant (Module.finrank ℝ E) a * ε) / Real.log 2
    Real.sqrt (g.inner x (gradFun g (u i) x) (gradFun g (u i) x)) ≤ (1 + ε) * r ^ β := by
  have hmat := (linfty_norm_gradient_normalizations_le_rpow_of_ricci_lower
    g hg p hn ha hRρ hRic u hu hε hsmall A hA₂ hAt hAp hA hr).2
  have hunit : IsUnit (A r) := by
    apply (Matrix.isUnit_iff_isUnit_det (A r)).mpr
    apply isUnit_iff_ne_zero.mpr
    apply ne_of_gt
    rw [Matrix.det_of_isLowerTriangular (A r) (hAt r hr)]
    exact Finset.prod_pos fun j _ => hAp r hr j
  have hU : IsOpen (riemannianBallOf g p ρ) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g p) continuous_const
  have hxU : x ∈ riemannianBallOf g p ρ :=
    riemannianBallOf_mono g p (hr.2.trans hRρ.le) hx
  have hdiff (j : Fin k) : MDifferentiableAt I 𝓘(ℝ, ℝ) (u j) x :=
    ((hu j).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by norm_num)
  have hbound := sqrt_inner_gradFun_le_inv_norm_mul_of_matrix_rows
    g (A r) hunit u hdiff (hgrad r hr x hx) i
  exact (hbound.trans (mul_le_mul_of_nonneg_right hmat (by positivity))).trans_eq (mul_comm _ _)
end DifferentialGeometry
