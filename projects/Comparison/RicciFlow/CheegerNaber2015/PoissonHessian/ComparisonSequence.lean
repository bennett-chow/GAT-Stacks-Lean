/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.SmoothReplacements
import RicciFlow.CheegerNaber2015.PoissonHessian.NestedHarmonicJets
import RicciFlow.CheegerNaber2015.PoissonHessian.CoordinateCalculus

/-! # Harmonic comparison on a single nested sequence of original geodesic balls -/

noncomputable section
open Set Manifold Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.PoissonHessian
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
  Tensor0SBundle Integral.Measure Integral.L2 HarmonicRadius

def comparisonRadius (R : ℝ) (i : ℕ) := R * (1/2:ℝ) ^ i

theorem comparisonRadius_pos {R : ℝ} (hR : 0 < R) (i : ℕ) : 0 < comparisonRadius R i :=
  mul_pos hR (pow_pos (by norm_num) _)

theorem comparisonRadius_le {R : ℝ} (hR : 0 ≤ R) (i : ℕ) : comparisonRadius R i ≤ R :=
  mul_le_of_le_one_right hR (pow_le_one₀ (by norm_num) (by norm_num))

@[simp] theorem comparisonRadius_zero (R : ℝ) : comparisonRadius R 0 = R := by
  simp [comparisonRadius]

theorem comparisonRadius_succ (R : ℝ) (j : ℕ) : comparisonRadius R (j+1) = comparisonRadius R j/2 :=
  by simp [comparisonRadius,pow_succ]; ring

theorem comparisonRadius_succ_le {R : ℝ} (hR : 0 ≤ R) (j : ℕ) :
    comparisonRadius R (j+1) ≤ comparisonRadius R j := by
  rw [comparisonRadius_succ]
  have h : 0 ≤ comparisonRadius R j := mul_nonneg hR (by positivity)
  linarith

/-- Pick a dyadic radius comparable to the actual test radius, with the test ball inside its
fixed Schauder fraction. -/
theorem exists_comparisonRadius {R t s : ℝ} (hR : 0 < R) (ht : 0 < t) (hs : 0 < s)
    (hsmall : s ≤ t * R) : ∃ j : ℕ, s ≤ t * comparisonRadius R j ∧
      comparisonRadius R j < (2/t)*s := by
  let d := s/(t*R)
  have hd : 0 < d := div_pos hs (mul_pos ht hR)
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hd ((div_le_one (mul_pos ht hR)).mpr hsmall)
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have h₁ := (div_le_iff₀ (mul_pos ht hR)).mp hhi
  have h₂ := (lt_div_iff₀ (mul_pos ht hR)).mp hlo
  rw [pow_succ] at h₂
  refine ⟨j,by dsimp only [comparisonRadius]; linarith only [h₁],?_⟩
  rw [div_mul_eq_mul_div,lt_div_iff₀ ht]
  dsimp only [comparisonRadius]
  linarith only [h₂]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle (𝓡 n) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The approximations and errors all refer to the same original smooth datum and metric. -/
structure ComparisonSequence (g : SmoothRiemannianMetric (𝓡 n) M) (x : M)
    (f : M → ℝ) (R : ℝ) where
  scalar : ℕ → M → ℝ
  smooth : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (scalar j)
  harmonic : ∀ j, ∀ y ∈ riemannianBallOf g x (comparisonRadius R j),
    laplacian (LeviCivita g) g (scalar j) y = 0
  bound : ∀ j, ∀ y ∈ riemannianBallOf g x (comparisonRadius R j), |scalar j y| ≤ 1
  error : ∀ j, ∀ y ∈ riemannianBallOf g x (comparisonRadius R j),
    |scalar j y - f y| ≤ smoothReplacementFactor n * comparisonRadius R j ^ 2
  energy : ∀ j, (⨍ z in riemannianBallOf g x (comparisonRadius R j / 2),
    normSq0S g z 2 (hessTensorAt g (fun w => f w - scalar j w) z)
    ∂riemannianVolumeMeasure (𝓡 n) M g) ≤ smoothReplacementEnergy n

theorem exists_comparisonSequence {g : SmoothRiemannianMetric (𝓡 n) M}
    (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ n) (x y : M) {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1 / 8)
    (hfar : 12 * R ≤ (riemannianEDistOf g x y).toReal)
    (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)))
    (f : compactlySupportedSmoothFunctions (𝓡 n) M) (hbound : ∀ z, |f.val z| ≤ 1)
    (hΔ : ∀ z ∈ riemannianBallOf g x (2 * R), |laplacian (LeviCivita g) g f.val z| ≤ 1) :
    Nonempty (ComparisonSequence g x f.val R) := by
  have hdim : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  have h (j : ℕ) := exists_smooth_harmonic_comparison g hg (by simpa only [hdim] using hn) x y
    (comparisonRadius_pos hR j) ((comparisonRadius_le hR.le j).trans hR')
    (by linarith [comparisonRadius_le hR.le j]) (by simpa only [hdim] using hRic) f hbound
    (fun z hz => hΔ z (riemannianBallOf_mono g x (by linarith [comparisonRadius_le hR.le j]) hz))
  simp only [hdim] at h
  choose b hb hh hbnd he hE using h
  exact ⟨⟨b,hb,hh,hbnd,he,hE⟩⟩

variable {g : SmoothRiemannianMetric (𝓡 n) M} {x : M} {f : M → ℝ} {R : ℝ}

omit [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)] in
theorem ComparisonSequence.increment (h : ComparisonSequence g x f R) (hR : 0 < R) (i : ℕ) :
    let v (y : M) := h.scalar (i+1) y - h.scalar i y
    let s := comparisonRadius R (i+1)
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v ∧
      (∀ y ∈ riemannianBallOf g x s, laplacian (LeviCivita g) g v y = 0) ∧
      ∀ y ∈ riemannianBallOf g x s, |v y| ≤ (5 * smoothReplacementFactor n) * s ^ 2 := by
  let U := riemannianBallOf g x (comparisonRadius R (i+1))
  have hsub := riemannianBallOf_mono g x (comparisonRadius_succ_le hR.le i)
  refine ⟨(h.smooth _).sub (h.smooth _),fun y hy => ?_,fun y hy => ?_⟩
  · rw [laplacian_sub_at_of_contMDiffAt _ _ (h.smooth _).contMDiffAt (h.smooth _).contMDiffAt,
      h.harmonic _ _ hy,h.harmonic _ _ (hsub hy),sub_self]
  · have ha := h.error (i+1) y hy
    have hb := h.error i y (hsub hy)
    have hh := abs_sub_le (h.scalar (i+1) y) (f y) (h.scalar i y)
    rw [abs_sub_comm (f y)] at hh
    rw [comparisonRadius_succ] at ha ⊢
    linarith only [hh,ha,hb]

end DifferentialGeometry.PoissonHessian
