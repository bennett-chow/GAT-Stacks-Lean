/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicIsometry
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius
import RicciFlow.CheegerNaber2015.Splitting.Euclidean

/-! Fixed-ellipticity harmonic coordinates in Euclidean space and their isometric images -/

noncomputable section
open Manifold Set
open scoped ENNReal Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry
open HarmonicRadius Geometry.Operator Geometry.Connection

private theorem euclidean_coord_harmonic {n : ℕ} (i : Fin n) (y : Coordinates n) :
    laplacian (LeviCivita euclideanMetric) euclideanMetric
      (fun w : Coordinates n => w i) y = 0 := by
  let v (a : Fin n) := EuclideanSpace.single a (1 : ℝ)
  have hs : IsComponentSplittingOnBall euclideanMetric (fun a => inner ℝ (v a)) y 1 1 :=
    isComponentSplittingOnBall_euclidean_orthonormal (v := v)
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)) y zero_lt_one zero_lt_one
  have hy : y ∈ riemannianBallOf euclideanMetric y 1 := by
    change riemannianEDistOf euclideanMetric y y < ENNReal.ofReal 1
    rw [riemannianEDistOf_self, ENNReal.ofReal_one]
    exact zero_lt_one
  have hfun : inner ℝ (v i) = fun w : Coordinates n => w i := by
    funext w
    simp only [v, EuclideanSpace.inner_single_left, map_one, one_mul]
  exact hfun ▸ hs.harmonic i y hy

/-- Affine orthonormal coordinates give an admissible chart at every radius. -/
theorem HarmonicRadius.hasEllipticChart_euclidean {n : ℕ} (x : Coordinates n) {r : ℝ} (hr : 0 < r) :
    HasEllipticChart euclideanMetric (1 / 2) 2 x r := by
  let φ := (Homeomorph.subRight x).symm.toOpenPartialHomeomorph
  have hf : (φ : Coordinates n → Coordinates n) = fun z => z + x := rfl
  have hi : (φ.symm : Coordinates n → Coordinates n) = fun w => w - x := rfl
  have hcoeff (i j : Fin n) :
      coefficient euclideanMetric φ i j = fun _ => if i = j then 1 else 0 := by
    funext z
    unfold coefficient
    have hder : fderiv ℝ (fun z : Coordinates n => z + x) z =
        ContinuousLinearMap.id ℝ _ := ((hasFDerivAt_id z).add_const x).fderiv
    rw [hf, mfderiv_eq_fderiv, hder]
    exact orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ)) i j
  refine ⟨φ, IsChart.elliptic_of_normalized_entries ?_ ?_⟩
  · refine ⟨hr, fun _ _ => mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hf]
    · rw [hf]
      exact (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
    · rw [hi]
      exact (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
    · intro i y _
      change laplacian (LeviCivita euclideanMetric) euclideanMetric
        (fun w : Coordinates n => w i - x i) y = 0
      have hd (w : Coordinates n) : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun z => z i) w :=
        (EuclideanSpace.proj i : Coordinates n →L[ℝ] ℝ).mdifferentiableAt
      exact (laplacian_sub_const (LeviCivita euclideanMetric) euclideanMetric (x i) hd y).trans
        (euclidean_coord_harmonic i y)
    · intro i j k
      simp [hcoeff, uniformNormOn]
  · intro z _ i j
    simp only [hcoeff, sub_self, abs_zero]
    positivity

theorem HarmonicRadius.ellipticHarmonicRadius_euclidean {n : ℕ} (x : Coordinates n) :
    ellipticHarmonicRadius euclideanMetric (1 / 2) 2 x = ⊤ := by
  apply top_unique
  by_contra! h
  obtain ⟨r, _, hr, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  exact (not_lt_of_ge (hasEllipticChart_euclidean x (ENNReal.ofReal_pos.mp
    (bot_le.trans_lt hr))).le_radius) hr

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace (Coordinates n) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- Smooth Riemannian isometries preserve the actual spectral length bounds as
well as the harmonic chart conditions. -/
theorem HarmonicRadius.IsEllipticChart.trans_isometry
    {g : SmoothRiemannianMetric (𝓡 n) M} {h : SmoothRiemannianMetric (𝓡 n) N}
    (J : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (hJ : Diffeomorph.pullbackMetricCross h J = g)
    {x : M} {r m L : ℝ} {φ : OpenPartialHomeomorph (Coordinates n) M}
    (H : IsEllipticChart g m L x r φ) :
    IsEllipticChart h m L (J x) r (φ.transHomeomorph J.toHomeomorph) := by
  let ψ := φ.transHomeomorph J.toHomeomorph
  have hQ (z : Coordinates n) (hz : z ∈ Metric.ball 0 r) (v : Coordinates n) :
      h.inner (ψ z) (mfderiv (𝓡 n) (𝓡 n) ψ z v) (mfderiv (𝓡 n) (𝓡 n) ψ z v) =
        g.inner (φ z) (mfderiv (𝓡 n) (𝓡 n) φ z v) (mfderiv (𝓡 n) (𝓡 n) φ z v) := by
    have hder := mfderiv_comp_apply (I := 𝓡 n) (I' := 𝓡 n) (I'' := 𝓡 n) z
      (J.mdifferentiable (by simp) (φ z))
      ((H.chart.smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)) v
    change h.inner (J (φ z)) (mfderiv _ _ (J ∘ φ) z v) (mfderiv _ _ (J ∘ φ) z v) = _
    rw [hder, ← hJ]
    exact (Diffeomorph.pullbackMetricCross_inner h J (φ z) _ _).symm
  refine ⟨H.chart.trans_isometry J hJ, H.ellipticity.lower_pos, H.ellipticity.upper_nonneg,
    fun z hz v => ?_, fun z hz v => ?_⟩
  · exact (H.ellipticity.lower z hz v).trans_eq (hQ z hz v).symm
  · exact (hQ z hz v).trans_le (H.ellipticity.upper z hz v)

theorem ellipticHarmonicRadius_eq_of_isometric_diffeomorph
    {g : SmoothRiemannianMetric (𝓡 n) M} {h : SmoothRiemannianMetric (𝓡 n) N}
    (J : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (hJ : Diffeomorph.pullbackMetricCross h J = g)
    (m L : ℝ) (x : M) :
    ellipticHarmonicRadius h m L (J x) = ellipticHarmonicRadius g m L x := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨r, φ, H⟩
    have hs := H.trans_isometry J.symm (Diffeomorph.pullbackMetricCross_symm_eq_iff.mpr hJ)
    rw [J.symm_apply_apply] at hs
    exact (show HasEllipticChart g m L x r from ⟨_, hs⟩).le_radius
  · apply iSup_le
    rintro ⟨r, φ, H⟩
    exact (show HasEllipticChart h m L (J x) r from ⟨_, H.trans_isometry J hJ⟩).le_radius

end DifferentialGeometry
