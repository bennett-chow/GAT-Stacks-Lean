/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Chart
import RicciFlow.CheegerNaber2015.Splitting.Euclidean

/-! # Euclidean space has infinite harmonic radius at every point -/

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
theorem HarmonicRadius.hasChart_euclidean {n : ℕ} (x : Coordinates n) {r : ℝ} (hr : 0 < r) :
    HasChart euclideanMetric x r := by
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
  refine ⟨φ, hr, fun _ _ => mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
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

@[simp] theorem harmonicRadius_euclidean {n : ℕ} (x : Coordinates n) :
    harmonicRadius euclideanMetric x = ⊤ := by
  apply top_unique
  by_contra! h
  obtain ⟨r, _, hr, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  exact (not_lt_of_ge (HarmonicRadius.hasChart_euclidean x (ENNReal.ofReal_pos.mp
    (bot_le.trans_lt hr))).le_harmonicRadius) hr

end DifferentialGeometry
