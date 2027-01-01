/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.HarmonicDirections
import RicciFlow.CheegerNaber2015.AlmostSplitting.HarmonicRelation
import RicciFlow.CheegerNaber2015.AlmostSplitting.MixedEnergy

/-!
# Harmonic splitting maps from a based approximation to a large product ball

This is the reverse implication of Cheeger–Naber, Lemma 1.21. Harmonic
replacements in the Euclidean basis directions give the components. For each
distinct pair, one more replacement along their normalized sum gives the mixed
Gram estimate through interior harmonic regularity and polarization.
-/

noncomputable section

open Bundle Manifold Set Metric WithLp MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers

universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- Cheeger–Naber, Lemma 1.21(2), in the based approximation formulation
of pointed Gromov–Hausdorff closeness. Every coordinate vanishes at p and
approximates its specified target coordinate. There is no noncollapse
assumption and the tolerance is uniform in the transverse space and rank. -/
theorem exists_splitting_of_based_product_approximation (n : ℕ) (hn : 2 ≤ n) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ 4 * r < d⁻¹ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (Eucl n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (Eucl n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (Eucl n) M) (_ : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * d) →
      ∀ {k : ℕ} {Y : Type*} [PseudoMetricSpace Y] (y₀ : Y),
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (Eucl n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      ∀ (F : ball p d⁻¹ → WithLp 2 ((Euc k) × Y)),
      (∀ x : ball p d⁻¹, x.val = p → F x = toLp 2 (0, y₀)) →
      (∀ x y, |dist (F x) (F y) - dist x y| ≤ d) →
      (∀ z ∈ ball (toLp 2 (0, y₀)) (d⁻¹ - d), ∃ x, dist (F x) z ≤ d) →
      ∃ u : Fin k → M → ℝ, (∀ j, u j p = 0) ∧ IsComponentSplittingOnBall g u p r ε ∧
        ∀ x : ball p d⁻¹, x.val ∈ riemannianBallOf g p r → ∀ j, |u j x.val - (F x).fst j| ≤ ε := by
  classical
  let t := min 1 (ε / 10)
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htε : t ≤ ε := (min_le_right _ _).trans (by linarith)
  have hstrict : 76 * t ^ 2 < ε ^ 2 := by
    have h := (sq_le_sq₀ ht.le (by positivity : 0 ≤ ε / 10)).mpr (min_le_right _ _)
    nlinarith [sq_pos_of_pos hε]
  obtain ⟨ζ, hζ, hrelation⟩ := exists_harmonic_relation_gradient_tolerance.{u} n (by omega) hr ht
  let a := min ζ ε
  have ha : 0 < a := lt_min hζ hε
  obtain ⟨d, hd, hd1, h4r, hdir⟩ := exists_harmonic_directions_of_product_approximation.{u}
    n hn hr ht ha
  refine ⟨d, hd, hd1, h4r, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic k Y _ y₀
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (Eucl n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  intro F hp hdist hdense
  let V := {v : Euc k // ‖v‖ = 1}
  choose h hc hs hsm hh happ using fun v : V =>
    hdir M g hg p hRic y₀ F hp hdist hdense v.val v.property
  let axis (i : Fin k) : V := ⟨EuclideanSpace.single i 1, by simp⟩
  let u (i : Fin k) := h (axis i)
  let U := riemannianBallOf g p (4 * r)
  let A := riemannianBallOf g p r
  have hAU : A ⊆ U := riemannianBallOf_mono g p (by linarith)
  have hcoord (i : Fin k) (x : ball p d⁻¹) (hx : x.val ∈ U) :
      |u i x.val - (F x).fst i| ≤ a := by
    simpa only [u, axis, EuclideanSpace.inner_single_left, map_one, one_mul] using
      happ (axis i) x hx
  have hweak : ricciBoundedBelowOn g U (-((n - 1 : ℕ) : ℝ)) := by
    intro x _ v
    apply le_trans _ (hRic x v)
    apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg g x v)
    have hn0 : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hd1 hn0]
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  obtain ⟨hm0, hmfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg p hr
  have hsingle (i : Fin k) := (hs (axis i)).mono htε
  refine ⟨u, fun j => hc (axis j), ⟨hr, hε, hm0, hmfin, fun j => (hsingle j).smooth 0,
    fun j => (hsingle j).harmonic 0, fun j => (hsingle j).gradient 0, ?_,
    fun j => (hsingle j).hessian 0⟩, fun x hx j => (hcoord j x (hAU hx)).trans (min_le_right _ _)⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simpa only [ite_true] using (hsingle i).gram 0 0
  let v : V := ⟨(Real.sqrt 2)⁻¹ • (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1),
    EuclideanSpace.norm_inv_sqrt_two_smul_add_single hij⟩
  let b : Fin 3 → M → ℝ := ![u i, u j, h v]
  have hbs (l : Fin 3) : IsComponentSplittingOnBall g (fun _ : Fin 1 => b l) p r t := by
    fin_cases l
    · exact hs (axis i)
    · exact hs (axis j)
    · exact hs v
  have hbsm (l : Fin 3) : ContMDiffOn (Eucl n) 𝓘(ℝ, ℝ) ∞ (b l) U := by
    fin_cases l
    · exact hsm (axis i)
    · exact hsm (axis j)
    · exact hsm v
  have hbh (l : Fin 3) : ∀ x ∈ U, laplacian (LeviCivita g) g (b l) x = 0 := by
    fin_cases l
    · exact hh (axis i)
    · exact hh (axis j)
    · exact hh v
  have hlin (x : M) (hx : x ∈ U) : |b 0 x + b 1 x - Real.sqrt 2 * b 2 x| ≤ 4 * ζ := by
    have hxp : dist x p < d⁻¹ := by
      rw [dist_comm]
      exact (ENNReal.toReal_lt_of_lt_ofReal hx).trans h4r
    let z : ball p d⁻¹ := ⟨x, mem_ball.mpr hxp⟩
    let q := (F z).fst
    have hi := hcoord i z hx
    have hj := hcoord j z hx
    have hq : |h v x - (Real.sqrt 2)⁻¹ * (q i + q j)| ≤ a := by
      simpa only [v, EuclideanSpace.inner_inv_sqrt_two_smul_add_single] using happ v z hx
    have hr2 : 0 < Real.sqrt 2 := by positivity
    have hr22 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have herr : |Real.sqrt 2 * (h v x - (Real.sqrt 2)⁻¹ * (q i + q j))| ≤ 2 * a := by
      rw [abs_mul, abs_of_pos hr2]
      exact mul_le_mul hr22 hq (abs_nonneg _) (by norm_num)
    have he : b 0 x + b 1 x - Real.sqrt 2 * b 2 x =
        (u i x - q i) + (u j x - q j) - Real.sqrt 2 * (h v x - (Real.sqrt 2)⁻¹ * (q i + q j)) := by
      change u i x + u j x - Real.sqrt 2 * h v x = _
      field_simp
      ring
    rw [he]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) herr).trans
    change |u i x - q i| ≤ a at hi
    change |u j x - q j| ≤ a at hj
    linarith [min_le_left ζ ε]
  have hrel := hrelation M g hg p hweak b hbsm hbh hlin
  have hi := lintegral_mixed_gradient_sq_le_of_diagonal g b p ht1 hbs hrel
  simp only [ite_eq_right hij, sub_zero]
  exact hi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mpr hstrict)

end DifferentialGeometry
