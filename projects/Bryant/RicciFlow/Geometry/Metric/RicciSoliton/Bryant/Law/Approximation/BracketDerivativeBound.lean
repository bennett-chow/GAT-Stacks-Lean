/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.BracketDerivativeIdentity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.VectorDerivative

/-! # Pointwise norm estimate for the derivative of the radial bracket -/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : M → Type _)⟯

/-- In an orthonormal frame, the differentiated bracket is controlled by
the first two scalar curvature derivatives, the Ricci tensor, and the
first derivative and length of the uncorrected rotation. -/
theorem rotation_bracket_derivative_bound (hs : PositiveSolitonChart g f) (U B : Vec) {x : M}
    (hgerm : ∀ᶠ y in 𝓝 x, (1 - metricScalarAt g y) • B y =
      g.inner y (gradFun g (metricScalarAt g) y) (U y) • gradFun g f y)
    (hR : metricScalarAt g x ≤ 1 / 2) :
    let n := fun z : TangentSpace I₄ x => √(g.inner x z z)
    let κ := n (gradFun g (metricScalarAt g) x)
    let u := n (U x)
    let H := √(normSq0S g x 2 (iterCov g 0 (scalarCurvatureTensor g) 2 x))
    let D := √(normSq0S g x 2 (metricNabla0S g (metricDualOneForm g U) x))
    let R := √(normSq0S g x 2 (metricRicciAt g x))
    √(normSq0S g x 2 (metricNabla0S g (metricDualOneForm g B) x)) ≤
      8 * (2 * κ ^ 2 * u + (H * u + D * κ) + κ * u * R) := by
  dsimp only
  let n := fun z : TangentSpace I₄ x => √(g.inner x z z)
  let T := gradFun g (metricScalarAt g) x
  let G := gradFun g f x
  let κ := n T
  let u := n (U x)
  let V := iterCov g 0 (scalarCurvatureTensor g) 2 x
  let D := metricNabla0S g (metricDualOneForm g U) x
  let N := fun S : Tensor0SSpace 2 I₄ x => √(normSq0S g x 2 S)
  let t := 2 * κ ^ 2 * u + (N V * u + N D * κ) + κ * u * N (metricRicciAt g x)
  have hn (z : TangentSpace I₄ x) : 0 ≤ n z := Real.sqrt_nonneg _
  have hN (S : Tensor0SSpace 2 I₄ x) : 0 ≤ N S := Real.sqrt_nonneg _
  have ht : 0 ≤ t := by dsimp [t, N, κ, n, u]; positivity
  have hG : n G ≤ 1 := by
    apply Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    nlinarith only [hs.hamilton x, hs.scalar_pos x]
  obtain ⟨e, he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  have hn1 (i : Fin 4) : n (e i) = 1 := by simp [n, he i i]
  have hslot (S : Tensor0SSpace 2 I₄ x) (v w : TangentSpace I₄ x) :
      |S (vec2 (I := I₄) v w)| ≤ N S * n v * n w := by
    simpa [Fin.prod_univ_two, vec2, N, n, ← mul_assoc] using
      abs_apply_le_sqrt_normSq0S g x 2 e he S (vec2 (I := I₄) v w)
  have hp (v w : TangentSpace I₄ x) : |g.inner x v w| ≤ n v * n w :=
    g.abs_metric_inner_le_sqrt_metric_quadratic x v w
  have hR' : (1 : ℝ) / 2 ≤ 1 - metricScalarAt g x := by linarith
  have hcomponent (i j : Fin 4) :
      |metricNabla0S g (metricDualOneForm g B) x (vec2 (I := I₄) (e i) (e j))| ≤ 2*t := by
    let m := metricNabla0S g (metricDualOneForm g B) x (vec2 (I := I₄) (e i) (e j))
    have hTu : |g.inner x T (U x)| ≤ κ*u := hp _ _
    have hTv : |g.inner x T (e i)| ≤ κ := by simpa only [hn1, mul_one, κ] using hp T (e i)
    have hGw : |g.inner x G (e j)| ≤ 1 := by
      exact (show |g.inner x G (e j)| ≤ n G by simpa only [hn1, mul_one] using hp G (e j)).trans hG
    have hBw : |g.inner x (B x) (e j)| ≤ 2*κ*u := by
      have hh := congrArg (fun z : TangentSpace I₄ x => g.inner x z (e j)) hgerm.self_of_nhds
      change g.inner x ((1 - metricScalarAt g x) • B x) (e j) =
        g.inner x (g.inner x T (U x) • G) (e j) at hh
      simp only [map_smul, smul_apply, smul_eq_mul] at hh
      have eq := congrArg abs hh
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - metricScalarAt g x), abs_mul] at eq
      have H := (mul_le_mul_of_nonneg_right hR' (abs_nonneg _)).trans (eq.le.trans
        (mul_le_mul hTu hGw (abs_nonneg _) (mul_nonneg (hn T) (hn _))))
      linarith only [H]
    have hH : |V (vec2 (I := I₄) (e i) (U x))| ≤ N V * u := by
      simpa only [hn1, mul_one] using hslot V (e i) (U x)
    have hD : |D (vec2 (I := I₄) (e i) T)| ≤ N D * κ := by
      simpa only [hn1, mul_one] using hslot D (e i) T
    have hRic : |ricciTensor g x (e i) (e j)| ≤ N (metricRicciAt g x) := by
      rw [← metricRicciAt_apply_eq_ricciTensor]
      simpa only [hn1, mul_one] using hslot (metricRicciAt g x) (e i) (e j)
    have h := rotation_bracket_derivative hs U B hgerm (e i) (e j)
    change (1 - metricScalarAt g x) * m = _ at h
    have eq := congrArg abs h
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - metricScalarAt g x)] at eq
    have h1 := mul_le_mul hTv hBw (abs_nonneg _) (hn T)
    have h2 := mul_le_mul ((abs_add_le ..).trans (add_le_add hH hD)) hGw (abs_nonneg _)
      (add_nonneg (mul_nonneg (hN V) (hn _)) (mul_nonneg (hN D) (hn T)))
    have h3 := mul_le_mul hTu hRic (abs_nonneg _) (mul_nonneg (hn T) (hn _))
    have hh : (1 - metricScalarAt g x) * |m| ≤ t := by
      rw [eq]
      apply (abs_add_le ..).trans
      apply (add_le_add (abs_add_le ..) le_rfl).trans
      simp only [abs_mul]
      exact ((add_le_add (add_le_add h1 h2) h3)).trans_eq (by dsimp only [t]; ring)
    change |m| ≤ _
    have hhalf := (mul_le_mul_of_nonneg_right hR' (abs_nonneg m)).trans hh
    linarith only [hhalf]
  let dB := metricNabla0S g (metricDualOneForm g B) x
  have h := sqrt_normSq0S_le_card_of_component_bound g x 2 e
    (metricInverseInBasis_of_orthonormal g e he) dB (2*t) (by positivity) (fun σ => ?_)
  · change N dB ≤ 8 * t
    norm_num [Fintype.card_fun] at h
    change N dB ≤ 4 * (2 * t) at h
    linarith only [h]
  · rw [component0S_apply]
    have hσ : (fun i : Fin 2 => e (σ i)) = vec2 (I := I₄) (e (σ 0)) (e (σ 1)) := by
      funext i; fin_cases i <;> rfl
    rw [hσ]
    exact hcomponent _ _

end BryantBlueprint.NormalEndChart
