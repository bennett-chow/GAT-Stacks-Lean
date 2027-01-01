/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingNormalizationTransport
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingRestriction
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ImprovingReferenceNormalizations

/-! Original prefix normalizations transport to the actual rescaled coordinates. -/
noncomputable section
open Bundle Manifold Set Filter Matrix
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A prefix of the centered, rescaled full triangular coordinate map has a
positive triangular splitting normalization exactly when the original prefix
does. The leading block is derived from the full matrix, including an empty prefix. -/
theorem exists_componentSplitting_prefix_centered_scaling_iff
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {l k : ℕ} (h : l ≤ k)
    (u : Fin k → M → ℝ) (b : Fin k → ℝ) {o : M} {r ε c : ℝ} (hc : 0 < c)
    (A : Matrix (Fin k) (Fin k) ℝ)
    (hAt : A.IsLowerTriangular) (hAp : ∀ a, 0 < A a a) :
    (∃ B : Matrix (Fin l) (Fin l) ℝ, B.IsLowerTriangular ∧
      (∀ a, 0 < B a a) ∧ IsComponentSplittingOnBall (scaleMetric c hc g)
        (fun a y => ∑ j, B a j *
          (∑ d, A (Fin.castLE h j) d * (Real.sqrt c * (u d y - b d))))
        o (Real.sqrt c * r) ε) ↔
    ∃ C : Matrix (Fin l) (Fin l) ℝ, C.IsLowerTriangular ∧
      (∀ a, 0 < C a a) ∧ IsComponentSplittingOnBall g
        (fun a y => ∑ j, C a j * u (Fin.castLE h j) y) o r ε := by
  have hrow (a : Fin l) (y : M) :
      (∑ d, A (Fin.castLE h a) d * (Real.sqrt c * (u d y - b d))) =
      ∑ j : Fin l, A (Fin.castLE h a) (Fin.castLE h j) *
        (Real.sqrt c * (u (Fin.castLE h j) y - b (Fin.castLE h j))) :=
    (congrFun (hAt.mulVec_castLE h (fun d => Real.sqrt c * (u d y - b d))) a).symm
  simp_rw [hrow]
  exact exists_componentSplitting_triangular_centered_scaling_iff
    (fun a => u (Fin.castLE h a)) (fun a => b (Fin.castLE h a)) hc
    (A.submatrix (Fin.castLE h) (Fin.castLE h))
    (fun _ _ hab => hAt hab) (fun a => hAp (Fin.castLE h a))

/-- Fixed-tolerance normalizations of original coordinate prefixes, above their
specified thresholds, yield improving reference families for their actual
rescaled full-matrix prefixes. The original supplier is an explicit hypothesis;
this theorem transports and diagonally selects it without asserting that supplier. -/
theorem exists_improving_rescaled_prefix_normalizations
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (x : ∀ i, M i)
    {l k : ℕ} (h : l ≤ k) (u : ∀ i, Fin k → M i → ℝ)
    (s r ρ : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (hsr : ∀ᶠ i in atTop, s i ≤ r i)
    (A : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (hAt : ∀ i, (A i).IsLowerTriangular) (hAp : ∀ i a, 0 < A i a a)
    (hgood : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t : ℝ,
      0 < t → t ≤ ρ i → s i ≤ t →
      ∃ C : Matrix (Fin l) (Fin l) ℝ, C.IsLowerTriangular ∧
        (∀ a, 0 < C a a) ∧ IsComponentSplittingOnBall (g i)
          (fun a y => ∑ b, C a b * u i (Fin.castLE h b) y) (x i) t ε) :
    let g' := fun i => scaleMetric ((r i)⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr (hr i))) (g i)
    let v := fun i (a : Fin l) y => ∑ d, A i (Fin.castLE h a) d *
      ((r i)⁻¹ * (u i d y - u i d (x i)))
    ∃ (δ : ℕ → ℝ) (C : ℕ → Matrix (Fin l) (Fin l) ℝ)
      (B : ℕ → ℝ → Matrix (Fin l) (Fin l) ℝ),
      (∀ i, 0 < δ i ∧ δ i ≤ 1) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ i, (C i).IsLowerTriangular ∧ (∀ a, 0 < C i a a) ∧ B i 2 = 1) ∧
      ∀ᶠ i in atTop, ∀ R ∈ Icc (2 : ℝ) (ρ i / r i),
        (B i R).IsLowerTriangular ∧ (∀ a, 0 < B i R a a) ∧
        IsComponentSplittingOnBall (g' i)
          (fun a y => ∑ b, B i R a b * (∑ c, C i b c * v i c y)) (x i) R (δ i) := by
  dsimp only
  apply exists_componentSplitting_improving_reference_normalizations
  intro ε hε
  filter_upwards [hgood ε hε, hsr] with i hi hsi
  intro R hR
  have ht : 0 < r i * R := mul_pos (hr i) (by linarith [hR.1])
  have hcap : r i * R ≤ ρ i := by
    have hh := (le_div_iff₀ (hr i)).mp hR.2
    simpa only [mul_comm] using hh
  have hst : s i ≤ r i * R := hsi.trans (by nlinarith [hr i, hR.1])
  have hnormal := hi (r i * R) ht hcap hst
  have he : (r i)⁻¹ * (r i * R) = R := by field_simp [(hr i).ne']
  simpa only [Real.sqrt_sq (inv_nonneg.mpr (hr i).le), he] using
    (exists_componentSplitting_prefix_centered_scaling_iff (g := g i) (o := x i)
      (r := r i * R) (ε := ε) h (u i) (fun d => u i d (x i))
      (sq_pos_of_pos (inv_pos.mpr (hr i))) (A i) (hAt i) (hAp i)).mpr hnormal
end DifferentialGeometry
