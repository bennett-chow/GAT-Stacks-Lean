/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingNormalizationTransport
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingNormalizationClose
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingPrefixStability
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingRestriction

/-! Extend prefix normalizations to full reference families on the original manifolds. -/
noncomputable section
open Bundle Manifold Set Filter Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.Operator
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private theorem prefix_reference_family
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {o : M} {k : ℕ}
    {u : Fin (k + 1) → M → ℝ} {η cap : ℝ}
    (hu : IsComponentSplittingOnBall g u o 2 η)
    (hgood : ∀ R ∈ Icc (2 : ℝ) cap,
      ∃ A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
        A.IsLowerTriangular ∧ (∀ a, 0 < A a a) ∧
        IsComponentSplittingOnBall g (fun a y => ∑ b, A a b * u b y) o R η)
    (C : Matrix (Fin k) (Fin k) ℝ) (hCt : C.IsLowerTriangular)
    (hCp : ∀ a, 0 < C a a)
    (hC : IsComponentSplittingOnBall g
      (fun a y => ∑ b, C a b * u b.castSucc y) o 2 η)
    (hsmall : (k : ℝ) * η ≤ 1 / 2) :
    let K := 8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)
    (1 + K) * η ≤ 1 →
    ∃ (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
      (B : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
      D.IsLowerTriangular ∧ (∀ a, 0 < D a a) ∧ B 2 = 1 ∧
      ‖D - 1‖ ≤ K * η ∧
      (∀ z : Fin (k + 1) → ℝ,
        D *ᵥ z = Fin.snoc (C *ᵥ (z ∘ Fin.castSucc)) (z (Fin.last k))) ∧
      IsComponentSplittingOnBall g (fun a y => ∑ c, D a c * u c y) o 2
        (32 * ((k : ℝ) + 2) * (1 + K) * η) ∧
      ∀ R ∈ Icc (2 : ℝ) cap, (B R).IsLowerTriangular ∧
        (∀ a, 0 < B R a a) ∧ IsComponentSplittingOnBall g
          (fun a y => ∑ b, B R a b * (∑ c, D b c * u c y)) o R
          (32 * ((k : ℝ) + 2) * (1 + K) * η) := by
  classical
  let K := 8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)
  let T := 32 * ((k : ℝ) + 2) * (1 + K) * η
  dsimp only
  intro hsize
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hη : 0 < η := hu.tolerance_pos
  have hpre : IsComponentSplittingOnBall g (fun a : Fin k => u a.castSucc) o 2 η :=
    hu.reindex ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  have hclose : ‖C - 1‖ ≤ K * η :=
    hpre.norm_normalization_sub_one_le hsmall hCt hCp hC
  have hsum : η + ‖C - 1‖ ≤ (1 + K) * η := by nlinarith
  obtain ⟨D, hDt, hDp, hDn, hact, hDsplit⟩ :=
    hu.exists_prefix_matrix_extension C hCt hCp (hsum.trans hsize)
  have hηT : η ≤ T := by
    have hfac : 1 ≤ 32 * ((k : ℝ) + 2) * (1 + K) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ 32 * ((k : ℝ) + 2)) hK]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac hη.le
  have hDw : IsComponentSplittingOnBall g
      (fun a y => ∑ c, D a c * u c y) o 2 T := by
    apply hDsplit.mono
    have hh := mul_le_mul_of_nonneg_left hsum
      (by positivity : 0 ≤ 32 * ((k : ℝ) + 2))
    simpa only [T, mul_assoc] using hh
  have hgood' (R : ℝ) (hR : R ∈ Icc (2 : ℝ) cap) :
      ∃ B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
        B.IsLowerTriangular ∧ (∀ a, 0 < B a a) ∧
        IsComponentSplittingOnBall g
          (fun a y => ∑ b, B a b * (∑ c, D b c * u c y)) o R T := by
    apply (exists_componentSplitting_triangular_matrix_iff u D hDt hDp).mpr
    obtain ⟨A, hAt, hAp, hA⟩ := hgood R hR
    exact ⟨A, hAt, hAp, hA.mono hηT⟩
  let B (R : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    if R = 2 then 1 else if hR : R ∈ Icc (2 : ℝ) cap then
      Classical.choose (hgood' R hR) else 1
  have hB : B 2 = 1 := by simp [B]
  refine ⟨D, B, hDt, hDp, hB, hDn.trans hclose, hact, hDw, ?_⟩
  intro R hR
  by_cases he : R = 2
  · subst R
    rw [hB]
    refine ⟨?_, fun _ => by simp, ?_⟩
    · intro a b hab
      change a < b at hab
      simp [ne_of_lt hab]
    · simpa [Matrix.one_apply] using hDw
  · simpa only [B, he, hR, ite_false, dite_true] using Classical.choose_spec (hgood' R hR)

/-- Extend eventual prefix normalizations to the full coordinate families,
fixing the last coordinate and retaining identity normalization at radius two.
All original indices receive positive triangular reference changes. The exact
prefix action, quantitative closeness and all-radius splitting hold eventually;
no convergence of the matrices or divergence of the radius caps is needed. -/
theorem exists_componentSplitting_prefix_reference_families
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (o : ∀ i, M i)
    {k : ℕ} (u : ∀ i, Fin (k + 1) → M i → ℝ) (cap : ℕ → ℝ) {η : ℝ}
    (hfull : ∀ᶠ i in atTop, IsComponentSplittingOnBall (g i) (u i) (o i) 2 η ∧
      ∀ R ∈ Icc (2 : ℝ) (cap i),
        ∃ A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
          A.IsLowerTriangular ∧ (∀ a, 0 < A a a) ∧
          IsComponentSplittingOnBall (g i) (fun a y => ∑ b, A a b * u i b y) (o i) R η)
    (C : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (hprefix : ∀ᶠ i in atTop, (C i).IsLowerTriangular ∧
      (∀ a, 0 < C i a a) ∧ IsComponentSplittingOnBall (g i)
        (fun a y => ∑ b, C i a b * u i b.castSucc y) (o i) 2 η)
    (hsmall : (k : ℝ) * η ≤ 1 / 2) :
    let K := 8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)
    (1 + K) * η ≤ 1 →
    ∃ (D : ℕ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
      (B : ℕ → ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
      (∀ i, (D i).IsLowerTriangular ∧ (∀ a, 0 < D i a a) ∧ B i 2 = 1) ∧
      ∀ᶠ i in atTop, ‖D i - 1‖ ≤ K * η ∧
        (∀ z : Fin (k + 1) → ℝ,
          D i *ᵥ z = Fin.snoc (C i *ᵥ (z ∘ Fin.castSucc)) (z (Fin.last k))) ∧
        IsComponentSplittingOnBall (g i)
          (fun a y => ∑ c, D i a c * u i c y) (o i) 2
          (32 * ((k : ℝ) + 2) * (1 + K) * η) ∧
        ∀ R ∈ Icc (2 : ℝ) (cap i), (B i R).IsLowerTriangular ∧
          (∀ a, 0 < B i R a a) ∧ IsComponentSplittingOnBall (g i)
            (fun a y => ∑ b, B i R a b * (∑ c, D i b c * u i c y)) (o i) R
            (32 * ((k : ℝ) + 2) * (1 + K) * η) := by
  classical
  let K := 8 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)
  let T := 32 * ((k : ℝ) + 2) * (1 + K) * η
  dsimp only
  intro hsize
  let P (i : ℕ) : Prop :=
    (IsComponentSplittingOnBall (g i) (u i) (o i) 2 η ∧
      ∀ R ∈ Icc (2 : ℝ) (cap i),
        ∃ A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
          A.IsLowerTriangular ∧ (∀ a, 0 < A a a) ∧
          IsComponentSplittingOnBall (g i) (fun a y => ∑ b, A a b * u i b y) (o i) R η) ∧
    (C i).IsLowerTriangular ∧ (∀ a, 0 < C i a a) ∧
      IsComponentSplittingOnBall (g i)
        (fun a y => ∑ b, C i a b * u i b.castSucc y) (o i) 2 η
  have hP : ∀ᶠ i in atTop, P i := hfull.and hprefix
  have hex (i : ℕ) :
      ∃ (D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
        (B : ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
        D.IsLowerTriangular ∧ (∀ a, 0 < D a a) ∧ B 2 = 1 ∧
        (P i → ‖D - 1‖ ≤ K * η ∧
          (∀ z : Fin (k + 1) → ℝ,
            D *ᵥ z = Fin.snoc (C i *ᵥ (z ∘ Fin.castSucc)) (z (Fin.last k))) ∧
          IsComponentSplittingOnBall (g i)
            (fun a y => ∑ c, D a c * u i c y) (o i) 2 T ∧
          ∀ R ∈ Icc (2 : ℝ) (cap i), (B R).IsLowerTriangular ∧
            (∀ a, 0 < B R a a) ∧ IsComponentSplittingOnBall (g i)
              (fun a y => ∑ b, B R a b * (∑ c, D b c * u i c y)) (o i) R T) := by
    by_cases hi : P i
    · obtain ⟨D, B, hDt, hDp, hB, hnorm, hact, hbase, hsplit⟩ :=
        prefix_reference_family hi.1.1 hi.1.2 (C i) hi.2.1 hi.2.2.1 hi.2.2.2 hsmall hsize
      exact ⟨D, B, hDt, hDp, hB, fun _ => ⟨hnorm, hact, hbase, hsplit⟩⟩
    · refine ⟨1, fun _ => 1, ?_, fun _ => by simp, rfl, fun h => (hi h).elim⟩
      intro a b hab
      change a < b at hab
      simp [ne_of_lt hab]
  choose D B hD using hex
  refine ⟨D, B, fun i => ⟨(hD i).1, (hD i).2.1, (hD i).2.2.1⟩, ?_⟩
  filter_upwards [hP] with i hi
  exact (hD i).2.2.2 hi
end DifferentialGeometry
