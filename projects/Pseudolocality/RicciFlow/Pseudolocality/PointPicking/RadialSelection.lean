/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Selection.RadialCurvature
import RicciFlow.Pseudolocality.Theorems.Statements

/-!
# Radial selection for the actual curvature norm and distance

The selected pole, time and curvature are obtained from one bad point of the
same metric family. The exact radial budget is retained in addition to the
coarser distance bound. No Ricci flow equation or completeness is needed here.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Pseudolocality.PointPicking
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Select an earlier actual curvature pole with the original radial budget and
factor-four control on every earlier large-curvature point in its radial region. -/
theorem exists_radial_curvature_pole
    {g : ℝ → SmoothRiemannianMetric I M} {α ε e A t₁ : ℝ}
    (hα : 0 < α) (he : 0 < e) (hA : 0 ≤ A)
    (hbound : UniformCurvatureBound g (Icc 0 (ε ^ 2)))
    (p x₁ : M) (ht₁ : t₁ ∈ Ioc 0 (ε ^ 2))
    (hx₁ : x₁ ∈ riemannianBallOf (g t₁) p e)
    (hbad : α / t₁ + 1 / e ^ 2 < curvatureNorm (g t₁) x₁) :
    ∃ T ∈ Ioc 0 t₁, ∃ q : M, ∃ Q : ℝ,
      Q = curvatureNorm (g T) q ∧ 1 / e ^ 2 < Q ∧ α < Q * T ∧
      curvatureNorm (g t₁) x₁ ≤ Q ∧
      (riemannianEDistOf (g T) p q).toReal + 2 * A / Real.sqrt Q ≤
        (riemannianEDistOf (g t₁) p x₁).toReal +
          2 * A / Real.sqrt (curvatureNorm (g t₁) x₁) ∧
      (riemannianEDistOf (g T) p q).toReal < (2 * A + 1) * e ∧
      ∀ t ∈ Ioc 0 T, ∀ x : M, α < t * curvatureNorm (g t) x →
        (riemannianEDistOf (g t) p x).toReal ≤
          (riemannianEDistOf (g T) p q).toReal + A / Real.sqrt Q →
        curvatureNorm (g t) x ≤ 4 * Q := by
  let S : Set (ℝ × M) := {z | z.1 ∈ Ioc 0 (ε ^ 2) ∧ α < z.1 * curvatureNorm (g z.1) z.2}
  let R : ℝ × M → ℝ := fun z => curvatureNorm (g z.1) z.2
  let d : ℝ × M → ℝ := fun z => (riemannianEDistOf (g z.1) p z.2).toReal
  obtain ⟨C, _, hC⟩ := hbound
  have hbounded : BddAbove (R '' S) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hC z.1 ⟨hz.1.1.le, hz.1.2⟩ z.2
  have hQ₁ : 1 / e ^ 2 < R (t₁, x₁) := by
    have hpos : 0 < α / t₁ := div_pos hα ht₁.1
    dsimp [R]
    linarith
  have hR₁ : 0 < R (t₁, x₁) := (by positivity : 0 < 1 / e ^ 2).trans hQ₁
  have hmem : (t₁, x₁) ∈ S := by
    refine ⟨ht₁, ?_⟩
    have hquot : α / t₁ < curvatureNorm (g t₁) x₁ := by
      have he2 : 0 < 1 / e ^ 2 := by positivity
      linarith
    exact (div_lt_iff₀ ht₁.1).mp hquot |>.trans_eq (mul_comm _ _)
  obtain ⟨z, hz, htime, hheight, hbudget, hcontrol⟩ :=
    RicciFlow.Analysis.exists_radial_curvature_point S R d Prod.fst hbounded
      (fun _ _ => Real.sqrt_nonneg _) hmem hR₁ hA
  have hQ : 0 < R z := hR₁.trans_le hheight
  have hsqrt : 0 < Real.sqrt (R (t₁, x₁)) := Real.sqrt_pos.mpr hR₁
  have hinv : 1 / Real.sqrt (R (t₁, x₁)) < e := by
    have hs : 1 / e < Real.sqrt (R (t₁, x₁)) := by
      have h := Real.sqrt_lt_sqrt (show 0 ≤ 1 / e ^ 2 by positivity) hQ₁
      rwa [← one_div_pow, Real.sqrt_sq (by positivity : 0 ≤ 1 / e)] at h
    apply (div_lt_iff₀ hsqrt).mpr
    have h := (div_lt_iff₀ he).mp hs
    nlinarith
  have hrad : d z < (2 * A + 1) * e := by
    have hdx : d (t₁, x₁) < e := ENNReal.toReal_lt_of_lt_ofReal hx₁
    have hinv' : 2 * A / Real.sqrt (R (t₁, x₁)) ≤ 2 * A * e := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hinv.le (show 0 ≤ (2 : ℝ) * A by positivity)
    have hnonneg : 0 ≤ 2 * A / Real.sqrt (R z) := by positivity
    linarith
  refine ⟨z.1, ⟨hz.1.1, htime⟩, z.2, R z, rfl, hQ₁.trans_le hheight, ?_,
    hheight, hbudget, hrad, ?_⟩
  · simpa only [mul_comm, R] using hz.2
  · intro t ht x hlarge hdist
    exact hcontrol (t, x) ⟨⟨ht.1, ht.2.trans hz.1.2⟩, hlarge⟩ ht.2 hdist

end RicciFlow.Pseudolocality.PointPicking
