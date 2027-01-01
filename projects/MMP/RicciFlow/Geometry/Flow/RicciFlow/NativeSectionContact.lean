/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLeviCutoffs
import RicciFlow.Analysis.Complex.GlobalSectionCutoffCurvature
import RicciFlow.Geometry.Flow.RicciFlow.NativeSupportPullback

/-! # Supporting sections for a logarithm of a sum of squared norms -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open GlobalHermitianSectionCapacity ConvexHermitianCutoffs
open scoped Manifold ContDiff Topology ComplexConjugate
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
local notation "Sections" => HolSection (E := E) (V := V)
local notation "Line" => LineMetric (E := E) (V := V)

/-- Uniform curvature constant before the tuple and the contact point.
No individual section has to be nonvanishing on the entire open set. -/
def nativeSectionContactContract (h : Line) (g : SmoothRiemannianMetric II M) : Prop :=
  IsHermitian h → CanonicalKahler.Hermitian g →
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (σ : Fin d → Sections),
    let S := fun y => ∑ i, normSquare h (σ i) y
    ContMDiff II 𝓘(ℝ) ∞ S ∧ ∀ x : M, 0 < S x →
      ∃ v : C^∞⟮II, M; ℝ⟯, IsLocalMax (fun y => v y - Real.log (S y)) x ∧
        IsSemipositive11 (manifoldDdc J v v.contMDiff + C • canonicalFundamentalForm g)

private theorem contact_coeff_bound {d : ℕ} (a b : Fin d → ℂ) :
    Complex.normSq (∑ i, conj (a i) * b i) ≤
      (∑ i, Complex.normSq (a i)) * ∑ i, Complex.normSq (b i) := by
  simp only [Complex.normSq_eq_norm_sq]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul, Complex.norm_conj]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖a i‖) (fun i => ‖b i‖)

private theorem contact_coeff_eq {d : ℕ} (a : Fin d → ℂ) :
    Complex.normSq (∑ i, conj (a i) * a i) =
      (∑ i, Complex.normSq (a i)) * ∑ i, Complex.normSq (a i) := by
  have h : (∑ i, conj (a i) * a i) = ((∑ i, Complex.normSq (a i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (Complex.mul_conj _)
  rw [h, Complex.normSq_ofReal]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
private lemma contact_coordinates (h : Line) (hh : IsHermitian h) (y : M) :
    ∃ (e : V y ≃ₗ[ℂ] ℂ) (r : ℝ), 0 < r ∧
      ∀ σ : Sections, normSquare h σ y = Complex.normSq (e (σ y)) * r := by
  let tr := trivializationAt ℂ V y
  have hy : y ∈ tr.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
  let e := tr.linearEquivAt ℂ y hy
  have hu : e.symm 1 ≠ 0 := by simp
  refine ⟨e, _, h.pos y _ hu, fun σ => ?_⟩
  have hv : (e (σ y)) • (e.symm 1) = σ y := by
    apply e.injective
    simp
  rw [← inner_complex_smul h hh y, hv]
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ ℂ V]
    [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
private lemma contact_evaluate {d : ℕ} (a : Fin d → ℂ) (σ : Fin d → Sections)
    (y : M) (e : V y ≃ₗ[ℂ] ℂ) :
    e ((∑ i, conj (a i) • σ i : Sections) y) = ∑ i, conj (a i) * e (σ i y) := by
  change e (ContMDiffSection.coeAddHom 𝓘(ℂ, E) ℂ ∞ V (∑ i, conj (a i) • σ i) y) = _
  rw [map_sum, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul e (conj (a i)) (σ i y)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] in
private lemma contact_section (h : Line) (hh : IsHermitian h)
    {d : ℕ} (σ : Fin d → Sections) (x : M)
    (hx : 0 < ∑ i, normSquare h (σ i) x) :
    ∃ (τ : Sections) (P : ℝ), 0 < P ∧
      normSquare h τ x = P * ∑ i, normSquare h (σ i) x ∧
      ∀ y, normSquare h τ y ≤ P * ∑ i, normSquare h (σ i) y := by
  obtain ⟨e, r, hr, he⟩ := contact_coordinates h hh x
  let a := fun i => e (σ i x)
  let P := ∑ i, Complex.normSq (a i)
  have hP : 0 < P := by
    simp_rw [he, ← Finset.sum_mul] at hx
    exact pos_of_mul_pos_left hx hr.le
  refine ⟨∑ i, conj (a i) • σ i, P, hP, ?_, ?_⟩
  · simp_rw [he, contact_evaluate, ← Finset.sum_mul]
    rw [contact_coeff_eq a, mul_assoc]
  · intro y
    obtain ⟨f, t, ht, hf⟩ := contact_coordinates h hh y
    simp_rw [hf, contact_evaluate, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (contact_coeff_bound a (fun i => f (σ i y))) ht.le

open Analysis.ConvexLogCutoff

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [∀ x, IsScalarTower ℝ ℂ (V x)] in
private lemma contact_profile (h : Line) (τ : Sections) (S : M → ℝ) (x : M) (P : ℝ)
    (hx : 0 < S x) (hp : 0 < P) (he : normSquare h τ x = P * S x)
    (hb : ∀ y, normSquare h τ y ≤ P * S y) :
    ∃ A : ℝ, IsLocalMax (fun y => profile h τ A 0 y - Real.log (S y)) x := by
  classical
  let N := normSquare h τ
  let A := Real.log (N x) - 1
  have hnx : 0 < N x := (mul_pos hp hx).trans_eq he.symm
  have hax : A < Real.log (N x) := by unfold A; linarith
  obtain ⟨b, _, hρ⟩ := rho_spec.2.2.2.2.2.2
  have hform (y : M) (hy : 0 < N y) (ha : A < Real.log (N y)) :
      profile h τ A 0 y = Real.log (N y) - A + 1 - b := by
    rw [profile, ite_eq_right hy.ne', cutoff]
    simp only [Nat.cast_zero, zero_add, div_one]
    exact hρ _ (le_add_of_nonneg_left (sub_nonneg.mpr ha.le))
  have hn : ContinuousAt N x := (contMDiff_normSquare h τ).continuous.continuousAt
  have hl := hn.log hnx.ne'
  refine ⟨A, ?_⟩
  filter_upwards [hn.eventually (lt_mem_nhds hnx), hl.eventually (lt_mem_nhds hax)]
    with y hy hay
  change profile h τ A 0 y - Real.log (S y) ≤ profile h τ A 0 x - Real.log (S x)
  have hsy := pos_of_mul_pos_right (lt_of_lt_of_le hy (hb y)) hp.le
  have hly := Real.log_le_log hy (hb y)
  rw [Real.log_mul hp.ne' hsy.ne'] at hly
  rw [hform y hy hay, hform x hnx hax, show N x = _ from he, Real.log_mul hp.ne' hx.ne']
  linarith

variable [CompactSpace M]

/-- Cauchy–Schwarz touches the whole sum at the chosen point. Shift the
one-section convex cutoff to its affine part only near that point. -/
theorem native_section_contact (h : Line) (g : SmoothRiemannianMetric II M) :
    nativeSectionContactContract h g := by
  intro hh hg
  obtain ⟨C, hc, hcurv⟩ :=
    GlobalSectionCutoffCurvature.exists_uniform_profile_curvature h hh g hg
  refine ⟨C, hc, ?_⟩
  intro d σ S
  refine ⟨contMDiff_finsetSum (fun i _ => contMDiff_normSquare h (σ i)), ?_⟩
  intro x hx
  obtain ⟨τ, P, hp, he, hb⟩ := contact_section h hh σ x hx
  obtain ⟨A, ha⟩ := contact_profile h τ S x P hx hp he hb
  refine ⟨⟨_, contMDiff_profile h τ A 0⟩, ha, ?_⟩
  have hc' := hcurv τ A 0
  simp only [Nat.cast_zero, zero_add, div_one] at hc'
  exact hc'

end DifferentialGeometry.PDE.RicciFlow
end
