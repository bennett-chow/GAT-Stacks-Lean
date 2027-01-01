/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeGramJacobian

/-! # A common Laplacian bound on the coordinate well -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- First normalize at the center for g. Shrink the neighborhood
after the fixed coordinate bounds are known, before varying l. -/
def nativeWellLaplacianContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (n : ℕ) (p : M) (f : Fin n → Sc) (v : Sc) (C : Fin n → ℝ),
    (∀ i, f i p = 0 ∧ normGradSqFun g (f i) p ≤ 1) →
    (∀ᶠ x in 𝓝 p, v x = ∑ i, (f i x) ^ 2) →
    ∀ᶠ x in 𝓝 p, ∀ l : SmoothRiemannianMetric I M,
      (∀ w : TangentSpace I x, g.inner x w w ≤ 3 * l.inner x w w) →
      (∀ i, |ΔG l (f i) x| ≤ C i) → ΔG l v x ≤ 14 * (n : ℝ)

open private pointwise_quadratic from RicciFlow.Analysis.Sobolev.CanonicalTransposeLimit
open private scalar_square from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma compare_grad (g l : SmoothRiemannianMetric I M) (x : M) (f : Sc)
    (h : ∀ w : TangentSpace I x, g.inner x w w ≤ 3 * l.inner x w w) :
    normGradSqFun l f x ≤ 3 * normGradSqFun g f x := by
  let u := gradFun g f x
  let w := gradFun l f x
  have he : g.inner x u w = l.inner x w w :=
    (inner_gradFun g f x w).trans (inner_gradFun l f x w).symm
  have hp := pointwise_quadratic g x u w 1 (-3) one_pos
  change l.inner x w w ≤ 3 * g.inner x u u
  linarith only [hp, he, h w]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma finite_squares (l : SmoothRiemannianMetric I M) {n : ℕ}
    (f : Fin n → Sc) (s : Finset (Fin n)) :
    ∃ w : Sc, (∀ x, w x = ∑ i ∈ s, (f i x) ^ 2) ∧
      ∀ x, ΔG l w x = ∑ i ∈ s, (2 * f i x * ΔG l (f i) x + 2 * normGradSqFun l (f i) x) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨ContMDiffMap.const 0, fun _ => ?_, fun x => ?_⟩
    · rw [Finset.sum_empty]
      rfl
    rw [Δ_g_const, Finset.sum_empty]
  | @insert i s hi ih =>
    obtain ⟨w, hw, hl⟩ := ih
    refine ⟨f i * f i + w, fun x => ?_, fun x => ?_⟩
    · rw [Finset.sum_insert hi, sq, ← hw]
      rfl
    rw [Δ_g_add, scalar_square, hl, Finset.sum_insert hi]
    rfl

omit [SigmaCompactSpace M] in
/-- The coordinate values vanish before the local constants are absorbed. -/
theorem native_well_laplacian (g : SmoothRiemannianMetric I M) :
    nativeWellLaplacianContract g := by
  intro n p f v C hf hv
  have hsmall (i) : ∀ᶠ x in 𝓝 p, normGradSqFun g (f i) x < 2 ∧ |f i x| * C i < 1 := by
    have h₁ := (normGradSqFun_continuous g (f i).contMDiff).continuousAt (x := p)
    have h₂ : ContinuousAt (fun x => |f i x| * C i) p :=
      ((f i).contMDiff.continuous.abs.mul continuous_const).continuousAt
    exact (h₁.eventually (gt_mem_nhds ((hf i).2.trans_lt one_lt_two))).and
      (h₂.eventually (gt_mem_nhds (by simp only [(hf i).1, abs_zero, zero_mul, zero_lt_one])))
  filter_upwards [Filter.eventually_all.mpr hsmall, eventually_eventually_nhds.mpr hv]
    with x hx hloc
  intro l hl hΔ
  obtain ⟨w, hw, he⟩ := finite_squares l f Finset.univ
  have hh : (v : M → ℝ) =ᶠ[𝓝 x] (w : M → ℝ) := by
    filter_upwards [hloc] with y hy using hy.trans (hw y).symm
  have heq : ΔG l v x = ΔG l w x := Δ_g_congr_of_eventuallyEq l v.contMDiff w.contMDiff hh
  rw [heq, he]
  calc
    _ ≤ ∑ _i : Fin n, (14 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hgrad := (compare_grad g l x (f i) hl).trans
        (mul_le_mul_of_nonneg_left (hx i).1.le (by norm_num))
      have hprod := (le_abs_self (f i x * ΔG l (f i) x)).trans
        ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hΔ i) (abs_nonneg _)))
      linarith only [hgrad, hprod, (hx i).2]
    _ = _ := by simp [mul_comm]

end DifferentialGeometry.PDE.RicciFlow
end
