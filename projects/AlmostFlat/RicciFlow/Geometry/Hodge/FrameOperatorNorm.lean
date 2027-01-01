/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameFormEnergy
/-!
# Actual normalized form metric bounds and first-order operator norm

The pointwise Cauchy--Schwarz and finite-sum bounds use the actual metric induced
by g. The local Core in the Cauchy--Schwarz proof supplies only the bilinear
form: no normed-space instance is installed and the ambient alternating-map
operator norm is unchanged.

The Clifford identity gives prime density at most n times covariant density
in every positive degree, including empty frame and zero form fibers. This
pointwise result does not require a parallel frame or a torsion bound.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Positivity of the actual normalized form metric, including zero fibers. -/
theorem normalizedMetric_inner_self_nonneg (g : SmoothRiemannianMetric I M)
    (k : ℕ) (x : M) (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    0 ≤ (normalizedMetric g k).inner x a a := by
  by_cases ha : a = 0
  · simp [ha]
  · exact ((normalizedMetric g k).pos x a ha).le

/-- Cauchy--Schwarz for the actual form metric without changing the ambient operator norm. -/
theorem abs_normalizedMetric_inner_le (g : SmoothRiemannianMetric I M)
    (k : ℕ) (x : M) (a b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    |(normalizedMetric g k).inner x a b| ≤
      Real.sqrt ((normalizedMetric g k).inner x a a) *
        Real.sqrt ((normalizedMetric g k).inner x b b) := by
  let : InnerProductSpace.Core ℝ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :=
    (normalizedMetric g k).toRiemannianMetric.toCore x
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℝ) a b
  change ‖(normalizedMetric g k).inner x a b‖ * ‖(normalizedMetric g k).inner x b a‖ ≤
    (normalizedMetric g k).inner x a a * (normalizedMetric g k).inner x b b at h
  rw [(normalizedMetric g k).symm x b a, Real.norm_eq_abs, ← pow_two, sq_abs] at h
  calc
    |(normalizedMetric g k).inner x a b| =
        Real.sqrt ((normalizedMetric g k).inner x a b ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((normalizedMetric g k).inner x a a *
        (normalizedMetric g k).inner x b b) := Real.sqrt_le_sqrt h
    _ = _ := Real.sqrt_mul (normalizedMetric_inner_self_nonneg g k x a) _

private theorem bilinear_sum_le {V σ : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Fintype σ] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ a b, B a b = B b a) (hp : ∀ a, 0 ≤ B a a) (a : σ → V) :
    B (∑ i, a i) (∑ i, a i) ≤ (Fintype.card σ : ℝ) * ∑ i, B (a i) (a i) := by
  have hy (i j : σ) : B (a i) (a j) ≤ (B (a i) (a i) + B (a j) (a j)) / 2 := by
    have h := hp (a i - a j)
    simp only [_root_.map_sub, _root_.sub_apply, hs (a j) (a i)] at h
    linarith
  simp only [_root_.map_sum, _root_.sum_apply]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, ∑ j, (B (a i) (a i) + B (a j) (a j)) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hy i j
    _ = _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- The actual squared metric norm of a finite sum, with its cardinality constant. -/
theorem normalizedMetric_sum_self_le {σ : Type*} [Fintype σ]
    (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M)
    (a : σ → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (normalizedMetric g k).inner x (∑ i, a i) (∑ i, a i) ≤
      (Fintype.card σ : ℝ) * ∑ i, (normalizedMetric g k).inner x (a i) (a i) :=
  bilinear_sum_le ((normalizedMetric g k).inner x) ((normalizedMetric g k).symm x)
    (normalizedMetric_inner_self_nonneg g k x) a

end DifferentialGeometry.DifferentialForm
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Actual alternation/contraction density is bounded by the covariant energy pointwise. -/
theorem primeFormDensity_le_covariant (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    primeFormDensity g D X α x ≤ (Fintype.card ι : ℝ) *
      ∑ i, (normalizedMetric g (k + 1)).inner x
        (D.alternating (k + 1) α x (X i x)) (D.alternating (k + 1) α x (X i x)) := by
  let A := fun i => D.alternating (k + 1) α x (X i x)
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  have hw := normalizedMetric_sum_self_le g (k + 2) x
    (fun i => covectorWedge (g.inner x (X i x)) (A i))
  have hc := normalizedMetric_sum_self_le g k x (fun i => (A i).curryLeft (X i x))
  have hcl (i : ι) := normalizedMetric_covectorWedge_curryLeft g k x b hbo i i (A i) (A i)
  simp only [hb, ite_true, one_mul] at hcl
  unfold primeFormDensity
  rw [uncurryFin_eq_sum_covectorWedge_frame g X hframe horth]
  exact (add_le_add hw hc).trans_eq (by
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp only [hcl]
    rfl)
end DifferentialGeometry.Geometry.Hodge.Frame
