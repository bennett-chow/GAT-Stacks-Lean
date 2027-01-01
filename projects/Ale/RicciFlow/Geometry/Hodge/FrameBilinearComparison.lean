/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.CoupledPairing
import RicciFlow.Geometry.Hodge.FrameBilinearEnergy
import RicciFlow.Geometry.Hodge.FrameOrdinaryComparison
/-!
# Actual bilinear ordinary-versus-prime comparison

The genuine operator error is the difference between ordinary d/delta and
connection alternation/negative contraction. Pointwise mixed-degree
Cauchy--Schwarz compares the two bilinear energies with one error factor in
either slot. A parallel orthonormal frame bounds the squared error by torsion
squared times the original form norm with an explicit degree/dimension constant.

The test is not differentiated further and no derivative of torsion is used.
The bilinear comparison itself does not require parallelness or a torsion bound.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm ContinuousAlternatingMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Actual ordinary exterior/codifferential bilinear density. -/
def ordinaryFormPairingDensity (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α β : DifferentialForm I M (k + 1)) (x : M) : ℝ :=
  (normalizedMetric g (k + 2)).inner x (exteriorDerivative α x) (exteriorDerivative β x) +
    (normalizedMetric g k).inner x (codifferential g α x) (codifferential g β x)

/-- The true squared ordinary-versus-prime operator error. -/
def formOperatorErrorDensity (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) : ℝ :=
  (normalizedMetric g (k + 2)).inner x
    (exteriorDerivative α x - uncurryFin (D.alternating (k + 1) α x))
    (exteriorDerivative α x - uncurryFin (D.alternating (k + 1) α x)) +
  (normalizedMetric g k).inner x
    (codifferential g α x + ∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x))
    (codifferential g α x + ∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x))

omit [T2Space M] [I.Boundaryless] in
private theorem pair_cs (g : SmoothRiemannianMetric I M) (k l : ℕ) (x : M)
    (a b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (c d : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) :
    |(normalizedMetric g k).inner x a b + (normalizedMetric g l).inner x c d| ≤
      Real.sqrt ((normalizedMetric g k).inner x a a + (normalizedMetric g l).inner x c c) *
      Real.sqrt ((normalizedMetric g k).inner x b b + (normalizedMetric g l).inner x d d) := by
  let p : Bool → ℕ := fun i => if i then l else k
  let A : (i : Bool) → TangentSpace I x [⋀^Fin (p i)]→L[ℝ] ℝ :=
    fun i => match i with | false => a | true => c
  let B : (i : Bool) → TangentSpace I x [⋀^Fin (p i)]→L[ℝ] ℝ :=
    fun i => match i with | false => b | true => d
  have h := abs_sum_normalizedMetric_inner_le g p x A B
  simpa [Fintype.sum_bool, p, A, B, add_comm] using h

omit [DecidableEq ι] in
/-- The actual bilinear operator error costs one zeroth-order factor in either slot. -/
theorem abs_primeFormPairingDensity_sub_ordinary_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α β : DifferentialForm I M (k + 1)) (x : M) :
    |primeFormPairingDensity g D X α β x - ordinaryFormPairingDensity g α β x| ≤
      Real.sqrt (formOperatorErrorDensity g D X α x) *
        Real.sqrt (ordinaryFormPairingDensity g β β x) +
      Real.sqrt (primeFormDensity g D X α x) *
        Real.sqrt (formOperatorErrorDensity g D X β x) := by
  let da := uncurryFin (D.alternating (k + 1) α x)
  let db := uncurryFin (D.alternating (k + 1) β x)
  let ca := -(∑ i, (D.alternating (k + 1) α x (X i x)).curryLeft (X i x))
  let cb := -(∑ i, (D.alternating (k + 1) β x (X i x)).curryLeft (X i x))
  let eda := exteriorDerivative α x - da
  let edb := exteriorDerivative β x - db
  let eca := codifferential g α x - ca
  let ecb := codifferential g β x - cb
  let A := (normalizedMetric g (k + 2)).inner x eda (exteriorDerivative β x) +
    (normalizedMetric g k).inner x eca (codifferential g β x)
  let B := (normalizedMetric g (k + 2)).inner x da edb +
    (normalizedMetric g k).inner x ca ecb
  have h₁ := pair_cs g (k + 2) k x eda (exteriorDerivative β x) eca (codifferential g β x)
  have h₂ := pair_cs g (k + 2) k x da edb ca ecb
  have he : primeFormPairingDensity g D X α β x - ordinaryFormPairingDensity g α β x =
      -A - B := by
    dsimp only [A, B, eda, edb, eca, ecb, ca, cb, da, db,
      primeFormPairingDensity, ordinaryFormPairingDensity]
    simp only [_root_.map_sub, _root_.sub_apply, _root_.map_neg, _root_.neg_apply, neg_neg]
    ring
  have heα : (normalizedMetric g (k + 2)).inner x eda eda +
      (normalizedMetric g k).inner x eca eca = formOperatorErrorDensity g D X α x := by
    simp only [eda, eca, ca, da, sub_neg_eq_add, formOperatorErrorDensity]
  have heβ : (normalizedMetric g (k + 2)).inner x edb edb +
      (normalizedMetric g k).inner x ecb ecb = formOperatorErrorDensity g D X β x := by
    simp only [edb, ecb, cb, db, sub_neg_eq_add, formOperatorErrorDensity]
  have hpα : (normalizedMetric g (k + 2)).inner x da da +
      (normalizedMetric g k).inner x ca ca = primeFormDensity g D X α x := by
    simp only [da, ca, primeFormDensity, _root_.map_neg, _root_.neg_apply, neg_neg]
  change |A| ≤ _ at h₁
  change |B| ≤ _ at h₂
  rw [heα] at h₁
  rw [heβ, hpα] at h₂
  rw [he]
  exact (abs_sub _ _).trans (by
    simpa only [abs_neg, ordinaryFormPairingDensity] using add_le_add h₁ h₂)

/-- The actual full operator error is torsion times the original form, with explicit constant. -/
theorem formOperatorErrorDensity_le
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M (k + 1)) (x : M) :
    formOperatorErrorDensity g D X α x ≤
      (9 / 4 : ℝ) * (k + 1) ^ 2 * (2 * k + 3) * (Fintype.card ι : ℝ) ^ (k + 4) *
        orderedTorsionNorm g D X x ^ 2 * (normalizedMetric g (k + 1)).inner x (α x) (α x) := by
  have hd := normalizedMetric_exteriorDerivative_sub_uncurryFin_le g D X hframe horth hD α x
  have hc := normalizedMetric_codifferential_add_frameContraction_le g D X hframe horth hD α x
  have h := add_le_add hd hc
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact h.trans_eq (by ring)
end DifferentialGeometry.Geometry.Hodge.Frame
