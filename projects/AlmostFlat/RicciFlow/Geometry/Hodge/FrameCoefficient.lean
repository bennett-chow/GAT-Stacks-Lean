/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.Insertion
import RicciFlow.Geometry.Hodge.FrameDerivative
import RicciFlow.Geometry.Hodge.MetricPairing
import DifferentialGeometry.Tensor.Exterior.ZeroForm

/-!
# Actual alternating-form coefficients in a smooth parallel frame

Evaluation of a smooth form on smooth vector fields is smooth in every degree.
In a parallel frame, actual induced covariant derivatives are exactly scalar
coefficient derivatives. The normalized form metric and insertion pairings are
identified with their ordered coefficients, retaining the correct factorial.
No metric or smoothness assumption is imposed on the connection beyond the
stated frame parallelness. No alternating-map norm instance is changed.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Evaluation on any finite list of smooth vector fields is smooth. -/
theorem contMDiff_apply_smooth_fields {k : ℕ} (α : DifferentialForm I M k)
    (Y : Fin k → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => α x (fun i => Y i x)) := by
  induction k with
  | zero =>
    convert contMDiff_toFunction α using 1
    funext x
    change α x (fun i => Y i x) = α x 0
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have h := ih (insertion (Y 0) α) (fun i => Y i.succ)
    convert h using 1
    funext x
    change α x (fun i => Y i x) = α x (Fin.cons (Y 0 x) (fun i => Y i.succ x))
    congr 1
    ext i
    cases i using Fin.cases <;> rfl
end DifferentialGeometry.DifferentialForm
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*}
/-- Actual ordered form coefficients in the supplied smooth fields. -/
def formCoefficient (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => α x (fun i => X (v i) x), contMDiff_apply_smooth_fields α (fun i => X (v i))⟩
/-- The coefficient is actual evaluation, independently of smoothness witnesses. -/
@[simp] theorem formCoefficient_apply
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) (x : M) :
    formCoefficient X α v x = α x (fun i => X (v i) x) := rfl
variable [FiniteDimensional ℝ E] [T2Space M]
theorem alternating_apply_eq_derivative_coefficient
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α : DifferentialForm I M k)
    (i : ι) (v : Fin k → ι) (x : M) :
    D.alternating k α x (X i x) (fun j => X (v j) x) =
      directionalDerivative (X i) (formCoefficient X α v) x := by
  classical
  rw [CovariantDerivative.alternating_apply_of_mdifferentiableAt D k
    (fun j y => X (v j) y) α.mdifferentiableAt (fun j => (X (v j)).mdifferentiableAt)]
  have hz : ∑ j, α x (Function.update (fun l => X (v l) x) j
      (D (X (v j)) x (X i x))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hD]
    exact (α x).map_coord_zero j (by simp)
  rw [hz, sub_zero]
  rfl

variable [Fintype ι] [DecidableEq ι]
omit [T2Space M] in
/-- The actual normalized metric equals the factorial-normalized coefficient pairing. -/
theorem normalizedMetric_inner_eq_coefficients (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α β : DifferentialForm I M k) (x : M) :
    (normalizedMetric g k).inner x (α x) (β x) =
      (k.factorial : ℝ)⁻¹ * ∑ v, formCoefficient X α v x * formCoefficient X β v x := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  rw [normalizedMetric_inner_eq_sum g k x b hbo]
  simp only [hb, formCoefficient_apply]

/-- Covariant derivative pairings use the same form factorial; the derivative slot is separate. -/
theorem normalizedMetric_covariant_inner_eq_coefficients (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α β : DifferentialForm I M k)
    (i j : ι) (x : M) :
    (normalizedMetric g k).inner x (D.alternating k α x (X i x))
        (D.alternating k β x (X j x)) =
      (k.factorial : ℝ)⁻¹ * ∑ v,
        directionalDerivative (X i) (formCoefficient X α v) x *
          directionalDerivative (X j) (formCoefficient X β v) x := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  rw [normalizedMetric_inner_eq_sum g k x b hbo]
  simp only [hb, alternating_apply_eq_derivative_coefficient D X hD]

theorem normalizedMetric_insertion_covariant_inner_eq_coefficients
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (α β : DifferentialForm I M (k + 1))
    (i j l m : ι) (x : M) :
    (normalizedMetric g k).inner x
        ((D.alternating (k + 1) α x (X i x)).curryLeft (X l x))
        ((D.alternating (k + 1) β x (X j x)).curryLeft (X m x)) =
      (k.factorial : ℝ)⁻¹ * ∑ v : Fin k → ι,
        directionalDerivative (X i) (formCoefficient X α (Fin.cons l v)) x *
          directionalDerivative (X j) (formCoefficient X β (Fin.cons m v)) x := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  rw [normalizedMetric_inner_eq_sum g k x b hbo]
  simp only [hb, ContinuousAlternatingMap.curryLeft_apply_apply]
  have hc (l : ι) (v : Fin k → ι) :
      Matrix.vecCons (X l x) (fun i => X (v i) x) =
        (fun i => X ((Fin.cons l v : Fin (k + 1) → ι) i) x) := by
    ext i
    cases i using Fin.cases <;> rfl
  simp only [hc, alternating_apply_eq_derivative_coefficient D X hD]
end DifferentialGeometry.Geometry.Hodge.Frame
