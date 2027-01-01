import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Measuring a velocity and maximizing a rate

Foundations of Riemannian Geometry.
Lean 4.35.0-rc3. DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.

We use Ziyang Qin's metricFlatMap, metricSharp and gradFun directly.
The directional interpretation requires differentiability. The algebra of
the total map mfderiv makes sense even at an exceptional point.
-/

noncomputable section
open Module DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Matrix

namespace MeasuringVelocities

section Basis

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem gram_change (b : Basis ι ℝ V) (c : Basis κ ℝ V) (B : LinearMap.BilinForm ℝ V) :
    LinearMap.BilinForm.toMatrix c B =
      (b.toMatrix c)ᵀ * LinearMap.BilinForm.toMatrix b B * b.toMatrix c :=
  (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c B).symm

theorem gram_pullback (b : Basis ι ℝ V) (c : Basis κ ℝ W) (A : V →ₗ[ℝ] W)
    (B : LinearMap.BilinForm ℝ W) :
    LinearMap.BilinForm.toMatrix b (B.comp A A) =
      (LinearMap.toMatrix b c A)ᵀ * LinearMap.BilinForm.toMatrix c B *
        LinearMap.toMatrix b c A :=
  LinearMap.BilinForm.toMatrix_comp c b B A A

theorem positive_pullback_iff (B : LinearMap.BilinForm ℝ W)
    (hB : ∀ w : W, w ≠ 0 → 0 < B w w) (A : V →ₗ[ℝ] W) :
    (∀ v : V, v ≠ 0 → 0 < B (A v) (A v)) ↔ Function.Injective A := by
  constructor
  · intro hp v w h
    by_contra hne
    have hpos := hp (v - w) (sub_ne_zero.mpr hne)
    simp [map_sub, h] at hpos
  · intro hi v hv
    exact hB _ (fun h => hv (hi (h.trans (map_zero A).symm)))

end Basis

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (p : M)

theorem sharp_unique (α : Dual ℝ (TangentSpace I p)) (v : TangentSpace I p) :
    (∀ w, g.inner p v w = α w) ↔ v = metricSharp g p α := by
  constructor
  · intro h
    apply (metricFlatMap g p).injective
    apply LinearMap.ext
    intro w
    rw [metricFlatMap_apply, metricFlatMap_apply, inner_metricSharp, h]
  · rintro rfl w
    exact inner_metricSharp g p α w

theorem sharp_components {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ (TangentSpace I p)) (α : Dual ℝ (TangentSpace I p)) (i : ι) :
    ∑ j, g.inner p (b i) (b j) * b.repr (metricSharp g p α) j = α (b i) := by
  let v := metricSharp g p α
  calc
    _ = g.inner p (b i) (∑ j, b.repr v j • b j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    _ = α (b i) := by rw [b.sum_repr, inner_metricSharp_right]

theorem gradient_characterization (f : M → ℝ) (v : TangentSpace I p) :
    v = gradFun g f p ↔
      ∀ w : TangentSpace I p, g.inner p v w =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p) (mfderiv I 𝓘(ℝ) f p w) :=
  (sharp_unique g p (mfderiv I 𝓘(ℝ) f p).toLinearMap v).symm

theorem gradient_zero_iff (f : M → ℝ) :
    gradFun g f p = 0 ↔ mfderiv I 𝓘(ℝ) f p = 0 := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    have hw := inner_gradFun g f p w
    rw [h, map_zero] at hw
    exact hw.symm
  · exact gradFun_eq_zero_of_mfderiv_eq_zero g f

omit [Module.Finite ℝ E] in
theorem unit_normalization (v : TangentSpace I p) (r : ℝ) (hr : 0 < r)
    (hv : g.inner p v v = r ^ 2) :
    g.inner p (r⁻¹ • v) (r⁻¹ • v) = 1 := by
  simp only [map_smul, smul_apply, smul_eq_mul, hv]
  field_simp

theorem unit_gap (α : Dual ℝ (TangentSpace I p)) (r : ℝ)
    (hr : g.inner p (metricSharp g p α) (metricSharp g p α) = r ^ 2)
    (w : TangentSpace I p) (hw : g.inner p w w = 1) :
    g.inner p (metricSharp g p α - r • w) (metricSharp g p α - r • w) =
      2 * r * (r - α w) := by
  simp only [map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hw, hr,
    inner_metricSharp, inner_metricSharp_right]
  ring

theorem best_unit_velocity (α : Dual ℝ (TangentSpace I p)) (r : ℝ) (hr : 0 < r)
    (hv : g.inner p (metricSharp g p α) (metricSharp g p α) = r ^ 2)
    (w : TangentSpace I p) (hw : g.inner p w w = 1) :
    α w ≤ r ∧ (α w = r ↔ w = r⁻¹ • metricSharp g p α) := by
  have hgap := unit_gap g p α r hv w hw
  have h₀ := metric_inner_self_nonneg g p (metricSharp g p α - r • w)
  rw [hgap] at h₀
  have hpos : 0 < 2 * r := by positivity
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₀ hpos)
  · constructor
    · intro he
      have h : metricSharp g p α = r • w := by
        by_contra hn
        have hne := g.pos p _ (sub_ne_zero.mpr hn)
        rw [hgap, he, sub_self, mul_zero] at hne
        exact (lt_irrefl _ hne)
      rw [h, inv_smul_smul₀ hr.ne']
    · intro he
      have hz : metricSharp g p α - r • w = 0 := by
        rw [he, smul_inv_smul₀ hr.ne', sub_self]
      rw [hz, map_zero] at hgap
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hgap.symm).resolve_left hpos.ne')).symm

/-- For a nonzero reading, normalizing its metric representative gives
the unique unit vector at which the greatest reading is attained. -/
theorem maximum_rate (α : Dual ℝ (TangentSpace I p)) (ha : α ≠ 0) :
    let v := metricSharp g p α
    let r := Real.sqrt (g.inner p v v)
    0 < r ∧ g.inner p (r⁻¹ • v) (r⁻¹ • v) = 1 ∧ α (r⁻¹ • v) = r ∧
      ∀ w : TangentSpace I p, g.inner p w w = 1 →
        α w ≤ r ∧ (α w = r ↔ w = r⁻¹ • v) := by
  let v := metricSharp g p α
  let r := Real.sqrt (g.inner p v v)
  have hn : v ≠ 0 := by
    intro h
    apply ha
    apply LinearMap.ext
    intro w
    have h₁ : g.inner p v w = α w := inner_metricSharp g p α w
    rw [h, map_zero] at h₁
    exact h₁.symm
  have hpos := g.pos p v hn
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hs : g.inner p v v = r ^ 2 := (Real.sq_sqrt hpos.le).symm
  have hu := unit_normalization g p v r hr hs
  exact ⟨hr, hu, ((best_unit_velocity g p α r hr hs _ hu).2).mpr rfl,
    best_unit_velocity g p α r hr hs⟩

theorem steepest_ascent (f : M → ℝ)
    (hne : mfderiv I 𝓘(ℝ) f p ≠ 0) :
    let rate := fun w => NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)
      (mfderiv I 𝓘(ℝ) f p w)
    let v := gradFun g f p
    let r := Real.sqrt (g.inner p v v)
    ∃ u : TangentSpace I p, g.inner p u u = 1 ∧ u = r⁻¹ • v ∧
      ∀ w : TangentSpace I p, g.inner p w w = 1 →
        rate w ≤ rate u ∧ (rate w = rate u ↔ w = u) := by
  let α : Dual ℝ (TangentSpace I p) := (mfderiv I 𝓘(ℝ) f p).toLinearMap
  have ha : α ≠ 0 := by
    intro h
    apply hne
    exact ContinuousLinearMap.ext fun w => LinearMap.congr_fun h w
  let v := metricSharp g p α
  let r := Real.sqrt (g.inner p v v)
  let u := r⁻¹ • v
  obtain ⟨_, hu, he, h⟩ := maximum_rate g p α ha
  refine ⟨u, hu, rfl, fun w hw => ?_⟩
  change α w ≤ α u ∧ (α w = α u ↔ w = u)
  have he' : α u = r := he
  rw [he']
  exact h w hw

end Riemannian

section Examples

/-- A criterion that retains the mixed term, even in an oblique basis. -/
theorem positive_plane (a b c : ℝ) (ha : 0 < a) (hd : 0 < a * c - b ^ 2)
    (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have h : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
      (a*x + b*y) ^ 2 + (a*c - b^2) * y ^ 2 := by ring
  apply pos_of_mul_pos_right _ ha.le
  rw [h]
  by_cases hy : y = 0
  · have hx := hxy.resolve_right (not_not.mpr hy)
    rw [hy, mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx))
      (mul_nonneg hd.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))

theorem polarization_plane (s a b : ℝ) :
    a ^ 2 + (s * a + b) ^ 2 = (1 + s ^ 2) * a ^ 2 + 2 * s * a * b + b ^ 2 := by
  ring

theorem weighted_gradient (c : ℝ) (hc : 0 < c) (a b : ℝ) :
    c ^ 2 * (2 / c ^ 2) * a + 1 * b = 2 * a + b ∧
    c ^ 2 * (2 / c ^ 2) ^ 2 + 1 = 4 / c ^ 2 + 1 := by
  constructor <;> field_simp
  ring

theorem shear_gradient (a b : ℝ) :
    (5*2 + 2*(-3)) * a + (2*2 + 1*(-3)) * b = 4*a + b ∧
    (2 : ℝ)*2 + (-3) = 1 := by
  constructor <;> ring

end Examples

end MeasuringVelocities
