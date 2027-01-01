import IndexTheory.Geometry.UnitSphereBundle
import DifferentialGeometry.Bundle.Section
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth metric normalization of a nonvanishing tangent field -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.MetricUnitTangent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P]
local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- A nonzero smooth tangent field along a smooth map has a smooth normalization
into the actual metric unit tangent bundle. -/
def normalizeAlong (g : SmoothRiemannianMetric I M) (q : C^∞⟮J, P; I, M⟯)
    (V : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff J I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hne : ∀ p, V p ≠ 0) : C^∞⟮J, P; SModel, MetricUnitTangent g⟯ := by
  have hp (p : P) : 0 < g.inner (q p) (V p) (V p) := g.pos (q p) (V p) (hne p)
  let f : P → MetricUnitTangent g := fun p =>
    ⟨⟨q p,(Real.sqrt (g.inner (q p) (V p) (V p)))⁻¹ • V p⟩, by
      change g.inner (q p) ((Real.sqrt _)⁻¹ • V p) ((Real.sqrt _)⁻¹ • V p) = 1
      rw [metric_smul2]
      have hs := Real.sq_sqrt (hp p).le
      have hn := (Real.sqrt_pos.mpr (hp p)).ne'
      field_simp
      nlinarith⟩
  refine ⟨f,(contMDiff_iff g f).mpr ?_⟩
  have hT := ContMDiff.clm_bundle_apply₂ (E₁ := TangentSpace I) (E₂ := TangentSpace I)
    (E₃ := fun _ : M => ℝ) (b := q) (ψ := fun p => g.inner (q p))
    (v := V) (w := V) (g.contMDiff.comp q.contMDiff) hV hV
  have hsq : ContMDiff J 𝓘(ℝ) ∞ (fun p => g.inner (q p) (V p) (V p)) :=
    fun p => (contMDiffAt_totalSpace.mp (hT p)).2
  have hsqrt : ContMDiff J 𝓘(ℝ) ∞ (fun p => Real.sqrt (g.inner (q p) (V p) (V p))) := by
    intro p
    exact (Real.contDiffAt_sqrt (hp p).ne').contMDiffAt.comp p (hsq p)
  exact (hsqrt.inv₀ (fun p => (Real.sqrt_pos.mpr (hp p)).ne')).smul_bundle hV

@[simp]
theorem base_normalizeAlong (g : SmoothRiemannianMetric I M) (q : C^∞⟮J, P; I, M⟯)
    (V : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff J I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hne : ∀ p, V p ≠ 0) (p : P) :
    base (normalizeAlong g q V hV hne p) = q p := rfl

@[simp]
theorem vec_normalizeAlong (g : SmoothRiemannianMetric I M) (q : C^∞⟮J, P; I, M⟯)
    (V : (p : P) → TangentSpace I (q p))
    (hV : ContMDiff J I.tangent ∞ (fun p => (⟨q p,V p⟩ : TangentBundle I M)))
    (hne : ∀ p, V p ≠ 0) (p : P) :
    vec (normalizeAlong g q V hV hne p) =
      (Real.sqrt (g.inner (q p) (V p) (V p)))⁻¹ • V p := rfl

end DifferentialGeometry.MetricUnitTangent
