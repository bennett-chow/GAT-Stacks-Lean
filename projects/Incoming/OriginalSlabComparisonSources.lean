/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison

/-! # Comparison on the positive set -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection


/-- A subsolution inequality on the positive set suffices for comparison. -/
def nativePositiveComparisonContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (a T K : ℝ) (J : Set ℝ), 0 < T → 0 ≤ K → IsOpen J → J ⊆ D.regular →
    (∀ r ∈ Icc 0 T, a + r ∈ J) →
    (∀ r ∈ Icc 0 T, ∀ x, -K ≤ metricScalarAt (S.family.metric (a + r)) x) →
    ∀ (L : C^∞⟮I, M; ℝ⟯), exceptionalSlabBounds S a T L →
    ∀ (V : ℝ → C^∞⟮I, M; ℝ⟯) (U : ℝ → M → ℝ),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)) →
    slabAction S a T U →
    (∀ r ∈ Icc 0 T, ∀ x,
      normGradSqFun (S.family.metric (a + r)) (V (a + r)) x ≤ U (a + r) x) →
    (∀ x, V a x ≤ 0) →
    (∀ r ∈ Icc 0 T, ∀ x, 0 < V (a + r) x → deriv (fun t => V t x) (a + r) ≤
      ΔG (S.family.metric (a + r)) (V (a + r)) x) →
    ∀ x, V (a + T) x ≤ 0

open DifferentialGeometry.Analysis.ConvexLogCutoff
open private heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison

private lemma profile_nn (x : ℝ) : 0 ≤ rho x := by
  rcases le_total x 0 with h | h
  · exact (rho_spec.2.2.1 x h).ge
  exact intervalIntegral.integral_nonneg_of_forall h Real.smoothTransition.nonneg

private lemma profile_zero {x : ℝ} (h : rho x = 0) : x ≤ 0 := by
  have hm : IsLocalMin rho x := Eventually.of_forall fun y => h.le.trans (profile_nn y)
  exact Real.smoothTransition.zero_iff_nonpos.mp
    ((rho_spec.2.2.2.1 x).symm.trans hm.deriv_eq_zero)

/-- A smooth convex positive-part test preserves finite action without bounding the field. -/
theorem native_positive_comparison {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativePositiveComparisonContract S := by
  intro hS a T K J hT hk ho hj hreg hl L hL V U hu hi hb hz hd
  obtain ⟨hc, _, h₀, he, hp, hpp, _⟩ := rho_spec
  let W : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
    ⟨fun x => rho (V t x), hc.contMDiff.comp (V t).contMDiff⟩
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => W p.1 p.2) (J ×ˢ (univ : Set M)) :=
    hc.contMDiff.comp_contMDiffOn hu
  have hw (r : ℝ) (hr : r ∈ Icc 0 T) (x : M) :
      normGradSqFun (S.family.metric (a + r)) (W (a + r)) x ≤ U (a + r) x := by
    let g := S.family.metric (a + r)
    let f := V (a + r)
    have hh : gradFun g (W (a + r)) x = deriv rho (f x) • gradFun g f x :=
      gradFun_comp g (hc.differentiable (by simp) _) (f.contMDiff.mdifferentiable (by simp) x)
    refine le_trans ?_ (hb r hr x)
    change normGradSqFun g (W (a + r)) x ≤ normGradSqFun g f x
    rw [normGradSqFun_def, hh, normGradSqFun_def]
    simp only [map_smul, smul_apply, smul_eq_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (hp _).1
      (metric_inner_self_nonneg g x _)) (hp _).2).trans
        (mul_le_of_le_one_left (metric_inner_self_nonneg g x _) (hp _).2)
  have hw' (r : ℝ) (hr : r ∈ Icc 0 T) (x : M) :
      deriv (fun t => W t x) (a + r) ≤ ΔG (S.family.metric (a + r)) (W (a + r)) x := by
    let g := S.family.metric (a + r)
    let f := V (a + r)
    have hh := ((hc.differentiable (by simp) (f x)).hasDerivAt.comp (a + r)
      (heat_slice_dt ho hu (hreg r hr) x)).deriv
    refine le_trans (le_of_eq hh) ?_
    refine le_trans ?_ (Δ_g_comp_smooth g f rho hc x).symm.le
    refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (hpp _) (metric_inner_self_nonneg g x _)))
    rcases lt_or_ge 0 (f x) with h | h
    · exact mul_le_mul_of_nonneg_left (hd r hr x h) (hp _).1
    rw [he, Real.smoothTransition.zero_of_nonpos h, zero_mul, zero_mul]
  have h := native_slab_comparison S hS a T K J hT hk ho hj hreg hl L hL W U hs hi hw
    (fun x => h₀ _ (hz x)) (fun _ _ _ => profile_nn _) hw'
  exact fun x => profile_zero (h x)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_positive_comparison))

end DifferentialGeometry.PDE.RicciFlow
end
