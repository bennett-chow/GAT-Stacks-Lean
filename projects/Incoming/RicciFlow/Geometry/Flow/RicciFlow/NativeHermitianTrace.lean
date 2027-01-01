/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSharpSmoothing
import RicciFlow.Analysis.Complex.ComplexMixedTraceVolume
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The half-real trace controls every complex direction -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The native complex trace uses one half the real trace. -/
def nativeHermitianTraceContract (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  (∀ x v w, g.inner x (ComplexManifold.canonicalRealTangentJ x v)
    (ComplexManifold.canonicalRealTangentJ x w) = g.inner x v w) →
  (∀ x v w, h.inner x (ComplexManifold.canonicalRealTangentJ x v)
    (ComplexManifold.canonicalRealTangentJ x w) = h.inner x v w) →
  ∀ x, let τ := MixedTrace.complexTrace g (ComplexManifold.canonicalFundamentalForm h) x
       0 ≤ τ ∧ ∀ v, h.inner x v v ≤ τ * g.inner x v v

section Pair

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma two_directions (A : V →ₗ[ℝ] V) (hp : ∀ v, 0 ≤ inner ℝ v (A v))
    {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : inner ℝ v w = 0) :
    inner ℝ v (A v) + inner ℝ w (A w) ≤ LinearMap.trace ℝ V A := by
  classical
  have hne : v ≠ w := by
    rintro rfl
    rw [real_inner_self_eq_norm_sq, hv] at ho
    norm_num at ho
  let s : Set V := {v, w}
  have hs : Orthonormal ℝ ((↑) : s → V) := by
    constructor
    · rintro ⟨x, hx⟩
      rcases hx with h | h <;> subst h
      · exact hv
      exact hw
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    rcases hx with h₁ | h₁ <;> rcases hy with h₂ | h₂ <;> subst h₁ <;> subst h₂
    · exact (h rfl).elim
    · exact ho
    · exact (real_inner_comm _ _).trans ho
    exact (h rfl).elim
  obtain ⟨u, b, hsub, hb⟩ := hs.exists_orthonormalBasis_extension
  let i : u := ⟨v, hsub (by simp [s])⟩
  let j : u := ⟨w, hsub (by simp [s])⟩
  have hij : i ≠ j := fun h => hne (congrArg Subtype.val h)
  have hi : b i = v := congrFun hb i
  have hj : b j = w := congrFun hb j
  let F := fun k => inner ℝ (b k) (A (b k))
  rw [LinearMap.trace_eq_sum_inner A b]
  calc
    _ = ∑ k ∈ ({i, j} : Finset u), F k := by simp [F, hij, hi, hj]
    _ ≤ ∑ k, F k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => hp (b k))

private lemma half_trace (A : V →ₗ[ℝ] V) (hp : ∀ v, 0 ≤ inner ℝ v (A v))
    (J : V → V) (hJ : ∀ v, inner ℝ (J v) (J v) = inner ℝ v v)
    (ho : ∀ v, inner ℝ v (J v) = 0)
    (ha : ∀ v, inner ℝ (J v) (A (J v)) = inner ℝ v (A v)) :
    0 ≤ LinearMap.trace ℝ V A / 2 ∧
      ∀ v, inner ℝ v (A v) ≤ LinearMap.trace ℝ V A / 2 * inner ℝ v v := by
  constructor
  · rw [LinearMap.trace_eq_sum_inner A (stdOrthonormalBasis ℝ V)]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => hp _) zero_le_two
  intro v
  by_cases hz : v = 0
  · simp [hz]
  let u := ‖v‖⁻¹ • v
  have hv := norm_pos_iff.mpr hz
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']
  have hw : ‖J u‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, hJ, real_inner_self_eq_norm_sq, hu, one_pow, Real.sqrt_one]
  have h := two_directions A hp hu hw (ho u)
  rw [ha] at h
  have h' : inner ℝ u (A u) ≤ LinearMap.trace ℝ V A / 2 := by linarith only [h]
  unfold u at h'
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    inv_mul_le_iff₀ hv, inv_mul_le_iff₀ hv] at h'
  rw [real_inner_self_eq_norm_sq]
  exact h'.trans_eq (by ring)

end Pair

open ComplexManifold
local notation "II" => 𝓘(ℝ, E)

omit [T2Space M] in
/-- Apply the two-direction estimate in the actual source tangent
inner product to the raised terminal fundamental form. -/
theorem native_hermitian_trace (g h : SmoothRiemannianMetric II M) :
    nativeHermitianTraceContract g h := by
  intro hg hh x
  let A := MixedTrace.raisedEndomorphism g (canonicalFundamentalForm h) x
  let J := canonicalRealTangentJ (E := E) x
  have he (v : TangentSpace II x) : g.inner x (A v) v = h.inner x v v := by
    unfold A
    rw [MixedTrace.inner_raisedEndomorphism, canonicalFundamentalForm_apply h hh, hh]
  have ho (v : TangentSpace II x) : g.inner x v (J v) = 0 := by
    have hz := hg x v (canonicalRealTangentJ x v)
    rw [canonicalRealTangentJ_sq, map_neg, g.symm x _ v] at hz
    exact eq_zero_of_neg_eq hz
  let D := (Tensor0SBundle.tangentMetricData (I := II) g x).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace II x) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace II x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace II x) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace II x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace II x) _ _ _ D.toCore.toCore
  have hmetric (v w : TangentSpace II x) : inner ℝ v w = g.inner x v w := by
    rw [← Tensor0SBundle.TangentMetricData.inner_eq
      (Tensor0SBundle.tangentMetricData (I := II) g x) v w]
    exact Tensor0SBundle.MetricFiberData.toCore_inner D v w
  have ha (v : TangentSpace II x) : inner ℝ v (A v) = h.inner x v v := by
    rw [real_inner_comm, hmetric, he]
  have hp (v : TangentSpace II x) : 0 ≤ inner ℝ v (A v) :=
    (metric_inner_self_nonneg h x v).trans_eq (ha v).symm
  have hj (v : TangentSpace II x) : inner ℝ (J v) (J v) = inner ℝ v v := by
    rw [hmetric, hmetric]
    exact hg x v v
  have hd := half_trace A hp J hj (fun v => (hmetric v (J v)).trans (ho v))
    (fun v => (ha (J v)).trans ((hh x v v).trans (ha v).symm))
  refine ⟨hd.1, fun v => ?_⟩
  have hv := hd.2 v
  rw [ha, hmetric] at hv
  exact hv

end DifferentialGeometry.PDE.RicciFlow
end
