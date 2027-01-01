import Continuation.SignatureChartConnection.ConnectionForm
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Spray

/-! Comparison of the original coordinate coefficients with the native Christoffel map. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open TauCeti.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem symmL_section_mdiff
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) (v : E) :
    MDiffAt (T% (fun y => e.symmL ℝ y v)) x := by
  rw [e.mdifferentiableAt_section_iff I _ hx]
  apply (mdifferentiableAt_const (c := v)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hy]
  exact e.continuousLinearMapAt_symmL hy v

private theorem christoffelMap_eq_connectionForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet)
    (v w : E) :
    christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
        x v w = cov.connectionForm e x (e.symmL ℝ x w) v := by
  let b := Module.finBasis ℝ E
  have hb (i j : Fin (Module.finrank ℝ E)) :
      christoffelMap b (cov.isCovariantDerivativeOn (s := e.baseSet)) x (b j) (b i) =
        cov.connectionForm e x (e.symmL ℝ x (b i)) (b j) := by
    rw [christoffelMap_apply b _ hx,
      symmL_basis_eq_localFrame b hx j, symmL_basis_eq_localFrame b hx i,
      christoffelForm_localFrame_apply b _ hx,
      ← covariantDerivative_localFrame_eq_sum_christoffelSymbol b hx i j,
      CovariantDerivative.connectionForm_apply _ e hx]
    have hsec : cov (e.localFrame b j) x = cov (fun y => e.symmL ℝ y (b j)) x := by
      apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((contMDiffAt_localFrame_of_mem (I := I) (n := 1) e b j hx).mdifferentiableAt
          (by simp)) (symmL_section_mdiff e hx (b j)) (by simp)
      filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
      exact (symmL_basis_eq_localFrame b hy j).symm
    rw [hsec]
  change christoffelMap b _ x v w = _
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  conv_rhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum, sum_apply, map_smul, smul_apply, hb, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The native Christoffel map is the original contraction for the given metric.
The two APIs place the section and direction in opposite argument order. -/
theorem christoffelMap_LeviCivita_at_center
    (g : SmoothRiemannianMetric I M) (x : M)
    (hx : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E)) (v w : E) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    christoffelMap (Module.finBasis ℝ E)
      ((CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOn
        (s := (trivializationAt E (TangentSpace I) x).baseSet)) x v w =
      chartChristoffelContraction g x w v (extChartAt I x x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  let e := trivializationAt E (TangentSpace I) x
  have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  rw [christoffelMap_eq_connectionForm _ e he,
    ← LeviCivita_connectionForm_at_center g x hx w v,
    CovariantDerivative.connectionForm_apply _ e he,
    CovariantDerivative.connectionForm_apply _ e he,
    LeviCivita_eq_current_on_differentiable g _ x (symmL_section_mdiff e he v)]

end DifferentialGeometry.Geometry.Connection
