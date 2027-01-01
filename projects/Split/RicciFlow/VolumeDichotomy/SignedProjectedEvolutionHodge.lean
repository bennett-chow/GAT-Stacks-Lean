import RicciFlow.VolumeDichotomy.SignedProjectedEvolution

/-! # The induced connection commutes with horizontal Hodge duality

The cyclic oriented bivectors `(e₁∧e₂,e₂∧e₀,e₀∧e₁)` have the same connection
matrix as `(e₀,e₁,e₂)`. Thus applying the Hodge identification to restricted
curvature preserves the induced tensor connection in every ambient direction.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

/-- Matrix of the induced exterior-square connection in the cyclic Hodge
basis. This is the ordinary wedge Leibniz rule in the two vector slots. -/
def cyclicHodgeConnectionMatrix (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  let (a,b) := horizontalHodgePair i
  let (c,d) := horizontalHodgePair j
  Γ a c * (if b=d then 1 else 0) - Γ b c * (if a=d then 1 else 0) +
    Γ b d * (if a=c then 1 else 0) - Γ a d * (if b=c then 1 else 0)

/-- The finite-dimensional algebraic content of parallel Hodge duality. -/
theorem cyclicHodgeConnectionMatrix_eq_of_skew
    (Γ : Matrix (Fin 3) (Fin 3) ℝ) (hΓ : ∀ i j, Γ i j = -Γ j i) :
    cyclicHodgeConnectionMatrix Γ = Γ := by
  have h00 := hΓ 0 0
  have h11 := hΓ 1 1
  have h22 := hΓ 2 2
  have h01 := hΓ 0 1
  have h02 := hΓ 0 2
  have h12 := hΓ 1 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cyclicHodgeConnectionMatrix,horizontalHodgePair] <;> linarith

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Actual connection coefficients of the moving three-plane in an
orthonormal horizontal frame, with derivative direction `V` ambient. -/
def horizontalInducedConnectionMatrix (g : SmoothRiemannianMetric I M)
    (ν : ∀ y : M, TangentSpace I y)
    (U : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (V : TangentSpace I x) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  g.inner x (normalComplementCov g ν (fun y => U j y) x V) (U i x)

omit [T2Space M] in
/-- Metric compatibility makes the actual induced connection matrix skew. -/
theorem horizontalInducedConnectionMatrix_skew
    (g : SmoothRiemannianMetric I M) (ν : ∀ y : M, TangentSpace I y)
    (U : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (V : TangentSpace I x)
    (hH : ∀ i, g.inner x (U i x) (ν x) = 0)
    (hON : ∀ i j, (fun y => g.inner y (U i y) (U j y)) =ᶠ[nhds x]
      fun _ => if i=j then 1 else 0) :
    ∀ i j, horizontalInducedConnectionMatrix g ν U x V i j =
      -horizontalInducedConnectionMatrix g ν U x V j i := by
  intro i j
  have hc := IsMetricCompatible.mvfderiv_inner
    (leviCivitaConnectionOfMetric_isMetricCompatible g) V
    ((U j).contMDiff.mdifferentiableAt (by simp))
    ((U i).contMDiff.mdifferentiableAt (by simp))
  have hz : mvfderiv I (fun y => g.inner y (U j y) (U i y)) x V = 0 := by
    rw [DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr V (hON j i),
      mvfderiv_const]
    rfl
  rw [hz] at hc
  change 0 = g.inner x (metricCov g (fun y => U j y) x V) (U i x) +
    g.inner x (U j x) (metricCov g (fun y => U i y) x V) at hc
  have hi : g.inner x (ν x) (U i x) = 0 := by rw [g.symm]; exact hH i
  have hj : g.inner x (ν x) (U j x) = 0 := by rw [g.symm]; exact hH j
  simp only [horizontalInducedConnectionMatrix,normalComplementCov,
    normalComplementProjection,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    hi,hj,mul_zero,sub_zero]
  rw [g.symm x (U j x)] at hc
  linarith

omit [T2Space M] in
/-- Hodge duality identifies the genuine induced exterior-square connection
with the genuine induced connection on the three-plane. -/
theorem horizontalHodge_induced_connection_parallel
    (g : SmoothRiemannianMetric I M) (ν : ∀ y : M, TangentSpace I y)
    (U : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (V : TangentSpace I x)
    (hH : ∀ i, g.inner x (U i x) (ν x) = 0)
    (hON : ∀ i j, (fun y => g.inner y (U i y) (U j y)) =ᶠ[nhds x]
      fun _ => if i=j then 1 else 0) :
    cyclicHodgeConnectionMatrix (horizontalInducedConnectionMatrix g ν U x V) =
      horizontalInducedConnectionMatrix g ν U x V :=
  cyclicHodgeConnectionMatrix_eq_of_skew _
    (horizontalInducedConnectionMatrix_skew g ν U x V hH hON)

end RicciFlow.VolumeDichotomy
