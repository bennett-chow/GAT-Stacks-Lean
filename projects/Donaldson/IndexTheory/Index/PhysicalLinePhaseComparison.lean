import IndexTheory.Index.PhysicalLineTransitionSmooth
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalLinePhaseComparison
open Set Topology Bundle OrbitPrincipalFiber
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- Actual phase coefficients depend on the physical spinor, so affine
recentering preserves the whole coefficient, not just its value on solutions. -/
theorem coefficient_eq (u v : E) (l m : E →L[ℂ] ℂ) (x y : A × E)
    (h : u+x.2=v+y.2) :
    PhysicalLineTransitionSmooth.coefficient u l m x=
      PhysicalLineTransitionSmooth.coefficient v l m y := by
  have hu : u+(CirclePhaseSlice.normalizeScalar m (u+x.2)-u)=
      CirclePhaseSlice.normalizeScalar m (u+x.2) := by abel
  have hv : v+(CirclePhaseSlice.normalizeScalar m (v+y.2)-v)=
      CirclePhaseSlice.normalizeScalar m (v+y.2) := by abel
  unfold PhysicalLineTransitionSmooth.coefficient PhysicalPhaseTransition.normalize
  dsimp only
  rw [hu,hv,h]

omit [NormedSpace ℝ A] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- The native two-phase patch and native transition agree at genuine orbit
representatives with the same physical spinor. -/
theorem projection_comparison (S T : Set (A × E)) (u v : E)
    [aS : MulAction Circle S] [aT : MulAction Circle T]
    (haS : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (haT : ∀ (z : Circle) (x : T), (z • x).val=UniversalCircle4.shiftCircle v z x.val)
    (x : S) (y : T) (hspin : u+x.val.2=v+y.val.2) (l m : E →L[ℂ] ℂ) :
    (projection x ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) l ↔
      projection y ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T v) l) ∧
    (projection y ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T v) l ∩
      CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T v) m →
    ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate S u) l m (projection x) : Circle) : ℂ)=
      ((CircleCoordinateBundle.transition (PhysicalPrincipalBundle.coordinate T v) l m (projection y) : Circle) : ℂ)) := by
  have hpatch (i : E →L[ℂ] ℂ) :
      (projection x ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate S u) i ↔
      projection y ∈ CircleCoordinatePrincipal.chartDomain (PhysicalPrincipalBundle.coordinate T v) i) := by
    rw [CircleCoordinatePrincipal.projection_mem_chartDomain _ (PhysicalPrincipalBundle.coordinate_equivariant S u haS),
      CircleCoordinatePrincipal.projection_mem_chartDomain _ (PhysicalPrincipalBundle.coordinate_equivariant T v haT)]
    change i (u+x.val.2)≠0 ↔ i (v+y.val.2)≠0
    rw [hspin]
  refine ⟨hpatch l,?_⟩
  intro hy
  have hl := (CircleCoordinatePrincipal.projection_mem_chartDomain _
    (PhysicalPrincipalBundle.coordinate_equivariant T v haT) l y).mp hy.1
  have hm := (CircleCoordinatePrincipal.projection_mem_chartDomain _
    (PhysicalPrincipalBundle.coordinate_equivariant T v haT) m y).mp hy.2
  have hl' : l (u+x.val.2)≠0 := by rw [hspin]; exact hl
  have hm' : m (u+x.val.2)≠0 := by rw [hspin]; exact hm
  rw [PhysicalLineTransitionSmooth.transition_projection S u haS l m x hl' hm',
    PhysicalLineTransitionSmooth.transition_projection T v haT l m y hl hm]
  exact coefficient_eq u v l m x.val y.val hspin
end IndexTheory.Index.PhysicalLinePhaseComparison
#lint- only unusedArguments simpNF synTaut
