import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.BlockLimits

/-! Vector first-jet compactness in the common ambient product for the embedded bodies. -/
noncomputable section
open Set Metric Filter Function Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Finitely many separating scalar projections detect uniform convergence of actual vector
first jets. The limit differential is a linear map on the same parameter tangent space. -/
theorem exists_uniform_vectorJet_of_rows {J X : Type*} [Finite J] [TopologicalSpace X]
    (p : J → V →L[ℝ] ℝ) (hp : ∀ v w : V, (∀ j, p j v = p j w) → v = w)
    (v : ℕ → X → V × (E →L[ℝ] V))
    (h : ∀ j, ∃ G : X → ℝ × (E →L[ℝ] ℝ), Continuous G ∧ TendstoUniformly
      (fun i x => (p j (v i x).1,(p j).comp (v i x).2)) G atTop) :
    ∃ G : X → V × (E →L[ℝ] V), Continuous G ∧ TendstoUniformly v G atTop := by
  classical
  let := Fintype.ofFinite J
  let P : V × (E →L[ℝ] V) →ₗ[ℝ] (J → ℝ × (E →L[ℝ] ℝ)) :=
    { toFun := fun w j => (p j w.1,(p j).comp w.2)
      map_add' := by
        intro a b
        funext j
        exact Prod.ext (map_add ..) (ContinuousLinearMap.comp_add ..)
      map_smul' := by
        intro c a
        funext j
        exact Prod.ext (map_smul ..) (by ext; simp) }
  have hP : Injective P := by
    intro a b hab
    refine Prod.ext (hp _ _ fun j => congrArg Prod.fst (congrFun hab j)) ?_
    ext u
    exact hp _ _ fun j => congrArg (fun z : ℝ × (E →L[ℝ] ℝ) => z.2 u) (congrFun hab j)
  obtain ⟨L,hL⟩ := P.exists_leftInverse_of_injective (LinearMap.ker_eq_bot_of_injective hP)
  have hLP (w) : L (P w) = w := LinearMap.congr_fun hL w
  choose G hc ht using h
  have hu : TendstoUniformly (fun i x => P (v i x)) (fun x j => G j x) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hall := (Filter.eventually_all (p := fun j (i : ℕ) => ∀ x,
      dist (G j x) (P (v i x) j) < ε)).mpr (fun j => Metric.tendstoUniformly_iff.mp (ht j) ε hε)
    filter_upwards [hall] with i hi x
    exact (dist_pi_lt_iff hε).mpr (fun j => hi j x)
  refine ⟨fun x => L (fun j => G j x),L.toContinuousLinearMap.continuous.comp (continuous_pi hc),?_⟩
  simpa only [comp_def,LinearMap.coe_toContinuousLinearMap',hLP] using
    L.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformly hu

end DifferentialGeometry.FourManifold
