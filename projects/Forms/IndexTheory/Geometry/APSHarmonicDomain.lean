import IndexTheory.Geometry.CollarAPSCore
import IndexTheory.Geometry.CollarPullDirac

/-! # Squared APS domain membership for harmonic boundary data -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (o : ManifoldOrientation 𝓘(ℝ,E) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ,E) (Y × ℝ) M ∞)
  (χ : C^∞⟮((𝓡 3).prod 𝓘(ℝ)),Y × ℝ;𝓘(ℝ),ℝ⟯) (hχ : tsupport χ ⊆ c.source)
local notation "FormsM" => DifferentialForm 𝓘(ℝ,E) M 0 × DifferentialForm 𝓘(ℝ,E) M 1 ×
  DifferentialForm 𝓘(ℝ,E) M 2 × DifferentialForm 𝓘(ℝ,E) M 3 × DifferentialForm 𝓘(ℝ,E) M 4
local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3

/-- For a tuple whose Dirac derivative vanishes at the actual boundary, the squared APS domain
condition is exactly its spectral value condition. The normal derivative condition is derived. -/
theorem mem_apsSquaredDomain_of_dirac_boundary_zero
    {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    {U : Set (Y × ℝ)} (hU : IsOpen U) (hboundary : ∀ y, (y,0) ∈ U)
    (hχU : ∀ p ∈ U, χ p = 1)
    (Λ : Set ℝ) (Φ : FormsM)
    (hD : TupleVanishesOn ((signatureComplex4 g o).dirac Φ) (range (fun y : Y => c (y,0))))
    (hvalue : ∀ ξ : FormsY, ∀ lam, IsBEigen h oY ξ lam → lam ∈ Λ →
      pair4 h (slices4 0 (collarPullT c χ hχ Φ)) ξ = 0) :
    Φ ∈ apsSquaredDomain h oY c χ hχ Λ := by
  have hUS : U ⊆ c.source := by
    intro p hp
    apply hχ
    apply subset_tsupport χ
    change χ p ≠ 0
    rw [hχU p hp]
    exact one_ne_zero
  have hz : TupleVanishesOn
      ((signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac
        (collarPullT c χ hχ Φ)) {p | p.2 = 0} := by
    intro p hp
    have hp0 : p = (p.1,0) := Prod.ext rfl hp
    have hpU : p ∈ U := hp0.symm ▸ hboundary p.1
    have hpSrc := hUS hpU
    have hvan := hD (c p) ⟨p.1,congrArg c hp0.symm⟩
    have hpull {k : ℕ} (a : DifferentialForm 𝓘(ℝ,E) M k) (ha : a (c p) = 0) :
        collarPull c χ hχ a p = 0 := by
      rw [collarPull_apply_of_mem c χ hχ a hpSrc,ha]
      change χ p • (0 : (EuclideanSpace ℝ (Fin 3) × ℝ) [⋀^Fin k]→L[ℝ] ℝ) = 0
      exact smul_zero _
    have he := dirac_collarPullT_apply (hχ := hχ) hc hχV hU hUS hχU Φ hpU p rfl
    have h0 := hpull _ hvan.1
    have h1 := hpull _ hvan.2.1
    have h2 := hpull _ hvan.2.2.1
    have h3 := hpull _ hvan.2.2.2.1
    have h4 := hpull _ hvan.2.2.2.2
    simpa only [Prod.fst_sub,Prod.snd_sub,DifferentialForm.sub_apply,collarPullT,
      h0,h1,h2,h3,h4,sub_zero,smul_zero,add_zero] using he
  have hn := (slices4_normals4_eq_zero_of_vanishes hz).2
  apply (mem_apsSquaredDomain h oY c χ hχ Λ Φ).mpr
  intro ξ lam hξ
  refine ⟨hvalue ξ lam hξ,fun _ => ?_⟩
  rw [hn]
  simp only [pair4,Prod.fst_zero,Prod.snd_zero,metricFormL2Inner_zero_right,add_zero]

end IndexTheory.Collar
end
