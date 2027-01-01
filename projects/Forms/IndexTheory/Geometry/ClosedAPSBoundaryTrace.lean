import IndexTheory.Geometry.CollarAPSTrace

/-! # Spectral boundary values on the closed APS graphs -/
noncomputable section
open Set Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory.Collar

private theorem functional_fst_eq_zero_on_closure
    {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ ((X →ᵇ V) × (X →ᵇ V))) (b : (X →ᵇ V) →L[ℝ] ℝ)
    (hb : ∀ p ∈ S, b p.1 = 0) {p : (X →ᵇ V) × (X →ᵇ V)}
    (hp : p ∈ S.topologicalClosure) : b p.1 = 0 := by
  exact closure_minimal hb (isClosed_eq (b.continuous.comp continuous_fst) continuous_const) hp

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data E M)
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)
  (hsource : ∀ y, (y, 0) ∈ c.source) (K : Set M) [CompactSpace K]
  (hboundary : ∀ y, c (y, 0) ∈ K)
  (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y, 0) = 1)
local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3

include hχ1 in
/-- Nonnegative spectral boundary values vanish throughout the closed positive APS graph. -/
theorem boundaryMode_eq_zero_of_mem_apsPlusCoreClosure
    {ξ : FormsY} {lam : ℝ} (hξ : IsBEigen h oY ξ lam) (hlam : 0 ≤ lam)
    {p : (K →ᵇ Whitney.FormFibre4 WM.n) × (K →ᵇ Whitney.FormFibre4 WM.n)}
    (hp : p ∈ (apsPlusCore WM K g o h oY c χ hχ).topologicalClosure) :
    boundaryMode WY WM h c hsource K hboundary ξ p.1 = 0 := by
  exact functional_fst_eq_zero_on_closure _ _
    (fun _ hq => boundaryMode_apsPlusCore WY WM h c hsource K hboundary
      g o oY χ hχ hχ1 hξ hlam hq) hp

include hχ1 in
/-- Negative spectral boundary values vanish throughout the closed adjoint APS graph. -/
theorem boundaryMode_eq_zero_of_mem_apsMinusCoreClosure
    {ξ : FormsY} {lam : ℝ} (hξ : IsBEigen h oY ξ lam) (hlam : lam < 0)
    {p : (K →ᵇ Whitney.FormFibre4 WM.n) × (K →ᵇ Whitney.FormFibre4 WM.n)}
    (hp : p ∈ (apsMinusCore WM K g o h oY c χ hχ).topologicalClosure) :
    boundaryMode WY WM h c hsource K hboundary ξ p.1 = 0 := by
  exact functional_fst_eq_zero_on_closure _ _
    (fun _ hq => boundaryMode_apsMinusCore WY WM h c hsource K hboundary
      g o oY χ hχ hχ1 hξ hlam hq) hp

end IndexTheory.Collar
end
