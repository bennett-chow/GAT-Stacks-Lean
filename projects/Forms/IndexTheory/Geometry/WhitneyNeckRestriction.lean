import IndexTheory.Geometry.WhitneyMapCoord

/-! # Restricting arbitrary Whitney covectors along a neck slice -/
noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace IndexTheory.Whitney
variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace EY Y] [IsManifold 𝓘(ℝ, EY) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (WY : Data EY Y) (WM : Data EM M) (c : Y × ℝ → M)

omit [IsManifold 𝓘(ℝ, EY) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- Tangential extraction followed by physical restriction is pullback of the original
physical covector by the slice derivative, even for a Whitney covector outside the physical image. -/
theorem restrict_neckSpace {S : Set (Y × ℝ)} (hS : IsOpen S)
    (hc : ContMDiffOn (𝓘(ℝ, EY).prod 𝓘(ℝ)) 𝓘(ℝ, EM) ∞ c S)
    {p : Y × ℝ} (hp : p ∈ S) {k : ℕ}
    (β : EuclideanSpace ℝ (Fin WM.n) [⋀^Fin k]→L[ℝ] ℝ) :
    WY.ρ k p.1 (β.compContinuousLinearMap (neckSpace WY WM c p)) =
      ((WM.ρ k (c p) β).compContinuousLinearMap
        (mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ)) 𝓘(ℝ, EM) c p)).compContinuousLinearMap
        (ContinuousLinearMap.inl ℝ EY ℝ) := by
  ext v
  change β (fun i => neckSpace WY WM c p (WY.J p.1 (v i))) =
    β (fun i => WM.J (c p) (mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ)) 𝓘(ℝ, EM) c p (v i,0)))
  congr 1
  funext i
  rw [neckSpace, ContinuousLinearMap.comp_apply, neckDeriv_eq WY WM c hS hc hp]
  change WM.J (c p) (mfderiv (𝓘(ℝ, EY).prod 𝓘(ℝ)) 𝓘(ℝ, EM) c p
    (WY.P p.1 (WY.J p.1 (v i)),0)) = _
  rw [WY.P_J_apply]

end IndexTheory.Whitney
end
