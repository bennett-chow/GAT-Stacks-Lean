import IndexTheory.Geometry.CollarLiftedModeLimit
import IndexTheory.Geometry.ClosedAPSBoundaryTrace

/-! # APS boundary conditions of the actual lifted interior solutions -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory
open Collar SpectralEta
variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]
  {ĝ : SmoothRiemannianMetric (𝓡 4) U} {oU : ManifoldOrientation (𝓡 4) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric (𝓡 4) N} {o : ManifoldOrientation (𝓡 4) N 4}
  (S : IsoElongation C g o)
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (WM : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (φ : N → M) (hφ : ContMDiff (𝓡 4) (𝓡 4) ∞ φ)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
local notation "FormsN" => DifferentialForm (𝓡 4) N 0 × DifferentialForm (𝓡 4) N 1 ×
  DifferentialForm (𝓡 4) N 2 × DifferentialForm (𝓡 4) N 3 × DifferentialForm (𝓡 4) N 4
local notation "FormsY" => DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 ×
  DifferentialForm (𝓡 3) Y 2 × DifferentialForm (𝓡 3) Y 3


variable (gM : SmoothRiemannianMetric (𝓡 4) M) (oM : ManifoldOrientation (𝓡 4) M 4)
  (χ : C^∞⟮((𝓡 3).prod 𝓘(ℝ)), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y,0) = 1)

include WY hφ hχ1 in
/-- A lifted reconstruction from the negative closed APS graph has the actual negative APS
boundary condition on the same neck. -/
theorem IsoElongation.apsMinus_of_mem_apsMinusCoreClosure
    {K : Set M} [CompactSpace K] (u : M → Whitney.FormFibre4 WM.n) (hu : ContinuousOn u K)
    (v : K →ᵇ Whitney.FormFibre4 WM.n) (huv : ∀ x : K, u x = v x)
    (hcsrc : ∀ y t, t ∈ Icc (-S.ε / 2) 0 → (y,t) ∈ c.source)
    (hcK : ∀ y t, t ∈ Icc (-S.ε / 2) 0 → c (y,t) ∈ K)
    (hd : ∀ q ∈ univ ×ˢ Ioo (-S.ε) 0, φ (S.c q) = c q)
    (Φ : FormsN)
    (hΦ : ∀ q ∈ univ ×ˢ Ioo (-S.ε) 0,
      let L := mfderiv (𝓡 4) (𝓡 4) φ (S.c q)
      Φ.1 (S.c q) = (WM.ρ 0 (c q) (Whitney.FormFibre4.pr₀ (u (c q)))).compContinuousLinearMap L ∧
      Φ.2.1 (S.c q) = (WM.ρ 1 (c q) (Whitney.FormFibre4.pr₁ (u (c q)))).compContinuousLinearMap L ∧
      Φ.2.2.1 (S.c q) = (WM.ρ 2 (c q) (Whitney.FormFibre4.pr₂ (u (c q)))).compContinuousLinearMap L ∧
      Φ.2.2.2.1 (S.c q) = (WM.ρ 3 (c q) (Whitney.FormFibre4.pr₃ (u (c q)))).compContinuousLinearMap L)
    (hp : (v,0) ∈ (apsMinusCore WM K gM oM h oY c χ hχ).topologicalClosure) :
    S.APSMinus Φ := by
  intro i hi
  have hh := S.tendsto_neckModes_boundaryMode_of_lift WY WM φ hφ c u hu v huv hcsrc hcK hd Φ hΦ i
  have hzE := boundaryMode_eq_zero_of_mem_apsMinusCoreClosure WY WM gM oM h oY c
    (fun y => hcsrc y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) K
    (fun y => hcK y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) χ hχ hχ1
    (isBEigen_evenModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) hi hp
  have hzO := boundaryMode_eq_zero_of_mem_apsMinusCoreClosure WY WM gM oM h oY c
    (fun y => hcsrc y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) K
    (fun y => hcK y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) χ hχ hχ1
    (isBEigen_oddModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) hi hp
  rw [hzE,hzO] at hh
  exact hh

include WY hφ hχ1 in
/-- A lifted reconstruction from the positive closed APS graph has vanishing nonnegative
boundary modes, retaining the zero-mode exclusion. -/
theorem IsoElongation.tendsto_zero_nonnegativeModes_of_mem_apsPlusCoreClosure
    {K : Set M} [CompactSpace K] (u : M → Whitney.FormFibre4 WM.n) (hu : ContinuousOn u K)
    (v : K →ᵇ Whitney.FormFibre4 WM.n) (huv : ∀ x : K, u x = v x)
    (hcsrc : ∀ y t, t ∈ Icc (-S.ε / 2) 0 → (y,t) ∈ c.source)
    (hcK : ∀ y t, t ∈ Icc (-S.ε / 2) 0 → c (y,t) ∈ K)
    (hd : ∀ q ∈ univ ×ˢ Ioo (-S.ε) 0, φ (S.c q) = c q)
    (Φ : FormsN)
    (hΦ : ∀ q ∈ univ ×ˢ Ioo (-S.ε) 0,
      let L := mfderiv (𝓡 4) (𝓡 4) φ (S.c q)
      Φ.1 (S.c q) = (WM.ρ 0 (c q) (Whitney.FormFibre4.pr₀ (u (c q)))).compContinuousLinearMap L ∧
      Φ.2.1 (S.c q) = (WM.ρ 1 (c q) (Whitney.FormFibre4.pr₁ (u (c q)))).compContinuousLinearMap L ∧
      Φ.2.2.1 (S.c q) = (WM.ρ 2 (c q) (Whitney.FormFibre4.pr₂ (u (c q)))).compContinuousLinearMap L ∧
      Φ.2.2.2.1 (S.c q) = (WM.ρ 3 (c q) (Whitney.FormFibre4.pr₃ (u (c q)))).compContinuousLinearMap L)
    (hp : (v,0) ∈ (apsPlusCore WM K gM oM h oY c χ hχ).topologicalClosure)
    (i : evenSigIdx h oY) (hi : 0 ≤ evenSigEigenvalue h oY i) :
    Tendsto (S.nE Φ i) (𝓝[<] 0) (𝓝 0) ∧ Tendsto (S.nO Φ i) (𝓝[<] 0) (𝓝 0) := by
  have hh := S.tendsto_neckModes_boundaryMode_of_lift WY WM φ hφ c u hu v huv hcsrc hcK hd Φ hΦ i
  have hzE := boundaryMode_eq_zero_of_mem_apsPlusCoreClosure WY WM gM oM h oY c
    (fun y => hcsrc y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) K
    (fun y => hcK y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) χ hχ hχ1
    (isBEigen_evenModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) hi hp
  have hzO := boundaryMode_eq_zero_of_mem_apsPlusCoreClosure WY WM gM oM h oY c
    (fun y => hcsrc y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) K
    (fun y => hcK y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) χ hχ hχ1
    (isBEigen_oddModeTuple h oY ((evenSigEigenvalue_spec h oY).2.1 i)) hi hp
  rw [hzE,hzO] at hh
  exact hh

end IndexTheory
end
