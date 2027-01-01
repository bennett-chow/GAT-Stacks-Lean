import IndexTheory.Geometry.CollarLiftedModeLimit
import IndexTheory.Geometry.ClosedAPSBoundaryTrace
import IndexTheory.Geometry.CollarAdjointProfile

/-! # Reversed spectral boundary conditions of the positive closed APS graph -/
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
  {C : CylindricalEnd U Y ĝ oU h oY.opposite}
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


omit [T2Space Y] [CompactSpace Y] in
private theorem isBEigen_of_opposite (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) {ξ : FormsY} {lam : ℝ}
    (hξ : IsBEigen h oY.opposite ξ lam) : IsBEigen h oY ξ (-lam) := by
  constructor
  · have he := congrArg Neg.neg hξ.1
    simpa only [evenSignatureOperator3_opposite,LinearMap.neg_apply,neg_neg,← neg_smul] using he
  · have he := congrArg Neg.neg hξ.2
    simpa only [oddSignatureOperator3_opposite,neg_neg,← neg_smul] using he

include WY hφ hχ1 in
/-- With reversed boundary orientation, the positive closed APS graph kills all nonpositive
neck modes, including the zero eigenspace. -/
theorem IsoElongation.tendsto_zero_nonpositiveModes_of_plusCoreClosure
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
    (i : evenSigIdx h oY.opposite) (hi : evenSigEigenvalue h oY.opposite i ≤ 0) :
    Tendsto (S.nE Φ i) (𝓝[<] 0) (𝓝 0) ∧ Tendsto (S.nO Φ i) (𝓝[<] 0) (𝓝 0) := by
  have hh := S.tendsto_neckModes_boundaryMode_of_lift WY WM φ hφ c u hu v huv hcsrc hcK hd Φ hΦ i
  have hzE := boundaryMode_eq_zero_of_mem_apsPlusCoreClosure WY WM gM oM h oY c
    (fun y => hcsrc y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) K
    (fun y => hcK y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) χ hχ hχ1
    (isBEigen_of_opposite h oY (isBEigen_evenModeTuple h oY.opposite
      ((evenSigEigenvalue_spec h oY.opposite).2.1 i))) (by linarith) hp
  have hzO := boundaryMode_eq_zero_of_mem_apsPlusCoreClosure WY WM gM oM h oY c
    (fun y => hcsrc y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) K
    (fun y => hcK y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) χ hχ hχ1
    (isBEigen_of_opposite h oY (isBEigen_oddModeTuple h oY.opposite
      ((evenSigEigenvalue_spec h oY.opposite).2.1 i))) (by linarith) hp
  rw [hzE,hzO] at hh
  exact hh

end IndexTheory
end
