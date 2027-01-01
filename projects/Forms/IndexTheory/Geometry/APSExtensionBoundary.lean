import IndexTheory.Geometry.CollarLiftedModeLimit
import IndexTheory.Geometry.CollarSpectralCut
import IndexTheory.Geometry.SignatureTuplePullback

/-! # Spectral boundary values of smooth ambient extensions -/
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

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

include WY WM hφ in
/-- The forbidden left limits of a pulled-back smooth tuple give the actual boundary spectral
cut on its ambient extension, for any specified set of forbidden eigenvalues. -/
theorem IsoElongation.pair4_eq_zero_of_lifted_modes
    {K : Set M} [CompactSpace K]
    (hcsrc : ∀ y t, t ∈ Icc (-S.ε / 2) 0 → (y,t) ∈ c.source)
    (hcK : ∀ y t, t ∈ Icc (-S.ε / 2) 0 → c (y,t) ∈ K)
    (hd : ∀ q ∈ univ ×ˢ Ioo (-S.ε) 0, φ (S.c q) = c q)
    (χ : C^∞⟮((𝓡 3).prod 𝓘(ℝ)), Y × ℝ; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y,0) = 1)
    (Λ : Set ℝ) (γ : FormsM)
    (hmode : ∀ i, evenSigEigenvalue h oY i ∈ Λ →
      Tendsto (S.nE (pullbackT φ hφ γ) i) (𝓝[<] 0) (𝓝 0) ∧
      Tendsto (S.nO (pullbackT φ hφ γ) i) (𝓝[<] 0) (𝓝 0))
    {ξ : FormsY} {lam : ℝ} (hξ : IsBEigen h oY ξ lam) (hlam : lam ∈ Λ) :
    pair4 h (slices4 0 (collarPullT c χ hχ γ)) ξ = 0 := by
  let u := formVec4 WM γ
  have hu : Continuous u :=
    (WM.continuous_formVec 0 γ.1).prodMk ((WM.continuous_formVec 1 γ.2.1).prodMk
      ((WM.continuous_formVec 2 γ.2.2.1).prodMk ((WM.continuous_formVec 3 γ.2.2.2.1).prodMk
        (WM.continuous_formVec 4 γ.2.2.2.2))))
  have hval (q : Y × ℝ) (hq : q ∈ univ ×ˢ Ioo (-S.ε) 0) :
      let L := mfderiv (𝓡 4) (𝓡 4) φ (S.c q)
      (pullbackT φ hφ γ).1 (S.c q) =
        (WM.ρ 0 (c q) (Whitney.FormFibre4.pr₀ (u (c q)))).compContinuousLinearMap L ∧
      (pullbackT φ hφ γ).2.1 (S.c q) =
        (WM.ρ 1 (c q) (Whitney.FormFibre4.pr₁ (u (c q)))).compContinuousLinearMap L ∧
      (pullbackT φ hφ γ).2.2.1 (S.c q) =
        (WM.ρ 2 (c q) (Whitney.FormFibre4.pr₂ (u (c q)))).compContinuousLinearMap L ∧
      (pullbackT φ hφ γ).2.2.2.1 (S.c q) =
        (WM.ρ 3 (c q) (Whitney.FormFibre4.pr₃ (u (c q)))).compContinuousLinearMap L := by
    change (γ.1 (φ (S.c q))).compContinuousLinearMap _ =
      (WM.ρ 0 (c q) (WM.ι 0 (c q) (γ.1 (c q)))).compContinuousLinearMap _ ∧
      (γ.2.1 (φ (S.c q))).compContinuousLinearMap _ =
      (WM.ρ 1 (c q) (WM.ι 1 (c q) (γ.2.1 (c q)))).compContinuousLinearMap _ ∧
      (γ.2.2.1 (φ (S.c q))).compContinuousLinearMap _ =
      (WM.ρ 2 (c q) (WM.ι 2 (c q) (γ.2.2.1 (c q)))).compContinuousLinearMap _ ∧
      (γ.2.2.2.1 (φ (S.c q))).compContinuousLinearMap _ =
      (WM.ρ 3 (c q) (WM.ι 3 (c q) (γ.2.2.2.1 (c q)))).compContinuousLinearMap _
    have hcomp (k : ℕ) (a : DifferentialForm (𝓡 4) M k) :
        (a (φ (S.c q))).compContinuousLinearMap (mfderiv (𝓡 4) (𝓡 4) φ (S.c q)) =
        (WM.ρ k (c q) (WM.ι k (c q) (a (c q)))).compContinuousLinearMap
          (mfderiv (𝓡 4) (𝓡 4) φ (S.c q)) := by
      apply congrArg (fun b : EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ =>
        b.compContinuousLinearMap (mfderiv (𝓡 4) (𝓡 4) φ (S.c q)))
      let af : M → EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ := fun z => a z
      have ha : af (φ (S.c q)) = af (c q) := congrArg af (hd q hq)
      exact ha.trans (WM.ρ_ι k (c q) (a (c q))).symm
    exact ⟨hcomp 0 γ.1,hcomp 1 γ.2.1,hcomp 2 γ.2.2.1,hcomp 3 γ.2.2.2.1⟩
  apply pair4_eq_zero_of_eigenbasis_cut h oY Λ _ ?_ hξ hlam
  intro i hi
  have hlim := S.tendsto_neckModes_boundaryMode_of_lift WY WM φ hφ c
    u hu.continuousOn (WM.formRestriction4 K γ) (fun _ => rfl) hcsrc hcK hd
    (pullbackT φ hφ γ) hval i
  have hzE := tendsto_nhds_unique hlim.1 (hmode i hi).1
  have hzO := tendsto_nhds_unique hlim.2 (hmode i hi).2
  rw [boundaryMode_formRestriction4 WY WM h c _ K _ χ hχ hχ1] at hzE hzO
  let A := slices4 0 (collarPullT c χ hχ γ)
  have he : pair4 h A (evenModeTuple (evenSigForm h oY i)) =
      inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (A.1,A.2.2.1)) := by
    rw [← (evenSigEigenvalue_spec h oY).1 i,real_inner_comm]
    simp only [inner_evenFormToL2,pair4,evenModeTuple,metricFormL2Inner_zero_right,add_zero]
  have ho : pair4 h A (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) =
      inner ℝ (evenSigBasis h oY i)
        (evenFormToL2 h ((evenOddStar h oY).symm (A.2.1,A.2.2.2))) := by
    rw [← (evenSigEigenvalue_spec h oY).1 i,real_inner_comm]
    simp only [inner_evenFormToL2,pair4,oddModeTuple,metricFormL2Inner_zero_right,
      zero_add,add_zero]
    simpa only [LinearEquiv.apply_symm_apply] using
      metricFormL2Inner_evenOddStar h oY ((evenOddStar h oY).symm (A.2.1,A.2.2.2))
        (evenSigForm h oY i)
  exact ⟨he.symm.trans hzE,ho.symm.trans hzO⟩

end IndexTheory
end
