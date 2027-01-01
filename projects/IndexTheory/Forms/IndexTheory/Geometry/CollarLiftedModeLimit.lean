import IndexTheory.Geometry.CollarSliceNaturality
import IndexTheory.Hodge.CollarGluingMinus

/-! # Boundary limits of the actual elongated collar coefficients -/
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

private theorem pair4_evenMode (A : FormsY) (i : evenSigIdx h oY) :
    pair4 h A (evenModeTuple (evenSigForm h oY i)) =
      inner ℝ (evenFormToL2 h (A.1,A.2.2.1)) (evenSigBasis h oY i) := by
  rw [← (evenSigEigenvalue_spec h oY).1 i]
  simp only [pair4, evenModeTuple, metricFormL2Inner_zero_right, add_zero,
    inner_evenFormToL2]

private theorem pair4_oddMode (A : FormsY) (i : evenSigIdx h oY) :
    pair4 h A (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) =
      inner ℝ (evenFormToL2 h ((evenOddStar h oY).symm (A.2.1,A.2.2.2)))
        (evenSigBasis h oY i) := by
  rw [← (evenSigEigenvalue_spec h oY).1 i]
  simp only [pair4, oddModeTuple, metricFormL2Inner_zero_right, zero_add, add_zero,
    inner_evenFormToL2]
  simpa only [LinearEquiv.apply_symm_apply] using
    metricFormL2Inner_evenOddStar h oY ((evenOddStar h oY).symm (A.2.1,A.2.2.2))
      (evenSigForm h oY i)

include hφ in
omit [IsManifold (𝓡 4) ∞ M] in
/-- Both actual neck coefficients converge to the boundary functionals of the same continuous
Whitney section, when the neck and the form are lifted through the given smooth map. -/
theorem IsoElongation.tendsto_neckModes_boundaryMode_of_lift
    {K : Set M} (u : M → Whitney.FormFibre4 WM.n) (hu : ContinuousOn u K)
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
    (i : evenSigIdx h oY) :
    Tendsto (S.nE Φ i) (𝓝[<] 0)
      (𝓝 (boundaryMode WY WM h c (fun y => hcsrc y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) K
        (fun y => hcK y 0 ⟨by linarith [S.ε_pos],le_rfl⟩)
        (evenModeTuple (evenSigForm h oY i)) v)) ∧
    Tendsto (S.nO Φ i) (𝓝[<] 0)
      (𝓝 (boundaryMode WY WM h c (fun y => hcsrc y 0 ⟨by linarith [S.ε_pos],le_rfl⟩) K
        (fun y => hcK y 0 ⟨by linarith [S.ε_pos],le_rfl⟩)
        (oddModeTuple (evenOddStar h oY (evenSigForm h oY i))) v)) := by
  have he (t : ℝ) (ht : t ∈ Ioo (-S.ε / 2) 0) (ξ : FormsY) :=
    whitneySliceMode_eq_pair4_of_lift WY WM φ hφ c S.c h
      (isOpen_univ.prod isOpen_Ioo) hd (neckCut S.ε (-t/2))
      (S.tsupport_cut_src (by linarith [ht.2] : 0 < -t/2)) ξ u Φ t
      (fun y => ⟨mem_univ y,by constructor <;> linarith [S.ε_pos,ht.1,ht.2]⟩)
      (fun y => hcsrc y t ⟨ht.1.le,ht.2.le⟩)
      (fun y => S.src ⟨mem_univ y,by constructor <;> linarith [S.ε_pos,ht.1,ht.2]⟩)
      (fun y => by rw [neckCut_apply,neckCutProfile_eq_one S.ε_pos
        (by linarith [ht.2] : 0 < -t/2) (by linarith [S.ε_pos,ht.1,ht.2]) (by linarith [ht.2])])
      (fun y => hΦ (y,t) ⟨mem_univ y,by constructor <;> linarith [S.ε_pos,ht.1,ht.2]⟩)
  have hlim (ξ : FormsY) := tendsto_whitneySliceMode_boundaryMode WY WM h c ξ hu v huv
    (by linarith [S.ε_pos] : -S.ε / 2 < 0) hcsrc hcK
  constructor
  · apply (hlim (evenModeTuple (evenSigForm h oY i))).congr'
    filter_upwards [Ioo_mem_nhdsLT (by linarith [S.ε_pos] : -S.ε / 2 < 0)] with t ht
    rw [he t ht, pair4_evenMode, real_inner_comm]
    simp only [IsoElongation.nE, dite_eq_left ht.2, neckEvenSlices, slices4, collarPullT]
  · apply (hlim (oddModeTuple (evenOddStar h oY (evenSigForm h oY i)))).congr'
    filter_upwards [Ioo_mem_nhdsLT (by linarith [S.ε_pos] : -S.ε / 2 < 0)] with t ht
    rw [he t ht, pair4_oddMode, real_inner_comm]
    simp only [IsoElongation.nO, dite_eq_left ht.2, neckOddSlices, slices4, collarPullT]

end IndexTheory
end
