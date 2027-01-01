import Continuation.SignatureDeRhamProduct.Cutoff
import Continuation.SignatureDeRhamProduct.Correction

/-! The actual cochain homotopy between integrating the wedge and taking the cup. -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

local notation "dForm" => DifferentialForm.exteriorDerivative

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]


variable [IsManifold I ∞ M]


/-! ### The cochain homotopy on the manifold -/

/-- The wedge product of forms, reindexed to degree `n = p + q`. -/
def wedgeForm {n p q : ℕ} (h : p + q = n) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) : DifferentialForm I M n :=
  h ▸ DifferentialForm.wedge α β

theorem wedgeForm_rfl {p q : ℕ} (α : DifferentialForm I M p) (β : DifferentialForm I M q) :
    wedgeForm rfl α β = DifferentialForm.wedge α β :=
  ContMDiffSection.ext fun _ => by
    ext v
    rfl

private theorem wedge_comp_map {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p q : ℕ} (A : V [⋀^Fin p]→L[ℝ] ℝ)
    (B : V [⋀^Fin q]→L[ℝ] ℝ) (L : W →L[ℝ] V) :
    (A ∧[ℝ] B).compContinuousLinearMap L =
      (A.compContinuousLinearMap L ∧[ℝ] B.compContinuousLinearMap L) := by
  simp only [ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge,
    ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap]

theorem pullbackModel_wedgeForm {m n p q : ℕ} (h : p + q = n) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) (σ : (Fin m → ℝ) → M) :
    pullbackModel (wedgeForm h α β) σ = wedgeTo h (pullbackModel α σ) (pullbackModel β σ) := by
  subst n
  funext y
  simp only [wedgeForm, pullbackModel, wedgeTo, DifferentialForm.wedge_apply,
    domDomCongr_finCongr_rfl]
  exact wedge_comp_map (V := E) (W := Fin m → ℝ) (α (σ y)) (β (σ y))
    (mfderiv 𝓘(ℝ, Fin m → ℝ) I σ y)

theorem integralSimplex_wedgeForm {n p q : ℕ} (h : p + q = n) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) (σ : SmoothSimplex I M n) :
    integralSimplex (wedgeForm h α β) σ = Fop n p q h (pbCut α σ) (pbCut β σ) := by
  unfold integralSimplex
  rw [pullbackModel_wedgeForm]
  exact integralStd_congr (wedgeTo_eqOn h (pbCut_eqOn α σ).symm (pbCut_eqOn β σ).symm)

theorem cupTo_deRhamCochainMap {n p q : ℕ} (h : p + q = n) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) (σ : SmoothSimplex I M n) :
    cupTo n h (deRhamCochainMap p α) (deRhamCochainMap q β) σ =
      Gop n p q (pbCut α σ) (pbCut β σ) := by
  rw [cupTo_apply, deRhamCochainMap_apply, deRhamCochainMap_apply, integralSimplex_eq_pbCut,
    integralSimplex_eq_pbCut]
  have e1 : Set.EqOn (pbCut α (σ.sub 0 p (by omega))) (pb (vertexShift 0) (pbCut α σ))
      (stdSimplexAff p) :=
    pbCut_comp_eqOn α σ (contDiff_vertexShift 0) (vertexShift_mapsTo 0 (by omega))
  have e2 : Set.EqOn (pbCut β (σ.sub p q (by omega))) (pb (vertexShift p) (pbCut β σ))
      (stdSimplexAff q) :=
    pbCut_comp_eqOn β σ (contDiff_vertexShift p) (vertexShift_mapsTo p (by omega))
  unfold Gop
  rw [integralStd_congr e1, integralStd_congr e2]

/-- The cochain homotopy `H(α, β)` on the manifold: on an `N`-simplex `σ`, the universal
homotopy `hfam N` applied to the cut-off pullbacks of `α` and `β` along `σ`. -/
def homotopyCochain (N p q : ℕ) (h : p + q = N + 1) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) : SmoothCochain I M N :=
  fun σ => hfam N p q h (pbCut α σ) (pbCut β σ)

theorem homotopyCochain_zero_left (N p q : ℕ) (h : p + q = N + 1)
    (β : DifferentialForm I M q) : homotopyCochain N p q h 0 β = 0 := by
  funext σ
  simp only [homotopyCochain, pbCut_zero, Pi.zero_apply]
  exact (hfam_spec N).1.zero_left h (contDiff_pbCut β σ)

theorem homotopyCochain_zero_right (N p q : ℕ) (h : p + q = N + 1)
    (α : DifferentialForm I M p) : homotopyCochain N p q h α 0 = 0 := by
  funext σ
  simp only [homotopyCochain, pbCut_zero, Pi.zero_apply]
  have e := (hfam_spec N).1.add_right p q h (pbCut α σ) 0 0 (contDiff_pbCut α σ)
    contDiff_const contDiff_const
  rw [add_zero] at e
  linarith

/-- The cup product of integrals as the model functional `φ = F - G`. -/
theorem deRhamCochainMap_wedgeForm_sub_cupTo {n p q : ℕ} (h : p + q = n)
    (α : DifferentialForm I M p) (β : DifferentialForm I M q) (σ : SmoothSimplex I M n) :
    deRhamCochainMap n (wedgeForm h α β) σ -
        cupTo n h (deRhamCochainMap p α) (deRhamCochainMap q β) σ =
      phi n p q h (pbCut α σ) (pbCut β σ) := by
  rw [deRhamCochainMap_apply, integralSimplex_wedgeForm, cupTo_deRhamCochainMap]
  rfl

variable [BoundarylessManifold I M]

/-- The `D`-part of the homotopy formula on the manifold. -/
theorem Dc_hfam_pbCut {n p q : ℕ} (h : p + q = n) (α : DifferentialForm I M p)
    (β : DifferentialForm I M q) (σ : SmoothSimplex I M n) :
    Dc (hfam n) p q h (pbCut α σ) (pbCut β σ) =
      homotopyCochain n (p + 1) q (by omega) (dForm α) β σ +
        (-1 : ℝ) ^ p * homotopyCochain n p (q + 1) (by omega) α (dForm β) σ := by
  simp only [Dc, homotopyCochain]
  rw [(hfam_spec n).1.congr (p + 1) q _ _ (pbCut (dForm α) σ) _ (pbCut β σ)
      (pbCut_extDeriv_eqOn α σ).symm (fun _ _ => rfl),
    (hfam_spec n).1.congr p (q + 1) _ _ (pbCut α σ) _ (pbCut (dForm β) σ)
      (fun _ _ => rfl) (pbCut_extDeriv_eqOn β σ).symm]

/-- **Homotopy formula** (degree `0`): `I(α ∧ β) - I(α) ∪ I(β) = H(dα, β) + (-1)^p H(α, dβ)`. -/
theorem deRhamCochainMap_wedgeForm_sub_cupTo_zero {p q : ℕ} (h : p + q = 0)
    (α : DifferentialForm I M p) (β : DifferentialForm I M q) :
    deRhamCochainMap 0 (wedgeForm h α β) - cupTo 0 h (deRhamCochainMap p α) (deRhamCochainMap q β) =
      homotopyCochain 0 (p + 1) q (by omega) (dForm α) β +
        (-1 : ℝ) ^ p • homotopyCochain 0 p (q + 1) (by omega) α (dForm β) := by
  funext σ
  rw [Pi.sub_apply, deRhamCochainMap_wedgeForm_sub_cupTo,
    (hfam_spec 0).2 p q h _ _ (contDiff_pbCut α σ) (contDiff_pbCut β σ), Dc_hfam_pbCut]
  simp [prevFam]

/-- **Homotopy formula** (positive degree):
`I(α ∧ β) - I(α) ∪ I(β) = δ H(α, β) + H(dα, β) + (-1)^p H(α, dβ)`. -/
theorem deRhamCochainMap_wedgeForm_sub_cupTo_succ {N p q : ℕ} (h : p + q = N + 1)
    (α : DifferentialForm I M p) (β : DifferentialForm I M q) :
    deRhamCochainMap (N + 1) (wedgeForm h α β) -
        cupTo (N + 1) h (deRhamCochainMap p α) (deRhamCochainMap q β) =
      smoothCoboundary N (homotopyCochain N p q h α β) +
        homotopyCochain (N + 1) (p + 1) q (by omega) (dForm α) β +
        (-1 : ℝ) ^ p • homotopyCochain (N + 1) p (q + 1) (by omega) α (dForm β) := by
  funext σ
  have hs : prevFam (N + 1) p q h (pbCut α σ) (pbCut β σ) =
      smoothCoboundary N (homotopyCochain N p q h α β) σ := by
    rw [smoothCoboundary_apply]
    change (∑ i : Fin (N + 2), (-1 : ℝ) ^ (i : ℕ) *
      hfam N p q h (pb (faceMap i) (pbCut α σ)) (pb (faceMap i) (pbCut β σ))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hfam_spec N).1.congr p q h _ (pbCut α (σ.face i)) _ (pbCut β (σ.face i))
      (pbCut_face_eqOn α σ i).symm (pbCut_face_eqOn β σ i).symm]
    rfl
  rw [Pi.sub_apply, deRhamCochainMap_wedgeForm_sub_cupTo,
    (hfam_spec (N + 1)).2 p q h _ _ (contDiff_pbCut α σ) (contDiff_pbCut β σ), Dc_hfam_pbCut, hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Manifold

end IndexTheory.DeRham
