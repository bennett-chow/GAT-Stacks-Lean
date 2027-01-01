import IndexTheory.Geometry.ProductCollarA4Split
import IndexTheory.Geometry.CollarModeColumn
import IndexTheory.Geometry.CollarSliceCoefDecay

/-! # Smooth realization of the canonical Whitney chirality projections -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

private def constTuple (b : Whitney.FormFibre4 W.n) : FormsM :=
  (W.constForm 0 b.1, W.constForm 1 b.2.1, W.constForm 2 b.2.2.1,
    W.constForm 3 b.2.2.2.1, W.constForm 4 b.2.2.2.2)

omit [T2Space M] in
private def valueLinear (x : M) : FormsM →ₗ[ℝ] Whitney.FormFibre4 W.n where
  toFun Φ := formVec4 W Φ x
  map_add' Φ Ψ := by
    simp only [formVec4, Prod.fst_add, Prod.snd_add, DifferentialForm.add_apply]
    rfl
  map_smul' r Φ := by
    simp only [formVec4, Prod.smul_fst, Prod.smul_snd, DifferentialForm.smul_apply]
    rfl

omit [T2Space M] in
private theorem formVec4_constTuple (b : Whitney.FormFibre4 W.n) (x : M) :
    formVec4 W (constTuple W b) x = A4Geom.projFibre W x b := rfl

omit [T2Space M] in
private theorem value_neg {k : ℕ} (w : DifferentialForm (𝓡 4) M k) (x : M) :
    W.formVec k (-w) x = -W.formVec k w x := by
  rw [← neg_one_smul ℝ w]
  unfold Whitney.Data.formVec
  rw [DifferentialForm.smul_apply]
  exact ((W.ι k x).map_smul (-1 : ℝ) (w x)).trans (neg_one_smul ℝ _)

omit [T2Space M] in
private theorem formVec4_tau_constTuple (b : Whitney.FormFibre4 W.n) (x : M) :
    formVec4 W ((signatureComplex4 g o).tau (constTuple W b)) x = W.tauFibre g o x b := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change W.formVec 0 (-metricHodgeStarFourForm g o (W.constForm 4 b.2.2.2.2)) x =
      -(W.formVec 0 (metricHodgeStarFourForm g o (W.constForm 4 b.2.2.2.2)) x)
    exact value_neg W _ x
  · rfl
  · rfl
  · change W.formVec 3 (-metricHodgeStarOneForm g o (W.constForm 1 b.2.1)) x =
      -(W.formVec 3 (metricHodgeStarOneForm g o (W.constForm 1 b.2.1)) x)
    exact value_neg W _ x
  · change W.formVec 4 (-metricHodgeStarZeroForm4 g o (W.constForm 0 b.1)) x =
      -(W.formVec 4 (metricHodgeStarZeroForm4 g o (W.constForm 0 b.1)) x)
    exact value_neg W _ x

omit [T2Space M] in
/-- Every constant Whitney vector has a single smooth positive-chirality realization
of its canonical projected field, simultaneously at all points. -/
theorem exists_formVec4_projPlusW (b : Whitney.FormFibre4 W.n) :
    ∃ Φ : FormsM, Φ ∈ (signatureComplex4 g o).plus ∧
      ∀ x, formVec4 W Φ x = A4Geom.projPlusW W g o x b := by
  let F := constTuple W b
  refine ⟨(1 / 2 : ℝ) • (F + (signatureComplex4 g o).tau F), ?_, ?_⟩
  · rw [StarComplex4.Data.mem_plus, map_smul, map_add, StarComplex4.Data.tau_tau, add_comm]
  · intro x
    change valueLinear W x ((1 / 2 : ℝ) • (F + (signatureComplex4 g o).tau F)) = _
    rw [map_smul, map_add]
    change (1 / 2 : ℝ) • (formVec4 W F x + formVec4 W ((signatureComplex4 g o).tau F) x) = _
    rw [formVec4_constTuple, formVec4_tau_constTuple]
    rfl

omit [T2Space M] in
/-- Every constant Whitney vector has a single smooth negative-chirality realization
of its canonical projected field, simultaneously at all points. -/
theorem exists_formVec4_projMinusW (b : Whitney.FormFibre4 W.n) :
    ∃ Φ : FormsM, Φ ∈ (signatureComplex4 g o).minus ∧
      ∀ x, formVec4 W Φ x = A4Geom.projMinusW W g o x b := by
  let F := constTuple W b
  refine ⟨(1 / 2 : ℝ) • (F - (signatureComplex4 g o).tau F), ?_, ?_⟩
  · rw [StarComplex4.Data.mem_minus, map_smul, map_sub, StarComplex4.Data.tau_tau,
      ← neg_sub, smul_neg]
  · intro x
    change valueLinear W x ((1 / 2 : ℝ) • (F - (signatureComplex4 g o).tau F)) = _
    rw [map_smul, map_sub]
    change (1 / 2 : ℝ) • (formVec4 W F x - formVec4 W ((signatureComplex4 g o).tau F) x) = _
    rw [formVec4_constTuple, formVec4_tau_constTuple]
    rfl
omit [T2Space M] in
private theorem tuple_neg_right (x : M) (F H : FormsM) :
    tupleInnerAt g x F (-H) = -tupleInnerAt g x F H := by
  have hh : ∀ {k : ℕ} (u v : DifferentialForm (𝓡 4) M k),
      metricExteriorInnerAt g x (u x) ((-v) x) = -metricExteriorInnerAt g x (u x) (v x) := by
    intro k u v
    rw [metricExteriorInnerAt_symm, DifferentialForm.neg_apply, metricExteriorInnerAt_smul_left,
      metricExteriorInnerAt_symm]
    ring
  simp only [tupleInnerAt, Prod.fst_neg, Prod.snd_neg, hh]
  ring

omit [T2Space M] in
private theorem tuple_const_pair (x : M) (b : Whitney.FormFibre4 W.n) (H : FormsM) :
    tupleInnerAt g x (constTuple W b) H = fibrePair4 W g H x b := by
  simp only [tupleInnerAt, constTuple, fibrePair4, _root_.add_apply,
    ContinuousLinearMap.comp_apply, Whitney.Data.formCovec_apply]
  change metricExteriorInnerAt g x (W.ρ 0 x b.1) (H.1 x) +
    metricExteriorInnerAt g x (W.ρ 1 x b.2.1) (H.2.1 x) +
    metricExteriorInnerAt g x (W.ρ 2 x b.2.2.1) (H.2.2.1 x) +
    metricExteriorInnerAt g x (W.ρ 3 x b.2.2.2.1) (H.2.2.2.1 x) +
    metricExteriorInnerAt g x (W.ρ 4 x b.2.2.2.2) (H.2.2.2.2 x) = _
  rw [metricExteriorInnerAt_symm g x (W.ρ 0 x b.1),
    metricExteriorInnerAt_symm g x (W.ρ 1 x b.2.1),
    metricExteriorInnerAt_symm g x (W.ρ 2 x b.2.2.1),
    metricExteriorInnerAt_symm g x (W.ρ 3 x b.2.2.2.1),
    metricExteriorInnerAt_symm g x (W.ρ 4 x b.2.2.2.2)]
  rfl

omit [T2Space M] in
/-- Positive test forms see only the positive Whitney projection. -/
theorem fibrePair4_projPlusW {H : FormsM} (hH : H ∈ (signatureComplex4 g o).plus)
    (x : M) (b : Whitney.FormFibre4 W.n) :
    fibrePair4 W g H x (A4Geom.projPlusW W g o x b) = fibrePair4 W g H x b := by
  have ht := tupleInnerAt_tau g o x (constTuple W b) H
  rw [StarComplex4.Data.mem_plus] at hH
  rw [hH] at ht
  change fibrePair4 W g H x ((1 / 2 : ℝ) • (A4Geom.projFibre W x b + W.tauFibre g o x b)) = _
  rw [map_smul, map_add, ← formVec4_constTuple, ← formVec4_tau_constTuple,
    fibrePair4_formVec4, fibrePair4_formVec4, ht, tuple_const_pair, smul_eq_mul]
  ring

omit [T2Space M] in
/-- Negative test forms see only the negative Whitney projection. -/
theorem fibrePair4_projMinusW {H : FormsM} (hH : H ∈ (signatureComplex4 g o).minus)
    (x : M) (b : Whitney.FormFibre4 W.n) :
    fibrePair4 W g H x (A4Geom.projMinusW W g o x b) = fibrePair4 W g H x b := by
  have ht := tupleInnerAt_tau g o x (constTuple W b) H
  rw [StarComplex4.Data.mem_minus] at hH
  rw [hH, tuple_neg_right] at ht
  change fibrePair4 W g H x ((1 / 2 : ℝ) • (A4Geom.projFibre W x b - W.tauFibre g o x b)) = _
  rw [map_smul, map_sub, ← formVec4_constTuple, ← formVec4_tau_constTuple,
    fibrePair4_formVec4, fibrePair4_formVec4, smul_eq_mul]
  have hf := tuple_const_pair W g x b H
  linarith

end IndexTheory.Collar
