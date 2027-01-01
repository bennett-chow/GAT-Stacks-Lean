import IndexTheory.Hodge.CollarGluingMinusEquiv
import IndexTheory.Hodge.CylindricalEndLimitBound
import IndexTheory.Hodge.CylindricalEndL2Index
import IndexTheory.Integration.MetricVolumeForm

/-!
# The K-side spaces for `Ω⁺` and `L²`, and `apsIndexEnd` from the K side

* Orientation reversal in dimension four: all five Hodge stars change sign
  (`metricHodgeStar*_opposite`), the signature operator does not change
  (`signatureComplex4_dirac_opposite`), `Ω⁻(-o) = Ω⁺(o)`, and
  `l2DiracKernelPlus g o = l2DiracKernelMinus g o.opposite`.
* `IdElongation.reverse`: the elongation for the reversed orientations.
* `IdElongation.kerAPSMinusL2` (K-side `Ω⁻` solutions with no zero mode, `mem_kerAPSMinusL2_iff`:
  the neck coefficients of the `λ = 0` modes vanish) `≃ₗ ker_{L²} D⁻`.
* `IdElongation.kerAPSPlus` (the `L²` K-side space of the reversed elongation: `Ω⁺` solutions with
  the APS condition of `D⁺`) `≃ₗ ker_{L²} D⁺`.
* **`IdElongation.apsIndexEnd_eq_finrank`**: `apsIndexEnd = dim kerAPSPlus − dim kerAPSMinus`.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

section Opposite4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Reversing the orientation negates `⋆₀` in dimension four. -/
theorem metricHodgeStarZeroForm4_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (f : DifferentialForm I M 0) :
    metricHodgeStarZeroForm4 g o.opposite f = -metricHodgeStarZeroForm4 g o f := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rw [DifferentialGeometry.DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
    metricHodgeStarZeroForm4_apply, metricHodgeStarZeroForm4_apply, metricVolumeFormAt_opposite]
  simp

/-- Reversing the orientation negates `⋆₁` in dimension four. -/
theorem metricHodgeStarOneForm_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 1) :
    metricHodgeStarOneForm g o.opposite α = -metricHodgeStarOneForm g o α := by
  apply ContMDiffSection.ext
  intro x
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  ext v
  rw [DifferentialGeometry.DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
    metricHodgeStarOneForm_apply_orthonormal g o.opposite α x b hb v,
    metricHodgeStarOneForm_apply_orthonormal g o α x b hb v, metricVolumeFormAt_opposite]
  simp [Finset.sum_neg_distrib]

/-- Reversing the orientation negates `⋆₂` in dimension four. -/
theorem metricHodgeStarTwoForm_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) :
    metricHodgeStarTwoForm g o.opposite α = -metricHodgeStarTwoForm g o α := by
  apply ContMDiffSection.ext
  intro x
  obtain ⟨b, hb, -⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  ext v
  rw [DifferentialGeometry.DifferentialForm.neg_apply, ContinuousAlternatingMap.smul_apply,
    metricHodgeStarTwoForm_apply_orthonormal g o.opposite α x b hb v,
    metricHodgeStarTwoForm_apply_orthonormal g o α x b hb v, metricVolumeFormAt_opposite]
  simp [Finset.sum_neg_distrib]

/-- Reversing the orientation negates `⋆₃` in dimension four. -/
theorem metricHodgeStarThreeForm_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 3) :
    metricHodgeStarThreeForm g o.opposite α = -metricHodgeStarThreeForm g o α := by
  apply (metricHodgeStarOneForm g o.opposite).injective
  rw [metricHodgeStarOneForm_threeForm, map_neg, metricHodgeStarOneForm_opposite, neg_neg,
    metricHodgeStarOneForm_threeForm]

/-- Reversing the orientation negates `⋆₄` in dimension four. -/
theorem metricHodgeStarFourForm_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (w : DifferentialForm I M 4) :
    metricHodgeStarFourForm g o.opposite w = -metricHodgeStarFourForm g o w := by
  apply (metricHodgeStarZeroFormEquiv4 g o.opposite).injective
  show metricHodgeStarZeroForm4 g o.opposite (metricHodgeStarFourForm g o.opposite w) =
    metricHodgeStarZeroForm4 g o.opposite (-metricHodgeStarFourForm g o w)
  rw [metricHodgeStarZeroForm4_fourForm, map_neg, metricHodgeStarZeroForm4_opposite, neg_neg,
    metricHodgeStarZeroForm4_fourForm]

variable [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] in
private theorem op_d_neg {k : ℕ} (y : DifferentialForm I M k) :
    DifferentialForm.exteriorDerivative (-y) = -DifferentialForm.exteriorDerivative y :=
  map_neg (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := M) k) y

/-- **The signature operator does not depend on the orientation.** -/
theorem signatureComplex4_dirac_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4)
    (φ : DifferentialForm I M 0 × DifferentialForm I M 1 × DifferentialForm I M 2 ×
      DifferentialForm I M 3 × DifferentialForm I M 4) :
    (signatureComplex4 g o.opposite).dirac φ = (signatureComplex4 g o).dirac φ := by
  simp only [signatureComplex4_dirac_apply, metricCodifferentialOneForm_apply,
    metricCodifferentialTwoForm_apply, metricCodifferentialThreeForm_apply,
    metricCodifferentialFourForm_apply, metricHodgeStarOneForm_opposite,
    metricHodgeStarTwoForm_opposite, metricHodgeStarThreeForm_opposite,
    metricHodgeStarFourForm_opposite, op_d_neg, map_neg, neg_neg]

/-- **`Ω⁻` for the opposite orientation is `Ω⁺`.** -/
theorem signatureComplex4_minus_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    (signatureComplex4 g o.opposite).minus = (signatureComplex4 g o).plus := by
  ext ⟨a, b, c, e, f⟩
  rw [mem_signatureComplex4_minus, mem_signatureComplex4_plus, metricHodgeStarFourForm_opposite,
    metricHodgeStarThreeForm_opposite, metricHodgeStarTwoForm_opposite,
    metricHodgeStarOneForm_opposite, metricHodgeStarZeroForm4_opposite]
  simp only [neg_neg, neg_eq_iff_eq_neg]

/-- **`Ω⁺` for the opposite orientation is `Ω⁻`.** -/
theorem signatureComplex4_plus_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    (signatureComplex4 g o.opposite).plus = (signatureComplex4 g o).minus := by
  ext ⟨a, b, c, e, f⟩
  rw [mem_signatureComplex4_minus, mem_signatureComplex4_plus, metricHodgeStarFourForm_opposite,
    metricHodgeStarThreeForm_opposite, metricHodgeStarTwoForm_opposite,
    metricHodgeStarOneForm_opposite, metricHodgeStarZeroForm4_opposite]
  simp only [neg_neg, neg_eq_iff_eq_neg]

end Opposite4

section L2Opposite

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]

/-- **`ker_{L²} D⁺ = ker_{L²} D⁻` for the opposite orientation.** -/
theorem l2DiracKernelPlus_eq_minus_opposite
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
    (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) :
    l2DiracKernelPlus g o = l2DiracKernelMinus g o.opposite := by
  have hk : l2DiracKernel g o = l2DiracKernel g o.opposite := by
    ext φ
    rw [mem_l2DiracKernel, mem_l2DiracKernel, signatureComplex4_dirac_opposite]
  unfold l2DiracKernelPlus l2DiracKernelMinus
  rw [hk, signatureComplex4_minus_opposite]

end L2Opposite

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section IdReverse

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY} {g' : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}

namespace IdElongation

/-- **The elongation for the reversed orientations** (`-o` on `U`, `oY.opposite` on `Y`). -/
def reverse (S : IdElongation C g') :
    IdElongation (C.reverse oU.opposite (fun _ => rfl)) g' where
  ε := S.ε
  ε_pos := S.ε_pos
  isom := S.isom
  c := S.c
  src := S.src
  neck :=
    { iso := S.neck.iso
      orient := fun p hp hpV => by
        rw [timeFirstOrientation_opposite_orientation, Orientation.map_neg,
          S.neck.orient p hp hpV]
        rfl }
  comp := S.comp
  comp_deriv := S.comp_deriv

end IdElongation

end IdReverse

section KSideL2

open SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY} {g' : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}

local notation "TupU" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4

private local instance ks2AddCommGroup : AddCommGroup TupU := inferInstance
private local instance ks2Module : Module ℝ TupU := inferInstance

namespace IdElongation

/-- **The `L²` K-side space (`Ω⁻`)**: the K-side APS solutions whose glued form has no zero
mode on the end. -/
def kerAPSMinusL2 (S : IdElongation C g') : Submodule ℝ S.kerAPSMinus :=
  LinearMap.ker (C.limitValue ∘ₗ S.glueLin)

/-- **K4 (`Ω⁻`, `L²`)**: the `L²` K-side space is isomorphic to `ker_{L²} D⁻`. -/
noncomputable def kerAPSMinusL2Equiv (S : IdElongation C g') :
    S.kerAPSMinusL2 ≃ₗ[ℝ] l2DiracKernelMinus ĝ oU :=
  ((S.kerAPSMinusEquiv.submoduleMap S.kerAPSMinusL2).trans
    (LinearEquiv.ofEq _ _ (by
      unfold kerAPSMinusL2
      rw [LinearMap.ker_comp]
      exact Submodule.map_comap_eq_of_surjective S.glueLin_surjective _))).trans
    ((Submodule.equivMapOfInjective _ C.extKernelMinus.injective_subtype _).trans
      (LinearEquiv.ofEq _ _ C.map_ker_limitValue))

theorem finrank_kerAPSMinusL2 (S : IdElongation C g') :
    Module.finrank ℝ S.kerAPSMinusL2 = Module.finrank ℝ (l2DiracKernelMinus ĝ oU) :=
  S.kerAPSMinusL2Equiv.finrank_eq

omit [T2Space U] [SigmaCompactSpace U] in
/-- The zero-mode coefficients of the glued form are the neck coefficients at `-ε/2`. -/
theorem glue_zeroCoef (S : IdElongation C g') (f : S.kerAPSMinus) {i : evenSigIdx h oY}
    (hi : evenSigEigenvalue h oY i = 0) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.evenSlices (S.glue f) 1)) =
        S.toIso.nE (f : TupU) i (-(S.ε / 2)) ∧
      inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.oddSlices (S.glue f) 1)) =
        S.toIso.nO (f : TupU) i (-(S.ε / 2)) := by
  have hmem := S.glue_mem f
  have hs : S.toIso.ε / 64 < S.ε := by
    show S.ε / 64 < S.ε
    linarith [S.ε_pos]
  obtain ⟨sE, sO⟩ := S.toIso.glueF_slices f.2.1 (S.toIso_dirac f.2.2.1) f.2.2.2 (s := S.ε) hs
  obtain ⟨e1, e2⟩ := C.endCoef_eq_exp (-1) (Or.inl ⟨hmem.1, rfl⟩) hmem.2.1 i S.ε_pos one_pos
  have hst : seriesStart S.ε S.ε = 1 := seriesStart_eq_one S.ε_pos (by linarith [S.ε_pos])
  have hst' : seriesStart S.toIso.ε S.ε = 1 := hst
  refine ⟨?_, ?_⟩
  · rw [e1]
    erw [sE, eoTuple_evenCoef]
    unfold IsoElongation.serA
    rw [hi]
    simp only [mul_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
    rw [hst', mul_one]
    try rfl
  · rw [e2]
    erw [sO, eoTuple_oddCoef]
    unfold IsoElongation.serB
    rw [hi]
    simp only [mul_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
    rw [hst', mul_one]
    try rfl

omit [T2Space U] [SigmaCompactSpace U] in
/-- **The `L²` condition on the K side**: no zero mode on the neck. -/
theorem mem_kerAPSMinusL2_iff (S : IdElongation C g') (f : S.kerAPSMinus) :
    f ∈ S.kerAPSMinusL2 ↔ ∀ i, evenSigEigenvalue h oY i = 0 →
      S.toIso.nE (f : TupU) i (-(S.ε / 2)) = 0 ∧ S.toIso.nO (f : TupU) i (-(S.ε / 2)) = 0 := by
  unfold kerAPSMinusL2
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  show (zeroModeProjection (evenSigBasis h oY) (evenSigEigenvalue h oY)
      (evenFormToL2 h (C.evenSlices (S.glue f) 1)),
    zeroModeProjection (evenSigBasis h oY) (evenSigEigenvalue h oY)
      (evenFormToL2 h (C.oddSlices (S.glue f) 1))) = 0 ↔ _
  rw [Prod.mk_eq_zero, zeroModeProjection_eq_zero_iff, zeroModeProjection_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    obtain ⟨e1, e2⟩ := S.glue_zeroCoef f hi
    exact ⟨e1.symm.trans (h1 i hi), e2.symm.trans (h2 i hi)⟩
  · intro h0
    exact ⟨fun i hi => (S.glue_zeroCoef f hi).1.trans (h0 i hi).1,
      fun i hi => (S.glue_zeroCoef f hi).2.trans (h0 i hi).2⟩

/-- **The K-side space for `Ω⁺`**: the `L²` K-side space of the reversed elongation, i.e. forms in
`Ω⁺(g, o)` with `Df = 0` and the APS condition for `D⁺` (in the reversed boundary basis). -/
def kerAPSPlus (S : IdElongation C g') :
    Submodule ℝ (IdElongation.kerAPSMinus S.reverse) :=
  S.reverse.kerAPSMinusL2

/-- **K4 (`Ω⁺`)**: the K-side `Ω⁺` space is isomorphic to `ker_{L²} D⁺`. -/
noncomputable def kerAPSPlusEquiv (S : IdElongation C g') :
    S.kerAPSPlus ≃ₗ[ℝ] l2DiracKernelPlus ĝ oU :=
  S.reverse.kerAPSMinusL2Equiv.trans
    (LinearEquiv.ofEq _ _ (l2DiracKernelPlus_eq_minus_opposite ĝ oU).symm)

theorem finrank_kerAPSPlus (S : IdElongation C g') :
    Module.finrank ℝ S.kerAPSPlus = Module.finrank ℝ (l2DiracKernelPlus ĝ oU) :=
  S.kerAPSPlusEquiv.finrank_eq

/-- **The elongated APS index from the K-side spaces.** -/
theorem apsIndexEnd_eq_finrank (S : IdElongation C g') :
    C.apsIndexEnd = (Module.finrank ℝ S.kerAPSPlus : ℤ) - Module.finrank ℝ S.kerAPSMinus := by
  unfold CylindricalEnd.apsIndexEnd
  rw [S.finrank_kerAPSPlus, S.finrank_kerAPSMinus]

end IdElongation

end KSideL2

end IndexTheory

end
