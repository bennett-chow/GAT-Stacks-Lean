import SpinCIndex.evidence.ProSuppliedConnectionConsumer
import DifferentialGeometry.Tensor.Exterior.Exact

/-! Closedness of the actual unitary determinant curvature. The proof uses
the original local connection coefficient, equality on a neighborhood in
manifold coordinates and the genuine exterior derivative squared. Integral
Chern-class identity and topological evaluation remain separate obligations. -/

noncomputable section
open Bundle DifferentialGeometry Set Filter
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.DeterminantCurvature4
open IndexTheory.Index.Spin4.DeterminantCurvatureDescent4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProDeterminantClosednessConsumer
open ProPublishedChernFormConsumer
local notation "R4" => EuclideanSpace ℝ (Fin 4)

private def scalarPrimitive (L : ℂ →L[ℝ] ℝ) (b : R4 → R4 →L[ℝ] ℂ)
    (x : R4) : R4 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ R4 ℝ (0 : Fin 1) (L.comp (b x))

private theorem scalarPrimitive_extDeriv (L : ℂ →L[ℝ] ℝ)
    (b : R4 → R4 →L[ℝ] ℂ) {x : R4} (hb : DifferentiableAt ℝ b x)
    (v : Fin 2 → R4) :
    extDeriv (scalarPrimitive L b) x v =
      L (fderiv ℝ b x (v 0) (v 1) - fderiv ℝ b x (v 1) (v 0)) := by
  let K := ContinuousLinearMap.compL ℝ R4 ℂ ℝ L
  let T := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R4) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (((T.comp K).hasFDerivAt).comp x hb.hasFDerivAt).fderiv
  change fderiv ℝ (scalarPrimitive L b) x = (T.comp K).comp (fderiv ℝ b x) at hd
  unfold extDeriv
  rw [hd]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, T, K, Fin.sum_univ_succ]
  rfl

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ R4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

omit [BoundarylessManifold I M] in
private theorem scalarPrimitive_smooth (L : ℂ →L[ℝ] ℝ)
    (i : ι) (a : M) {z : R4} (hz : z ∈ (extChartAt I a).target)
    (hi : (extChartAt I a).symm z ∈ C.baseSet i) :
    ContDiffAt ℝ ∞ (scalarPrimitive L (determinantChartForm C i (extChartAt I a).symm)) z := by
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  let K := ContinuousLinearMap.compL ℝ R4 ℂ ℝ L
  let T := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R4) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  exact (T.comp K).contDiff.contDiffAt.comp z (contDiffAt_determinantChartForm C i hf hi)

omit [BoundarylessManifold I M] in
private theorem mappedCurvature_localRep (L : ℂ →L[ℝ] ℝ) (a : M) (i : ι)
    {z : R4} (hz : z ∈ (extChartAt I a).target)
    (hi : (extChartAt I a).symm z ∈ C.baseSet i) :
    (trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) a
      ⟨(extChartAt I a).symm z,
        mapComplexTwoForm L (determinantCurvatureSection C) ((extChartAt I a).symm z)⟩).2 =
      extDeriv (scalarPrimitive L (determinantChartForm C i (extChartAt I a).symm)) z := by
  let y := (extChartAt I a).symm z
  have hy : y ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  have he := determinantCurvatureTwoForm_inCoordinates C a y hy i hi
  rw [(extChartAt I a).right_inv hz] at he
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  have hid : (trivializationAt ℝ (Bundle.Trivial M ℝ) a).continuousLinearMapAt ℝ y =
      ContinuousLinearMap.id ℝ ℝ :=
    Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℝ y
  dsimp only [y] at hid
  rw [ContinuousAlternatingMap.inCoordinates, hid]
  ext v
  change L ((determinantCurvatureTwoForm C y).compContinuousLinearMap
    ((trivializationAt R4 (TangentSpace I) a).symmL ℝ y) v) = _
  rw [he, determinantChartCurvatureTwoForm_apply C i hf hi,
    scalarPrimitive_extDeriv L _ ((contDiffAt_determinantChartForm C i hf hi).differentiableAt (by simp))]
  rfl

/-- The actual determinant-line curvature is closed after any fixed real-linear
scalar projection. Its local primitive is the original connection coefficient. -/
theorem mappedDeterminantCurvature_isClosed (L : ℂ →L[ℝ] ℝ) :
    DifferentialForm.isClosed (mapComplexTwoForm L (determinantCurvatureSection C)) := by
  let α := mapComplexTwoForm L (determinantCurvatureSection C)
  change DifferentialForm.exteriorDerivative α = 0
  apply ContMDiffSection.ext
  intro x
  let c := extChartAt I x
  let b := scalarPrimitive L (determinantChartForm C (C.indexAt x) c.symm)
  let rep : R4 → R4 [⋀^Fin 2]→L[ℝ] ℝ := fun z =>
    (trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x ⟨c.symm z, α (c.symm z)⟩).2
  have hz : c x ∈ c.target := mem_extChartAt_target x
  have hcx : c.symm (c x) ∈ C.baseSet (C.indexAt x) := by
    rw [c.left_inv (mem_extChartAt_source x)]
    exact C.mem_baseSet_at x
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x)).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz)
  have hb : ContDiffAt ℝ ∞ b (c x) := scalarPrimitive_smooth C L (C.indexAt x) x hz hcx
  have hrep : rep =ᶠ[𝓝 (c x)] extDeriv b := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hz,
      hf.continuousAt.preimage_mem_nhds
        ((C.isOpen_baseSet (C.indexAt x)).mem_nhds hcx)] with z hzt hzi
    exact mappedCurvature_localRep C L x (C.indexAt x) hzt hzi
  have hzero : extDeriv rep (c x) = 0 :=
    hrep.extDeriv_eq.trans (extDeriv_extDeriv_apply hb (by simp))
  have he := DifferentialForm.exteriorDerivative_localRepresentation α
    (mem_extChartAt_source x)
    (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  change _ = extDeriv rep (c x) at he
  rw [hzero] at he
  let e := trivializationAt (R4 [⋀^Fin 3]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin 3) R4 (TangentSpace I) ℝ
      (Bundle.Trivial M ℝ)) x
  have hmem : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  apply (e.continuousLinearEquivAt ℝ x hmem).injective
  rw [DifferentialForm.zero_apply, map_zero]
  exact he

#check @mappedDeterminantCurvature_isClosed
#print axioms mappedDeterminantCurvature_isClosed

open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.DeterminantCurvatureVariation4
open IndexTheory.Index.SmoothDPlus4
variable {C}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The normalized form for every actual A_beta connection is closed. The
reference-curvature proof and d squared=0 supply this, not a Chern-class axiom. -/
theorem actualFirstChernForm_isClosed (β : SmoothRealOneForm (I := I) (M := M)) :
    DifferentialForm.isClosed (actualFirstChernForm g q hm hq β) := by
  let r : ℝ := -(1 / (2 * Real.pi))
  let L : ℂ →L[ℝ] ℝ := r • Complex.imCLM
  have heq : actualFirstChernForm g q hm hq β =
      mapComplexTwoForm L (determinantCurvatureSection C) + r • realExterior β := by
    apply ContMDiffSection.ext
    intro x
    ext v
    simp only [actualFirstChernForm_apply, curvatureForm_eq, ContinuousAlternatingMap.add_apply,
      DifferentialForm.add_apply, DifferentialForm.smul_apply, ContinuousAlternatingMap.smul_apply,
      mapComplexTwoForm_apply, imaginaryExterior_apply, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add, smul_eq_mul]
    change r * ((determinantCurvatureTwoForm C x v).im + realExterior β x v) =
      r * (determinantCurvatureTwoForm C x v).im + r * realExterior β x v
    ring
  have hc := mappedDeterminantCurvature_isClosed C L
  change DifferentialForm.exteriorDerivative (mapComplexTwoForm L (determinantCurvatureSection C)) = 0 at hc
  change DifferentialForm.exteriorDerivative (actualFirstChernForm g q hm hq β) = 0
  rw [heq, DifferentialForm.exteriorDerivative_add, hc, DifferentialForm.exteriorDerivative_smul]
  have hd : DifferentialForm.exteriorDerivative (realExterior β) = 0 :=
    DifferentialForm.exteriorDerivative_sq (DifferentialForm.ofCotangent (fun x => β x) β.contMDiff)
  rw [hd, smul_zero, zero_add]

open ProSuppliedConnectionConsumer
/-- The normalized curvature of the supplied smooth unitary line connection
is closed, with no characteristic class or compactness premise. -/
theorem suppliedFirstChernForm_isClosed (A : SpinCConnectionForms4 C)
    (RA : SpinCFrameRegularity4 A g q) :
    DifferentialForm.isClosed (suppliedFirstChernForm g q hm hq A RA) :=
  actualFirstChernForm_isClosed g q hm hq (suppliedPerturbation g q hm hq A RA)

#check @actualFirstChernForm_isClosed
#print axioms actualFirstChernForm_isClosed
#check @suppliedFirstChernForm_isClosed
#print axioms suppliedFirstChernForm_isClosed

end IndexTheory.SpinCIndex.ProDeterminantClosednessConsumer
