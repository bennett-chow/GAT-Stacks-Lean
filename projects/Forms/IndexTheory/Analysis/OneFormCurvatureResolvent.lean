import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Garding.AllOrder
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Lowering
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.TensorAllOrdersRegularity
import DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.WeightedSobolevNorm
import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.GardingReduction
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Duhamel.Smoothing
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Spectral.Smoothing
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Spectral.SmoothRepresentativeRealization
import DifferentialGeometry.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit
import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.TensorRSContRiemannianBundle
import DifferentialGeometry.Analysis.Spectral.Tensor.SmoothSection.SmoothTensorAllOrderCompleteness
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCoreL2
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.Defs
import DifferentialGeometry.Bundle.HomNorm
import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
import DifferentialGeometry.Tensor.Alternating.BundleMaps
import DifferentialGeometry.Tensor.Mixed.Field
import IndexTheory.Analysis.AlternatingSobolevCompactInclusion
import IndexTheory.Analysis.AlternatingSobolevDimension
import IndexTheory.Analysis.AlternatingSobolevInclusion
import IndexTheory.Analysis.AlternatingSobolevProjection
import IndexTheory.Analysis.CompactSelfAdjointEigenbasis
import IndexTheory.Analysis.HomTensorSobolevAction
import IndexTheory.Analysis.ShiftedPotentialResolvent
import IndexTheory.Analysis.SmoothFormAlternatingL2
import IndexTheory.Analysis.TensorResolventSobolev
import IndexTheory.Analysis.TwoFormCurvatureCompactResolvent
import IndexTheory.Analysis.TwoFormCurvaturePotentialHs
import IndexTheory.Analysis.TwoFormCurvaturePotentialL2
import IndexTheory.Analysis.TwoFormCurvatureResolvent
import IndexTheory.Geometry.MetricFormPairing
import IndexTheory.Geometry.TensorTwoFormCurvaturePotential
import IndexTheory.Geometry.TwoFormCurvaturePotential
import IndexTheory.Geometry.TwoFormCurvaturePotentialAction
import IndexTheory.Tensor.MetricTraceOrthonormal

/-!
# The Ricci potential on one-forms

The zero-order term of the Bochner formula `Δ₁ = ∇*∇ + Ric` on one-forms: the endomorphism
`a ↦ a(Ric♯ ·)` of the cotangent bundle, built frame-free as the alternation of the metric
trace of `a ⊗ Ric`. It is a smooth section of the endomorphism bundle of one-forms, it is
symmetric for the canonical exterior inner product, and in an orthonormal frame
`(P a)(v) = Σᵢ a(eᵢ) Ric(eᵢ, v)`.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance oneFormModelFiniteDimensional :
    FiniteDimensional ℝ (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance oneFormFiberFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem alternatization_fin_one {x : M}
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ)
    (v : Fin 1 → TangentSpace I x) :
    ContinuousMultilinearMap.alternatizationCLM m v = m v := by
  let L : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ
    (TangentSpace I x) ℝ (0 : Fin 1) (continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ m)
  have hL : L.toContinuousMultilinearMap = m := by
    ext w
    change m (fun _ => w 0) = m w
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  rw [← hL, ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap]
  rfl

/-- A smooth one-form as a smooth covariant one-tensor field. -/
def oneFormTensorField (β : DifferentialForm I M 1) : Tensor0SField (I := I) (M := M) (n := ∞) 1 :=
  ⟨fun x => (β x).toContinuousMultilinearMap, β.contMDiff.alternating_bundle_toMultilinear⟩

/-- The metric trace of `β ⊗ Ric`, a smooth covariant one-tensor field. -/
def ricciTraceField (g : SmoothRiemannianMetric I M) (β : DifferentialForm I M 1) :
    Tensor0SField (I := I) (M := M) (n := ∞) 1 :=
  metricTraceFirstTwoField g (tensor0SFieldProduct ∞ (oneFormTensorField β) (metricRicci g))

theorem ricciTraceField_apply_orthonormal (g : SmoothRiemannianMetric I M)
    (β : DifferentialForm I M 1) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (v : Fin 1 → TangentSpace I x) :
    ricciTraceField g β x v = ∑ i, β x ![b i] * metricRicciAt g x ![b i, v 0] := by
  rw [ricciTraceField, metricTraceFirstTwoField_apply_orthonormal g x _ b hON]
  apply Finset.sum_congr rfl
  intro i _
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply, ← metricRicci_apply]
  congr 1
  · change β x _ = β x _
    congr 1
    funext z
    fin_cases z
    rfl
  · congr 1
    funext z
    fin_cases z <;> rfl

/-- The pointwise Ricci potential on one-forms: `a ↦ Alt(tr₁₂(β ⊗ Ric))(x)` for any smooth
extension `β` of `a` (it depends only on `a`, see the frame formula). -/
def oneFormRicciFun (g : SmoothRiemannianMetric I M) (x : M)
    (a : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousMultilinearMap.alternatizationCLM
    (ricciTraceField g (Classical.choose (ContMDiffSection.exists_eq_at (I := I)
      (F := E [⋀^Fin 1]→L[ℝ] ℝ) (V := fun y : M => TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
      (n := (⊤ : ℕ∞)) x a)) x)

/-- **Frame formula** for the Ricci potential: `(P a)(v) = Σᵢ a(eᵢ) Ric(eᵢ, v)`. -/
theorem oneFormRicciFun_apply_orthonormal (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (a : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 1 → TangentSpace I x) :
    oneFormRicciFun g x a v = ∑ i, a ![b i] * metricRicciAt g x ![b i, v 0] := by
  have hβ := Classical.choose_spec (ContMDiffSection.exists_eq_at (I := I)
      (F := E [⋀^Fin 1]→L[ℝ] ℝ) (V := fun y : M => TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)
      (n := (⊤ : ℕ∞)) x a)
  rw [oneFormRicciFun]
  erw [alternatization_fin_one]
  exact (ricciTraceField_apply_orthonormal g _ x b hON v).trans (by rw [hβ])

/-- The Ricci potential at a point, as a continuous linear endomorphism of one-forms. -/
def oneFormRicciPotentialAt (g : SmoothRiemannianMetric I M) (x : M) :
    (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := oneFormRicciFun g x
      map_add' := fun a a' => by
        obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
        ext v
        rw [ContinuousAlternatingMap.add_apply, oneFormRicciFun_apply_orthonormal g x b hb,
          oneFormRicciFun_apply_orthonormal g x b hb, oneFormRicciFun_apply_orthonormal g x b hb,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [ContinuousAlternatingMap.add_apply, add_mul]
      map_smul' := fun c a => by
        obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
        ext v
        rw [RingHom.id_apply, ContinuousAlternatingMap.smul_apply,
          oneFormRicciFun_apply_orthonormal g x b hb, oneFormRicciFun_apply_orthonormal g x b hb,
          smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_assoc] }

theorem oneFormRicciPotentialAt_apply (g : SmoothRiemannianMetric I M) (x : M)
    (a : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormRicciPotentialAt g x a = oneFormRicciFun g x a := by
  rw [oneFormRicciPotentialAt, LinearMap.coe_toContinuousLinearMap']
  rfl

/-- **The Ricci potential on one-forms**, a smooth section of the endomorphism bundle. -/
def oneFormRicciPotential (g : SmoothRiemannianMetric I M) :
    ContMDiffSection I ((E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) ∞
      (fun x : M => (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  ⟨fun x => oneFormRicciPotentialAt g x, by
    apply Geometry.Connection.Realization.contMDiff_clm_section_of_pointwise
    intro Y
    have h := (ricciTraceField g Y).contMDiff.multilinear_bundle_alternatization (b := id)
    refine h.congr fun x => ?_
    rw [oneFormRicciPotentialAt_apply]
    change (⟨x, oneFormRicciFun g x (Y x)⟩ : TotalSpace (E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ)) =
      ⟨x, ContinuousMultilinearMap.alternatizationCLM (ricciTraceField g Y x)⟩
    congr 1
    obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
    ext v
    rw [oneFormRicciFun_apply_orthonormal g x b hb]
    erw [alternatization_fin_one]
    exact (ricciTraceField_apply_orthonormal g Y x b hb v).symm⟩

theorem oneFormRicciPotential_apply (g : SmoothRiemannianMetric I M) (x : M)
    (a : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormRicciPotential g x a = oneFormRicciFun g x a :=
  oneFormRicciPotentialAt_apply g x a

omit [T2Space M] in
private theorem metricExteriorInnerAt_one_orthonormal (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (a a' : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x a a' = ∑ i, a ![b i] * a' ![b i] := by
  have h := factorial_mul_metricExteriorInnerAt g x b hON a a'
  rw [Nat.factorial_one, Nat.cast_one, one_mul] at h
  rw [h]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun f => ?_)
  have hf : (fun i => b (f i)) = ![b (f 0)] := by
    funext z
    fin_cases z
    rfl
  simp only [Equiv.funUnique_apply, hf]
  rfl

/-- **The Ricci potential is symmetric** for the canonical exterior inner product. -/
theorem oneFormRicciPotential_symm (g : SmoothRiemannianMetric I M) (x : M)
    (a a' : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (oneFormRicciPotential g x a) a' =
      metricExteriorInnerAt g x a (oneFormRicciPotential g x a') := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hv (w : TangentSpace I x) : (![w] : Fin 1 → TangentSpace I x) 0 = w := rfl
  have hsym (i j) : metricRicciAt g x ![b i, b j] = metricRicciAt g x ![b j, b i] := by
    have h := metricRicciAt_symm g x (b i) (b j)
    have h2 (u w : TangentSpace I x) : vec2 u w = ![u, w] := by
      funext z
      fin_cases z <;> rfl
    simpa only [h2] using h
  rw [metricExteriorInnerAt_one_orthonormal g x b hb, metricExteriorInnerAt_one_orthonormal g x b hb]
  simp only [oneFormRicciPotential_apply, oneFormRicciFun_apply_orthonormal g x b hb, hv,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hsym]
  ring


/-- **Symmetry of the Ricci potential for the covariant-tensor inner product** `inner0S`. -/
theorem oneFormRicciPotential_isSymmetric (g : SmoothRiemannianMetric I M) (x : M)
    (a a' : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    inner0S g x 1 ((oneFormRicciPotential g x a).toContinuousMultilinearMap : Tensor0SSpace 1 I x)
        (a'.toContinuousMultilinearMap : Tensor0SSpace 1 I x) =
      inner0S g x 1 (a.toContinuousMultilinearMap : Tensor0SSpace 1 I x)
        ((oneFormRicciPotential g x a').toContinuousMultilinearMap : Tensor0SSpace 1 I x) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  have hsum (A B : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
      inner0S g x 1 (A.toContinuousMultilinearMap : Tensor0SSpace 1 I x)
        (B.toContinuousMultilinearMap : Tensor0SSpace 1 I x) =
        metricExteriorInnerAt g x A B := by
    refine (inner0S_identity_eq_sum g x 1 b hinv _ _).trans ?_
    rw [metricExteriorInnerAt_one_orthonormal g x b hb]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ (fun f => ?_)
    have hf : (fun i => b (f i)) = ![b (f 0)] := by
      funext z
      fin_cases z
      rfl
    simp only [component0S, Equiv.funUnique_apply]
    rw [hf]
    rfl
  rw [hsum, hsum]
  exact oneFormRicciPotential_symm g x a a'

/-- Pointwise action of the Ricci potential on smooth one-forms. -/
def smoothOneFormRicciPotential (g : SmoothRiemannianMetric I M) :
    DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 1 where
  toFun α := ⟨fun x => oneFormRicciPotential g x (α x),
    (oneFormRicciPotential g).contMDiff.clm_bundle_apply α.contMDiff⟩
  map_add' α β := by
    apply ContMDiffSection.ext
    intro x
    change oneFormRicciPotential g x (α x + β x) = _
    exact map_add _ _ _
  map_smul' c α := by
    apply ContMDiffSection.ext
    intro x
    change oneFormRicciPotential g x (c • α x) = _
    exact map_smul _ _ _

@[simp] theorem smoothOneFormRicciPotential_apply
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) (x : M) :
    smoothOneFormRicciPotential g α x = oneFormRicciPotential g x (α x) := rfl



section PortDGEigenCombination
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature




open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace




open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M)

abbrev eigenSmoothK1
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :
      SmoothCcTensor g 0 1 :=
  eigenvectorSmooth (I := I) (M := M) g 0 1 i

def finiteEigenComboK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) :
      SmoothCcTensor g 0 1 :=
  ∑ i ∈ F, c i • eigenSmoothK1 (I := I) (M := M) g i

omit [BoundarylessManifold I M] in
lemma finiteEigenCombo_eqK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) :
    finiteEigenComboK1 (I := I) (M := M) g F c =
      ∑ i ∈ F, c i • eigenSmoothK1 (I := I) (M := M) g i := rfl

omit [BoundarylessManifold I M] in
theorem finiteEigenCombo_contMDiffK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 1 ℝ E)) ∞
      (fun x : M =>
        TotalSpace.mk' (TensorRSModel 0 1 ℝ E) x
          ((finiteEigenComboK1 (I := I) (M := M) g F c).toSection x)) :=
  (finiteEigenComboK1 (I := I) (M := M) g F c).toSection.contMDiff

omit [BoundarylessManifold I M] in
lemma hCompactK1 : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 1) :=
  tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1

omit [BoundarylessManifold I M] in
theorem finiteEigenCombo_toL2K1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) :
    (finiteEigenComboK1 (I := I) (M := M) g F c : TensorL2 0 1 g) =
      ∑ i ∈ F, c i •
        tensorResolventEigenbasisVec (I := I) (M := M)
          (hCompactK1 (I := I) (M := M) g) i := by
  rw [← SmoothCcTensor.toL2_apply, finiteEigenCombo_eqK1, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, SmoothCcTensor.toL2_apply,
    eigenvectorSmooth_toL2 (I := I) (M := M) g 0 1 i]

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem tensorL2Coeff_ofCompact_eigenSmoothK1
    (i j : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :
    tensorL2Coeff (I := I) (M := M) (hCompactK1 (I := I) (M := M) g)
        ((eigenSmoothK1 (I := I) (M := M) g j : TensorL2 0 1 g)) i =
      (if i = j then (1 : ℝ) else 0) := by
  classical
  set b := tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
    (hCompactK1 (I := I) (M := M) g) with hb_def
  have hbj : (eigenSmoothK1 (I := I) (M := M) g j : TensorL2 0 1 g) = b j := by
    rw [hb_def, tensorResolventHilbertEigenbasisSigma_apply
      (I := I) (M := M) (hCompactK1 (I := I) (M := M) g) j,
      eigenvectorSmooth_toL2 (I := I) (M := M) g 0 1 j]
  rw [tensorL2Coeff_eq_inner, hbj]
  have horth := b.orthonormal
  rw [orthonormal_iff_ite] at horth
  exact horth i j

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem finiteEigenCombo_tensorL2CoeffK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :
    tensorL2Coeff (I := I) (M := M) (hCompactK1 (I := I) (M := M) g)
        ((finiteEigenComboK1 (I := I) (M := M) g F c : TensorL2 0 1 g)) i =
      (if i ∈ F then c i else 0) := by
  classical
  rw [tensorL2Coeff_eq_inner, finiteEigenCombo_toL2K1,
    inner_sum]
  have h_term : ∀ j ∈ F,
      (inner ℝ
          (tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
            (hCompactK1 (I := I) (M := M) g) i)
          (c j • tensorResolventEigenbasisVec (I := I) (M := M)
            (hCompactK1 (I := I) (M := M) g) j) : ℝ) =
        (if i = j then c j else 0) := by
    intro j _
    rw [inner_smul_right]
    rw [show tensorResolventEigenbasisVec (I := I) (M := M)
            (hCompactK1 (I := I) (M := M) g) j =
          tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
            (hCompactK1 (I := I) (M := M) g) j from
        (tensorResolventHilbertEigenbasisSigma_apply
          (I := I) (M := M) (hCompactK1 (I := I) (M := M) g) j).symm]
    have horth := (tensorResolventHilbertEigenbasisSigma
        (I := I) (M := M) (hCompactK1 (I := I) (M := M) g)).orthonormal
    rw [orthonormal_iff_ite] at horth
    rw [horth i j]
    by_cases h : i = j <;> simp [h]
  rw [Finset.sum_congr rfl h_term]
  by_cases hiF : i ∈ F
  · rw [Finset.sum_eq_single i]
    · simp [hiF]
    · intro j _ hji
      rw [ite_eq_right (fun h => hji h.symm)]
    · intro h; exact absurd hiF h
  · rw [ite_eq_right hiF, Finset.sum_eq_zero]
    intro j hj
    rw [ite_eq_right (fun h => hiF (by rw [h]; exact hj))]

theorem finiteEigenCombo_weakSolutionK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ)
    (v : SmoothCcTensor g 0 1) :
    ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g 0 1
        (finiteEigenComboK1 (I := I) (M := M) g F c) v x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      tensorL2Inner (I := I) (M := M) g 0 1
        (- rawTensorConnLapSmooth (I := I) g 0 1
            (finiteEigenComboK1 (I := I) (M := M) g F c)).toFun v.toFun := by
  set u : SmoothCcTensor g 0 1 := finiteEigenComboK1 (I := I) (M := M) g F c with hu
  rw [(tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner
        (I := I) (M := M) g 0 1 u v).symm]
  rw [tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap
    (I := I) (M := M) g 1 (loweringIntertwiner (I := I) (M := M) g 1) u v]
  rw [show (- rawTensorConnLapSmooth (I := I) g 0 1 u).toFun =
        (-1 : ℝ) • (rawTensorConnLapSmooth (I := I) g 0 1 u).toFun by
      funext x
      rw [Pi.smul_apply, SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
        SmoothCcTensor.toSection_neg, ContMDiffSection.coe_neg, Pi.neg_apply,
        TensorRSSpace.toModel_neg, neg_one_smul]]
  rw [tensorL2Inner_smul_left]
  ring

theorem rawConnLapSmooth_tensorL2CoeffK1
    (T : SmoothCcTensor g 0 1)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :
    tensorL2Coeff (I := I) (M := M) (hCompactK1 (I := I) (M := M) g)
        (SmoothCcTensor.toL2 (rawTensorConnLapSmooth (I := I) g 0 1 T)) i =
      (- TensorEigenIdx.lambda (I := I) (M := M) i) *
        tensorL2Coeff (I := I) (M := M) (hCompactK1 (I := I) (M := M) g)
          (SmoothCcTensor.toL2 T) i := by
  have h_split :
      rawTensorConnLapSmooth (I := I) g 0 1 T =
        T - oneMinusConnLapSmooth (I := I) g 0 1 T := by
    rw [show oneMinusConnLapSmooth (I := I) g 0 1 T =
          T - rawTensorConnLapSmooth (I := I) g 0 1 T from rfl]
    abel
  rw [h_split, map_sub, tensorL2Coeff_eq_inner, inner_sub_right,
    ← tensorL2Coeff_eq_inner, ← tensorL2Coeff_eq_inner,
    oneMinus_coeff
      (I := I) (M := M) g 1 (hCompactK1 (I := I) (M := M) g) T i]
  ring

theorem rawConnLapIter_tensorL2CoeffK1
    (T : SmoothCcTensor g 0 1)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) (j : ℕ) :
    tensorL2Coeff (I := I) (M := M) (hCompactK1 (I := I) (M := M) g)
        (SmoothCcTensor.toL2 (rawTensorConnLapIter (I := I) g 0 1 j T)) i =
      (- TensorEigenIdx.lambda (I := I) (M := M) i) ^ j *
        tensorL2Coeff (I := I) (M := M) (hCompactK1 (I := I) (M := M) g)
          (SmoothCcTensor.toL2 T) i := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [rawTensorConnLapIter_succ,
        rawConnLapSmooth_tensorL2CoeffK1 (I := I) (M := M) g
          (rawTensorConnLapIter (I := I) g 0 1 j T) i, ih, pow_succ]
      ring

open scoped Classical in
private lemma finiteEigenCombo_iterRawConnLap_tensorL2Coeff_K1EigenCombination
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) (j : ℕ)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :
    tensorL2Coeff (I := I) (M := M) (hCompactK1 (I := I) (M := M) g)
        (SmoothCcTensor.toL2
          (rawTensorConnLapIter (I := I) g 0 1 j
            (finiteEigenComboK1 (I := I) (M := M) g F c))) i =
      (if i ∈ F then (- TensorEigenIdx.lambda (I := I) (M := M) i) ^ j * c i
        else 0) := by
  rw [rawConnLapIter_tensorL2CoeffK1 (I := I) (M := M) g
    (finiteEigenComboK1 (I := I) (M := M) g F c) i j,
    show SmoothCcTensor.toL2 (finiteEigenComboK1 (I := I) (M := M) g F c) =
        (finiteEigenComboK1 (I := I) (M := M) g F c : TensorL2 0 1 g) from
      SmoothCcTensor.toL2_apply _,
    finiteEigenCombo_tensorL2CoeffK1 (I := I) (M := M) g F c i]
  by_cases h : i ∈ F <;> simp [h]

theorem finiteEigenCombo_iterRawConnLap_l2NormSqK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) (j : ℕ) :
    ‖SmoothCcTensor.toL2
        (rawTensorConnLapIter (I := I) g 0 1 j
          (finiteEigenComboK1 (I := I) (M := M) g F c))‖ ^ 2 =
      ∑ i ∈ F,
        (TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) * (c i) ^ 2 := by
  classical
  rw [← tensorParseval_l2Coeff_ofCompact_sq (I := I) (M := M)
    (hCompactK1 (I := I) (M := M) g)]
  rw [tsum_eq_sum (s := F) (f := fun i =>
      (tensorL2Coeff (I := I) (M := M) (hCompactK1 (I := I) (M := M) g)
        (SmoothCcTensor.toL2
          (rawTensorConnLapIter (I := I) g 0 1 j
            (finiteEigenComboK1 (I := I) (M := M) g F c))) i) ^ 2) ?_]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [finiteEigenCombo_iterRawConnLap_tensorL2Coeff_K1EigenCombination (I := I) (M := M) g F c j i,
      ite_eq_left hi, mul_pow, ← pow_mul, mul_comm j 2]
    rw [(even_two_mul j).neg_pow (TensorEigenIdx.lambda (I := I) (M := M) i)]
  · intro b hb
    simp only [finiteEigenCombo_iterRawConnLap_tensorL2Coeff_K1EigenCombination
      (I := I) (M := M) g F c j b]
    rw [ite_eq_right hb]
    ring

theorem finiteEigenCombo_l2NormSqK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) :
    ‖(finiteEigenComboK1 (I := I) (M := M) g F c : TensorL2 0 1 g)‖ ^ 2 =
      ∑ i ∈ F, (c i) ^ 2 := by
  have h := finiteEigenCombo_iterRawConnLap_l2NormSqK1 (I := I) (M := M) g F c 0
  rw [rawTensorConnLapIter_zero, SmoothCcTensor.toL2_apply] at h
  rw [h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp

open scoped Classical in
def finiteEigenComboHsK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) (σ : ℝ) :
    TensorHs (I := I) (M := M) g 0 1 σ where
  coeff i := if i ∈ F then c i else 0
  weighted_summable := by
    classical
    refine summable_of_ne_finset_zero (s := F) ?_
    intro i hiF
    rw [ite_eq_right hiF]
    ring

open scoped Classical in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma finiteEigenComboHs_coeffK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) (σ : ℝ)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :
    (finiteEigenComboHsK1 (I := I) (M := M) g F c σ).coeff i =
      (if i ∈ F then c i else 0) := rfl

omit [BoundarylessManifold I M] in
lemma finiteEigenComboHs_coeff_eqK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) (σ : ℝ)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :
    (finiteEigenComboHsK1 (I := I) (M := M) g F c σ).coeff i =
      tensorL2Coeff (I := I) (M := M) (hCompactK1 (I := I) (M := M) g)
        ((finiteEigenComboK1 (I := I) (M := M) g F c : TensorL2 0 1 g)) i := by
  rw [finiteEigenCombo_tensorL2CoeffK1 (I := I) (M := M) g F c i]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem finiteEigenCombo_spectral_normSqK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) (σ : ℝ) :
    ‖finiteEigenComboHsK1 (I := I) (M := M) g F c σ‖ ^ 2 =
      ∑ i ∈ F,
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ σ * (c i) ^ 2 := by
  classical
  rw [TensorHs.norm_sq_eq_tsum (I := I) (M := M)]
  rw [tsum_eq_sum (s := F) (f := fun i =>
      tensorSobolevWeight (I := I) (M := M) i σ *
        ((finiteEigenComboHsK1 (I := I) (M := M) g F c σ).coeff i) ^ 2) ?_]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [finiteEigenComboHs_coeffK1, ite_eq_left hi]
    unfold tensorSobolevWeight
    rfl
  · intro b hb
    simp only [finiteEigenComboHs_coeffK1]
    rw [ite_eq_right hb]
    ring

end PortDGEigenCombination


section PortDGGardingReduction
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace




open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M)

open scoped Classical in
theorem finiteEigenCombo_iterRawConnLap_l2NormSq_le_spectralK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ)
    {j k : ℕ} (hjk : j ≤ k) :
    ‖SmoothCcTensor.toL2
        (rawTensorConnLapIter (I := I) g 0 1 j
          (finiteEigenComboK1 (I := I) (M := M) g F c))‖ ^ 2 ≤
      ‖finiteEigenComboHsK1 (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖ ^ 2 := by
  classical
  rw [finiteEigenCombo_iterRawConnLap_l2NormSqK1 (I := I) (M := M) g F c j,
    finiteEigenCombo_spectral_normSqK1 (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hlam_nn : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) i :=
    tensor_lambda_nonneg (I := I) (M := M) i
  have h_one_le : (1 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
    linarith
  have h_base_le : TensorEigenIdx.lambda (I := I) (M := M) i ≤
      1 + TensorEigenIdx.lambda (I := I) (M := M) i := by linarith
  have h1 : (TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) ≤
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) :=
    pow_le_pow_left₀ hlam_nn h_base_le (2 * j)
  have h2 : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) ≤
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) :=
    pow_le_pow_right₀ h_one_le (Nat.mul_le_mul_left 2 hjk)
  have h_lam_le : (TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) ≤
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) :=
    le_trans h1 h2
  have h_rpow_eq : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((2 * k : ℕ) : ℝ) =
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * k) := by
    rw [Real.rpow_natCast]
  rw [h_rpow_eq]
  exact mul_le_mul_of_nonneg_right h_lam_le (sq_nonneg (c i))

theorem finiteEigenCombo_iterRawConnLap_l2Norm_le_spectralK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ)
    {j k : ℕ} (hjk : j ≤ k) :
    ‖SmoothCcTensor.toL2
        (rawTensorConnLapIter (I := I) g 0 1 j
          (finiteEigenComboK1 (I := I) (M := M) g F c))‖ ≤
      ‖finiteEigenComboHsK1 (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖ := by
  have h_sq := finiteEigenCombo_iterRawConnLap_l2NormSq_le_spectralK1
    (I := I) (M := M) g F c hjk
  exact le_of_sq_le_sq h_sq (norm_nonneg _)

open scoped Classical in
theorem eigenSpan_pouHs_le_spectral_of_ellipticK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) (k : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (h_elliptic :
      (tensorPouSobolevHsNorm (I := I) (M := M) g k
          (finiteEigenComboK1 (I := I) (M := M) g F c)).toReal ≤
        C * ∑ j ∈ Finset.range (k + 1),
          ‖SmoothCcTensor.toL2
            (rawTensorConnLapIter (I := I) g 0 1 j
              (finiteEigenComboK1 (I := I) (M := M) g F c))‖) :
    (tensorPouSobolevHsNorm (I := I) (M := M) g k
        (finiteEigenComboK1 (I := I) (M := M) g F c)).toReal ≤
      (C * (k + 1)) * ‖finiteEigenComboHsK1 (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖ := by
  classical
  set Nspec : ℝ := ‖finiteEigenComboHsK1 (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖
    with hNspec_def
  have hNspec_nn : 0 ≤ Nspec := norm_nonneg _
  have h_term : ∀ j ∈ Finset.range (k + 1),
      ‖SmoothCcTensor.toL2
        (rawTensorConnLapIter (I := I) g 0 1 j
          (finiteEigenComboK1 (I := I) (M := M) g F c))‖ ≤ Nspec := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact finiteEigenCombo_iterRawConnLap_l2Norm_le_spectralK1
      (I := I) (M := M) g F c hjk
  have h_sum_le :
      ∑ j ∈ Finset.range (k + 1),
        ‖SmoothCcTensor.toL2
          (rawTensorConnLapIter (I := I) g 0 1 j
            (finiteEigenComboK1 (I := I) (M := M) g F c))‖ ≤
      (k + 1 : ℝ) * Nspec := by
    calc ∑ j ∈ Finset.range (k + 1),
            ‖SmoothCcTensor.toL2
              (rawTensorConnLapIter (I := I) g 0 1 j
                (finiteEigenComboK1 (I := I) (M := M) g F c))‖
        ≤ ∑ _j ∈ Finset.range (k + 1), Nspec := Finset.sum_le_sum h_term
      _ = (Finset.range (k + 1)).card • Nspec := by rw [Finset.sum_const]
      _ = (k + 1 : ℝ) * Nspec := by
            rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc (tensorPouSobolevHsNorm (I := I) (M := M) g k
          (finiteEigenComboK1 (I := I) (M := M) g F c)).toReal
      ≤ C * ∑ j ∈ Finset.range (k + 1),
          ‖SmoothCcTensor.toL2
            (rawTensorConnLapIter (I := I) g 0 1 j
              (finiteEigenComboK1 (I := I) (M := M) g F c))‖ := h_elliptic
    _ ≤ C * ((k + 1 : ℝ) * Nspec) := by
          exact mul_le_mul_of_nonneg_left h_sum_le hC
    _ = (C * (k + 1)) * Nspec := by ring

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem finiteEigenComboHs_norm_eq_sqrt_spectralK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ) (k : ℕ) :
    ‖finiteEigenComboHsK1 (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖ =
      Real.sqrt
        (∑ i ∈ F,
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((2 * k : ℕ) : ℝ) *
            (c i) ^ 2) := by
  have h_sq := finiteEigenCombo_spectral_normSqK1 (I := I) (M := M) g F c
    ((2 * k : ℕ) : ℝ)
  rw [← h_sq, Real.sqrt_sq (norm_nonneg _)]

end PortDGGardingReduction


section PortDGSmoothRepresentativeRealization
open DifferentialGeometry DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev
    DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


open Bundle Manifold MeasureTheory Set Filter Topology DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M)


theorem eigenSpan_pouHs_le_spectralK1 (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
              (I := I) (M := M) g 0 1))
        (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
              (I := I) (M := M) g 0 1 → ℝ),
        (tensorPouSobolevHsNorm (I := I) (M := M) g k
            (finiteEigenComboK1 (I := I) (M := M) g F c)).toReal ≤
          (C * (k + 1)) *
            ‖finiteEigenComboHsK1 (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖ := by
  obtain ⟨C, hC_nn, hC⟩ :=
    DifferentialGeometry.Analysis.Elliptic.exists_tensorPouSobolevHsNorm_k_le_sum_rawConnLapIter
      (I := I) (M := M) g 1 k
  refine ⟨C, hC_nn, fun F c => ?_⟩
  exact eigenSpan_pouHs_le_spectral_of_ellipticK1 (I := I) (M := M) g F c k hC_nn
    (hC (finiteEigenComboK1 (I := I) (M := M) g F c))

omit [BoundarylessManifold I M] in
theorem finiteEigenComboHs_tensorHsToL2_eqK1
    (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
    (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 1)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) hσ
        (finiteEigenComboHsK1 (I := I) (M := M) g F c σ) =
      (finiteEigenComboK1 (I := I) (M := M) g F c : TensorL2 0 1 g) := by
  classical
  set b := tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) with hb_def
  apply b.repr.injective
  ext i
  have hlhs : (b.repr (tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 1)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) hσ
        (finiteEigenComboHsK1 (I := I) (M := M) g F c σ))) i =
      tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1)
        (tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 1)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) hσ
          (finiteEigenComboHsK1 (I := I) (M := M) g F c σ)) i := rfl
  have hrhs : (b.repr ((finiteEigenComboK1 (I := I) (M := M) g F c : TensorL2 0 1 g))) i =
      tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1)
        ((finiteEigenComboK1 (I := I) (M := M) g F c : TensorL2 0 1 g)) i := rfl
  rw [hlhs, hrhs,
    tensorHsToL2_tensorL2Coeff (I := I) (M := M)
      (h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) hσ]
  exact finiteEigenComboHs_coeff_eqK1 (I := I) (M := M) g F c σ i

def eigenIdxFinsetK1 (n : ℕ) :
    Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :=
  (tensorEigenIdx_one_add_lambda_lt_finite (I := I) (M := M) g 0 1 ((n : ℝ) + 1)).toFinset

omit [BoundarylessManifold I M] in
lemma mem_eigenIdxFinsetK1 (n : ℕ)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :
    i ∈ eigenIdxFinsetK1 (I := I) (M := M) g n ↔
      1 + TensorEigenIdx.lambda (I := I) (M := M) i < (n : ℝ) + 1 := by
  unfold eigenIdxFinsetK1
  rw [Set.Finite.mem_toFinset]
  rfl

omit [BoundarylessManifold I M] in
lemma eigenIdxFinset_monoK1 : Monotone (eigenIdxFinsetK1 (I := I) (M := M) g) := by
  intro m n hmn i hi
  rw [mem_eigenIdxFinsetK1] at hi ⊢
  have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  linarith

omit [BoundarylessManifold I M] in
lemma exists_mem_eigenIdxFinsetK1
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :
    ∃ n : ℕ, i ∈ eigenIdxFinsetK1 (I := I) (M := M) g n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 + TensorEigenIdx.lambda (I := I) (M := M) i)
  refine ⟨n, ?_⟩
  rw [mem_eigenIdxFinsetK1]
  linarith

omit [BoundarylessManifold I M] in
lemma tendsto_eigenIdxFinset_atTopK1 :
    Tendsto (eigenIdxFinsetK1 (I := I) (M := M) g) atTop atTop :=
  tendsto_atTop_finset_of_monotone (eigenIdxFinset_monoK1 (I := I) (M := M) g)
    (exists_mem_eigenIdxFinsetK1 (I := I) (M := M) g)

def spectralPartialSumK1 (u : TensorL2 0 1 g) (n : ℕ) : SmoothCcTensor g 0 1 :=
  finiteEigenComboK1 (I := I) (M := M) g (eigenIdxFinsetK1 (I := I) (M := M) g n)
    (fun i => tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i)

omit [BoundarylessManifold I M] in
theorem spectralPartialSum_toL2_tendstoK1 (u : TensorL2 0 1 g) :
    Tendsto (fun n => (spectralPartialSumK1 (I := I) (M := M) g u n : TensorL2 0 1 g))
      atTop (𝓝 u) := by
  classical
  set b := tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) with hb_def
  have hsum : HasSum (fun i => b.repr u i • b i) u := b.hasSum_repr u
  have hpartial : Tendsto
      (fun s : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0
        1) =>
        ∑ i ∈ s, b.repr u i • b i) atTop (𝓝 u) := hsum
  have hcomp := hpartial.comp (tendsto_eigenIdxFinset_atTopK1 (I := I) (M := M) g)
  refine hcomp.congr (fun n => ?_)
  simp only [Function.comp_apply]
  rw [spectralPartialSumK1, finiteEigenCombo_toL2K1 (I := I) (M := M) g]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← tensorResolventHilbertEigenbasisSigma_apply (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) i, ← hb_def]
  rfl

private def weightedPartial_K1SmoothRepresentativeRealization (u : TensorL2 0 1 g) (k n : ℕ) : ℝ :=
  ∑ i ∈ eigenIdxFinsetK1 (I := I) (M := M) g n,
    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((2 * k : ℕ) : ℝ) *
      (tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i) ^ 2

omit [BoundarylessManifold I M] in
private lemma weightedPartial_term_nonneg_K1SmoothRepresentativeRealization (u : TensorL2 0 1 g) (k : ℕ)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :
    0 ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((2 * k : ℕ) : ℝ) *
      (tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i) ^ 2 := by
  have hbase : 0 ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
    have := tensor_lambda_nonneg (I := I) (M := M) i
    linarith
  have hw : 0 ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((2 * k : ℕ) : ℝ) :=
    Real.rpow_nonneg hbase _
  positivity

open scoped Classical in
omit [BoundarylessManifold I M] in
private lemma toHs_spectralPartialSum_sub_K1SmoothRepresentativeRealization (u : TensorL2 0 1 g) (k : ℕ) {m n : ℕ}
    (hmn : n ≤ m) :
    SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
        (spectralPartialSumK1 (I := I) (M := M) g u m) -
      SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
        (spectralPartialSumK1 (I := I) (M := M) g u n) =
      SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
        (finiteEigenComboK1 (I := I) (M := M) g
          (eigenIdxFinsetK1 (I := I) (M := M) g m \ eigenIdxFinsetK1 (I := I) (M := M) g n)
          (fun i => tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i)) := by
  classical
  set c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ :=
    fun i => tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i with hc
  have hsub : finiteEigenComboK1 (I := I) (M := M) g (eigenIdxFinsetK1 (I := I) (M := M) g m) c -
        finiteEigenComboK1 (I := I) (M := M) g (eigenIdxFinsetK1 (I := I) (M := M) g n) c =
      finiteEigenComboK1 (I := I) (M := M) g
        (eigenIdxFinsetK1 (I := I) (M := M) g m \ eigenIdxFinsetK1 (I := I) (M := M) g n) c := by
    rw [finiteEigenCombo_eqK1, finiteEigenCombo_eqK1, finiteEigenCombo_eqK1]
    rw [Finset.sum_sdiff_eq_sub (eigenIdxFinset_monoK1 (I := I) (M := M) g hmn)]
  rw [show SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
        (spectralPartialSumK1 (I := I) (M := M) g u m) -
      SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
        (spectralPartialSumK1 (I := I) (M := M) g u n) =
      SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
        (finiteEigenComboK1 (I := I) (M := M) g (eigenIdxFinsetK1 (I := I) (M := M) g m) c -
          finiteEigenComboK1 (I := I) (M := M) g (eigenIdxFinsetK1 (I := I) (M := M) g n) c) from ?_]
  · rw [hsub]
  · rw [SmoothCcTensor.toHs, SmoothCcTensor.toHs, SmoothCcTensor.toHs]
    rw [show (⟨finiteEigenComboK1 (I := I) (M := M) g (eigenIdxFinsetK1 (I := I) (M := M) g m) c -
            finiteEigenComboK1 (I := I) (M := M) g (eigenIdxFinsetK1 (I := I) (M := M) g n) c⟩ :
          SmoothCcTensorHs g 0 1 k) =
        (⟨finiteEigenComboK1 (I := I) (M := M) g (eigenIdxFinsetK1 (I := I) (M := M) g m) c⟩ :
            SmoothCcTensorHs g 0 1 k) -
          (⟨finiteEigenComboK1 (I := I) (M := M) g (eigenIdxFinsetK1 (I := I) (M := M) g n) c⟩ :
            SmoothCcTensorHs g 0 1 k) from
      SmoothCcTensorHs.ext (by rw [SmoothCcTensorHs.toCcTensor_sub])]
    rw [UniformSpace.Completion.coe_sub]
    rfl

omit [BoundarylessManifold I M] in
private lemma weightedPartial_le_tsum_K1SmoothRepresentativeRealization (u : TensorL2 0 1 g) (k n : ℕ)
    (v : TensorHs (I := I) (M := M) g 0 1 ((2 * k : ℕ) : ℝ))
    (hv : ∀ i, v.coeff i = tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i) :
    weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n ≤ ‖v‖ ^ 2 := by
  classical
  rw [TensorHs.norm_sq_eq_tsum (I := I) (M := M) v]
  unfold weightedPartial_K1SmoothRepresentativeRealization
  have hterm : ∀ i,
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((2 * k : ℕ) : ℝ) *
        (tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i) ^ 2 =
      tensorSobolevWeight (I := I) (M := M) i ((2 * k : ℕ) : ℝ) * (v.coeff i) ^ 2 := by
    intro i
    rw [hv i, tensorSobolevWeight]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  refine Summable.sum_le_tsum _ (fun i _ => ?_) v.weighted_summable
  have hw : 0 ≤ tensorSobolevWeight (I := I) (M := M) i ((2 * k : ℕ) : ℝ) :=
    tensorSobolevWeight_nonneg (I := I) (M := M) i ((2 * k : ℕ) : ℝ)
  positivity

omit [BoundarylessManifold I M] in
private lemma weightedPartial_cauchySeq_K1SmoothRepresentativeRealization (u : TensorL2 0 1 g) (k : ℕ)
    (v : TensorHs (I := I) (M := M) g 0 1 ((2 * k : ℕ) : ℝ))
    (hv : ∀ i, v.coeff i = tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i) :
    CauchySeq (fun n => weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n) := by
  classical
  have hmono : Monotone (fun n => weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n) := by
    intro m n hmn
    unfold weightedPartial_K1SmoothRepresentativeRealization
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (eigenIdxFinset_monoK1 (I := I) (M := M) g hmn)
      (fun i _ _ => weightedPartial_term_nonneg_K1SmoothRepresentativeRealization (I := I) (M := M) g u k i)
  have hbdd : BddAbove (Set.range (fun n => weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n)) := by
    refine ⟨‖v‖ ^ 2, ?_⟩
    rintro x ⟨n, rfl⟩
    exact weightedPartial_le_tsum_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n v hv
  exact (tendsto_atTop_ciSup hmono hbdd).cauchySeq

open scoped Classical in
omit [BoundarylessManifold I M] in
private lemma finiteEigenComboHs_sdiff_normSq_K1SmoothRepresentativeRealization (u : TensorL2 0 1 g) (k : ℕ) {m n : ℕ}
    (hmn : n ≤ m) :
    ‖finiteEigenComboHsK1 (I := I) (M := M) g
        (eigenIdxFinsetK1 (I := I) (M := M) g m \ eigenIdxFinsetK1 (I := I) (M := M) g n)
        (fun i => tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i)
        ((2 * k : ℕ) : ℝ)‖ ^ 2 =
      weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k m -
        weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n := by
  classical
  rw [finiteEigenCombo_spectral_normSqK1 (I := I) (M := M) g]
  unfold weightedPartial_K1SmoothRepresentativeRealization
  rw [Finset.sum_sdiff_eq_sub (eigenIdxFinset_monoK1 (I := I) (M := M) g hmn)]

open scoped Classical in
omit [BoundarylessManifold I M] in
private lemma dist_toHs_spectralPartialSum_le_K1SmoothRepresentativeRealization (u : TensorL2 0 1 g) (k : ℕ)
    {C : ℝ} (hC :
      ∀ (F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1))
        (c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ),
        (tensorPouSobolevHsNorm (I := I) (M := M) g k
            (finiteEigenComboK1 (I := I) (M := M) g F c)).toReal ≤
          (C * (k + 1)) *
            ‖finiteEigenComboHsK1 (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖)
    {m n : ℕ} (hmn : n ≤ m) :
    dist (SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
          (spectralPartialSumK1 (I := I) (M := M) g u m))
        (SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
          (spectralPartialSumK1 (I := I) (M := M) g u n)) ≤
      (C * (k + 1)) * Real.sqrt
        (weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k m -
          weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n) := by
  classical
  rw [dist_eq_norm, toHs_spectralPartialSum_sub_K1SmoothRepresentativeRealization (I := I) (M := M) g u k hmn,
    tensorPouSobolevHilbert_norm_eq (I := I) (M := M) g k]
  set F : Finset (Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1) :=
    eigenIdxFinsetK1 (I := I) (M := M) g m \ eigenIdxFinsetK1 (I := I) (M := M) g n with hF
  set c : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ :=
    fun i => tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i with hc
  refine le_trans (hC F c) ?_
  rw [show ‖finiteEigenComboHsK1 (I := I) (M := M) g F c ((2 * k : ℕ) : ℝ)‖ =
        Real.sqrt (weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k m -
          weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n) from ?_]
  rw [← finiteEigenComboHs_sdiff_normSq_K1SmoothRepresentativeRealization (I := I) (M := M) g u k hmn, hF, hc]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

theorem spectralPartialSum_toHs_cauchyK1 (u : TensorL2 0 1 g)
    (hu : ∀ σ : ℝ, ∀ hσ : 0 ≤ σ,
      ∃ v : TensorHs (I := I) (M := M) g 0 1 σ,
        tensorHsToL2 (I := I) (M := M) (g := g) (r := 0) (s := 1)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) hσ v = u)
    (k : ℕ) :
    CauchySeq (fun n => SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
      (spectralPartialSumK1 (I := I) (M := M) g u n)) := by
  classical
  obtain ⟨C, hC_nn, hC⟩ := eigenSpan_pouHs_le_spectralK1 (I := I) (M := M) g k
  obtain ⟨v, hv_eq⟩ := hu ((2 * k : ℕ) : ℝ) (by positivity)
  have hv_coeff : ∀ i, v.coeff i = tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1) u i := by
    intro i
    have := tensorHsToL2_tensorL2Coeff (I := I) (M := M)
      (h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1)
      (show (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) by positivity) v i
    rw [hv_eq] at this
    exact this.symm
  have hwcauchy := weightedPartial_cauchySeq_K1SmoothRepresentativeRealization (I := I) (M := M) g u k v hv_coeff
  set Ck : ℝ := C * (k + 1) with hCk
  have hCk_pos : 0 < Ck + 1 := by positivity
  rw [Metric.cauchySeq_iff'] at hwcauchy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hwcauchy ((ε / (Ck + 1)) ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hbound := dist_toHs_spectralPartialSum_le_K1SmoothRepresentativeRealization (I := I) (M := M) g u k hC hn
  have hwlt : weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n -
      weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k N < (ε / (Ck + 1)) ^ 2 := by
    have := hN n hn
    rw [Real.dist_eq] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hwnn : 0 ≤ weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n -
      weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k N := by
    have hmono : weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k N ≤
        weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n := by
      unfold weightedPartial_K1SmoothRepresentativeRealization
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (eigenIdxFinset_monoK1 (I := I) (M := M) g hn)
        (fun i _ _ => weightedPartial_term_nonneg_K1SmoothRepresentativeRealization (I := I) (M := M) g u k i)
    linarith
  calc dist (SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
            (spectralPartialSumK1 (I := I) (M := M) g u n))
          (SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) k
            (spectralPartialSumK1 (I := I) (M := M) g u N))
      ≤ Ck * Real.sqrt
          (weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n -
            weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k N) := hbound
    _ < ε := by
        have hsqrt : Real.sqrt
            (weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n -
              weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k N) < ε / (Ck + 1) := by
          rw [show ε / (Ck + 1) = Real.sqrt ((ε / (Ck + 1)) ^ 2) from
            (Real.sqrt_sq (by positivity)).symm]
          exact Real.sqrt_lt_sqrt hwnn hwlt
        have hCk_nn : 0 ≤ Ck := by positivity
        calc Ck * Real.sqrt
              (weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k n -
                weightedPartial_K1SmoothRepresentativeRealization (I := I) (M := M) g u k N)
            ≤ Ck * (ε / (Ck + 1)) := by
                apply mul_le_mul_of_nonneg_left (le_of_lt hsqrt) hCk_nn
          _ < ε := by
                rw [mul_div_assoc']
                rw [div_lt_iff₀ hCk_pos]
                nlinarith [hε, hCk_nn]

theorem spectralSmoothRealizesAsSmooth_holdsK1 :
    SpectralSmoothRealizesAsSmooth (I := I) (M := M) g 0 1 := by
  classical
  intro u hu
  have hcauchy : ∀ k : ℕ,
      CauchySeq (fun n => SmoothCcTensor.toHs (g := g) (r := 0) (s := 1) (2 * k)
        (spectralPartialSumK1 (I := I) (M := M) g u n)) :=
    fun k => spectralPartialSum_toHs_cauchyK1 (I := I) (M := M) g u hu (2 * k)
  obtain ⟨T, hT⟩ :=
    smoothCcTensor_limit_of_allOrders_toHs_cauchy (I := I) (M := M) g 0 1 u
      (fun n => spectralPartialSumK1 (I := I) (M := M) g u n) hcauchy
      (spectralPartialSum_toL2_tendstoK1 (I := I) (M := M) g u)
  exact ⟨T, hT⟩

theorem exists_smooth_covariant_two_tensor_representative_of_duhamel_smoothingK1
    {t : ℝ} (ht : 0 ≤ t)
    (φ : TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 → ℝ → ℝ)
    (hφ : ∀ i, Continuous (φ i))
    (hsmooth : ∀ c : ℝ, 0 ≤ c →
      Summable (fun i : TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g 0 1 =>
        tensorSobolevWeight (I := I) (M := M) i c *
          ∫ q in (0 : ℝ)..t, (φ i q) ^ 2)) :
    ∃ T : SmoothCcTensor g 0 1,
      ∀ i, tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 1)
          (T : TensorL2 0 1 g) i =
        perModeConvolution (TensorHeatEquation.TensorEigenIdx.lambda (I := I) (M := M) i)
          (φ i) t :=
  exists_smooth_tensor_representative_of_duhamel_smoothing
    (I := I) (M := M) ht
    (spectralSmoothRealizesAsSmooth_holdsK1 (I := I) (M := M) (g := g))
    φ hφ hsmooth

end PortDGSmoothRepresentativeRealization

open Analysis

section PortTensorTwoFormCurvaturePotential
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance twoFormFiberFiniteDimensional_K1TensorTwoFormCurvaturePotential (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private def tensorPotentialAt_K1TensorTwoFormCurvaturePotential (g : SmoothRiemannianMetric I M) (x : M) :
    TensorRSSpace 0 1 I x →L[ℝ] TensorRSSpace 0 1 I x := by
  let ev : TensorRSSpace 0 1 I x →ₗ[ℝ] (TangentSpace I x [×1]→L[ℝ] ℝ) :=
    { toFun := fun S => S (ContinuousMultilinearMap.constOfIsEmpty ℝ _ (1 : ℝ))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let emb : (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) →ₗ[ℝ] TensorRSSpace 0 1 I x :=
    { toFun := fun α =>
        (MixedSection.eval₀ (F := E) (E := TangentSpace I) x).smulRight α.toContinuousMultilinearMap
      map_add' α β := by
        ext D v
        exact smul_add (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) (α v) (β v)
      map_smul' c α := by
        ext D v
        exact smul_comm (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) c (α v) }
  exact LinearMap.toContinuousLinearMap
    (emb.comp ((oneFormRicciPotential g x).toLinearMap.comp
      (ContinuousMultilinearMap.alternatizationCLM.toLinearMap.comp ev)))

private theorem tensorPotentialAt_contMDiff_K1TensorTwoFormCurvaturePotential (g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 1 ℝ E →L[ℝ] TensorRSModel 0 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 0 1 ℝ E →L[ℝ] TensorRSModel 0 1 ℝ E)
        (E := fun z : M => TensorRSSpace 0 1 I z →L[ℝ] TensorRSSpace 0 1 I z)
        x (tensorPotentialAt_K1TensorTwoFormCurvaturePotential g x)) := by
  apply Realization.contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := TensorRSModel 0 1 ℝ E) (V₁ := fun x : M => TensorRSSpace 0 1 I x)
    (F₂ := TensorRSModel 0 1 ℝ E) (V₂ := fun x : M => TensorRSSpace 0 1 I x)
  intro S
  exact (MixedSection.fromMultilinearSection ∞
    (AlternatingSection.toMultilinearSection
      (smoothOneFormRicciPotential g
        ((MixedSection.toMultilinearSection ∞ S).alternatization)))).contMDiff


/-- The actual smooth tensor endomorphism induced by the two-form curvature potential. -/
def metricTensorOneFormRicciPotential (g : SmoothRiemannianMetric I M) :
    Cₛ^∞⟮I; TensorRSModel 0 1 ℝ E →L[ℝ] TensorRSModel 0 1 ℝ E,
      (fun x : M => TensorRSSpace 0 1 I x →L[ℝ] TensorRSSpace 0 1 I x)⟯ :=
  ⟨tensorPotentialAt_K1TensorTwoFormCurvaturePotential g, tensorPotentialAt_contMDiff_K1TensorTwoFormCurvaturePotential g⟩

/-- The pointwise field uses the normalized alternating projection and the actual metric potential. -/
@[simp] theorem metricTensorOneFormCurvaturePotential_apply
    (g : SmoothRiemannianMetric I M) (x : M) (S : TensorRSSpace 0 1 I x) :
    metricTensorOneFormRicciPotential g x S =
      (MixedSection.eval₀ (𝕜 := ℝ) (F := E) (E := TangentSpace I) x).smulRight
        (show Tensor0SSpace 1 I x from
          (oneFormRicciPotential g x
            (ContinuousMultilinearMap.alternatizationCLM
              (S (ContinuousMultilinearMap.constOfIsEmpty ℝ _ (1 : ℝ))))).toContinuousMultilinearMap) :=
  rfl

end PortTensorTwoFormCurvaturePotential


section PortTwoFormCurvaturePotentialL2
open Bundle Manifold MeasureTheory
open scoped Manifold Topology ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance twoFormFiberFiniteDimensional_K1TwoFormCurvaturePotentialL2 (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M]

private def smoothTensorPotential_K1TwoFormCurvaturePotentialL2 (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 1 →ₗ[ℝ] SmoothCcTensor g 0 1 :=
  (smoothFormToTensor g).comp
    ((smoothOneFormRicciPotential g).comp (smoothTensorAlternatingForm g))

private theorem smoothTensorPotential_toSection_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 1) (x : M) :
    (smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S).toSection x = metricTensorOneFormRicciPotential g x (S.toSection x) := rfl

private theorem smoothTensorPotential_projection_left_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 1) :
    smoothAlternatingProjection g 1 (smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S) = smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S := by
  exact smoothAlternatingProjection_smoothFormToTensor g 1 _

private theorem smoothTensorPotential_projection_right_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 1) :
    smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g (smoothAlternatingProjection g 1 S) = smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S := by
  rw [← smoothFormToTensor_smoothTensorAlternatingForm g 1 S]
  simp only [smoothTensorPotential_K1TwoFormCurvaturePotentialL2, LinearMap.comp_apply,
    smoothTensorAlternatingForm_smoothFormToTensor]

private theorem smoothTensorPotential_form_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g (smoothFormToTensor g α) =
      smoothFormToTensor g (smoothOneFormRicciPotential g α) := by
  simp only [smoothTensorPotential_K1TwoFormCurvaturePotentialL2, LinearMap.comp_apply,
    smoothTensorAlternatingForm_smoothFormToTensor]

private theorem smoothTensorPotential_norm_le_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (x : M) (v : TensorRSSpace 0 1 I x),
      riemannianFiberNormSq g 0 1 x (metricTensorOneFormRicciPotential g x v) ≤
        C * riemannianFiberNormSq g 0 1 x v)
    (S : SmoothCcTensor g 0 1) :
    ‖smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S‖ ≤ Real.sqrt C * ‖S‖ := by
  have hnorm (T : SmoothCcTensor g 0 1) :
      ‖T‖ ^ 2 = ∫ x, tensorInnerPointwise g 0 1 x (T.toFun x) (T.toFun x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [← real_inner_self_eq_norm_sq, SmoothCcTensor.inner_def]
    rfl
  have hsquare : ‖smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S‖ ^ 2 ≤ C * ‖S‖ ^ 2 := by
    rw [hnorm, hnorm, ← integral_const_mul]
    refine integral_mono (SmoothCcTensor.integrable_inner_cross _ _)
      ((SmoothCcTensor.integrable_inner_cross S S).const_mul C) ?_
    intro x
    have h := hbound x (S.toSection x)
    simp only [riemannianFiberNormSq_eq_tensorInnerPointwise] at h
    simpa only [SmoothCcTensor.toFun_apply, smoothTensorPotential_toSection_K1TwoFormCurvaturePotentialL2] using h
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg S))
  simpa only [mul_pow, Real.sq_sqrt hC] using hsquare

private local instance tensorPotential_riemannianNorm_K1TwoFormCurvaturePotentialL2
    [h : Bundle.RiemannianBundle (fun x : M => TensorRSSpace 0 1 I x)] (x : M) :
    NormedAddCommGroup (TensorRSSpace 0 1 I x) :=
  (h.g.toCore x).toNormedAddCommGroupOfTopology
    (h.g.continuousAt x) (h.g.isVonNBounded x)

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
private theorem tensorPotential_bound_K1TwoFormCurvaturePotentialL2 (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (v : TensorRSSpace 0 1 I x),
      riemannianFiberNormSq g 0 1 x (metricTensorOneFormRicciPotential g x v) ≤
        C * riemannianFiberNormSq g 0 1 x v := by
  let : Bundle.RiemannianBundle (fun x : M => TensorRSSpace 0 1 I x) :=
    tensorRSRiemannianBundle g 0 1
  have hcont : Continuous (fun x : M => ‖metricTensorOneFormRicciPotential g x‖) :=
    (metricTensorOneFormRicciPotential g).contMDiff.continuous.hom_bundle_opNorm
  obtain ⟨C, hC⟩ := (isCompact_range (hcont.pow 2)).bddAbove
  have hself (x : M) (v : TensorRSSpace 0 1 I x) :
      riemannianFiberNormSq g 0 1 x v = ‖v‖ ^ 2 := by
    rw [riemannianFiberNormSq_eq_tensorInnerPointwise,
      ← DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM_apply]
    change (inner ℝ v v : ℝ) = ‖v‖ ^ 2
    exact real_inner_self_eq_norm_sq v
  refine ⟨max C 0, le_max_right _ _, fun x v => ?_⟩
  rw [hself, hself]
  calc
    ‖metricTensorOneFormRicciPotential g x v‖ ^ 2 ≤ (‖metricTensorOneFormRicciPotential g x‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((metricTensorOneFormRicciPotential g x).le_opNorm v) 2
    _ = ‖metricTensorOneFormRicciPotential g x‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
    _ ≤ max C 0 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ((hC (Set.mem_range_self x)).trans (le_max_left _ _))
        (sq_nonneg _)

private def smoothTensorPotentialCLM_K1TwoFormCurvaturePotentialL2 (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 1 →L[ℝ] SmoothCcTensor g 0 1 :=
  (smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g).mkContinuous (Real.sqrt (tensorPotential_bound_K1TwoFormCurvaturePotentialL2 g).choose)
    (smoothTensorPotential_norm_le_K1TwoFormCurvaturePotentialL2 g (tensorPotential_bound_K1TwoFormCurvaturePotentialL2 g).choose_spec.1
      (tensorPotential_bound_K1TwoFormCurvaturePotentialL2 g).choose_spec.2)

/-- The bounded tensor L² extension of the actual two-form curvature potential,
zero on the orthogonal complement of the alternating range. -/
def tensorL2OneFormCurvaturePotential (g : SmoothRiemannianMetric I M) :
    TensorL2 0 1 g →L[ℝ] TensorL2 0 1 g :=
  (smoothTensorPotentialCLM_K1TwoFormCurvaturePotentialL2 g).completion

private theorem tensorL2TwoFormCurvaturePotential_coe_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 1) :
    tensorL2OneFormCurvaturePotential g (S : TensorL2 0 1 g) =
      (smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S : TensorL2 0 1 g) :=
  ContinuousLinearMap.completion_apply_coe (smoothTensorPotentialCLM_K1TwoFormCurvaturePotentialL2 g) S

/-- The completed operator agrees with the geometric potential on actual smooth forms. -/
@[simp] theorem tensorL2OneFormCurvaturePotential_smoothFormToTensor
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    tensorL2OneFormCurvaturePotential g (smoothFormToTensor g α : TensorL2 0 1 g) =
      (smoothFormToTensor g (smoothOneFormRicciPotential g α) : TensorL2 0 1 g) := by
  rw [tensorL2TwoFormCurvaturePotential_coe_K1TwoFormCurvaturePotentialL2, smoothTensorPotential_form_K1TwoFormCurvaturePotentialL2]

/-- The curvature potential takes values in the alternating tensor range. -/
theorem tensorL2OneFormCurvaturePotential_projection_left
    (g : SmoothRiemannianMetric I M) :
    (tensorL2AlternatingProjection g 1).comp (tensorL2OneFormCurvaturePotential g) =
      tensorL2OneFormCurvaturePotential g := by
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((tensorL2AlternatingProjection g 1).continuous.comp
        (tensorL2OneFormCurvaturePotential g).continuous)
      (tensorL2OneFormCurvaturePotential g).continuous
  | ih S =>
    simp only [ContinuousLinearMap.comp_apply, tensorL2TwoFormCurvaturePotential_coe_K1TwoFormCurvaturePotentialL2,
      tensorL2AlternatingProjection_coe, smoothTensorPotential_projection_left_K1TwoFormCurvaturePotentialL2]

/-- The curvature potential vanishes on the orthogonal complement of alternating tensors. -/
theorem tensorL2OneFormCurvaturePotential_projection_right
    (g : SmoothRiemannianMetric I M) :
    (tensorL2OneFormCurvaturePotential g).comp (tensorL2AlternatingProjection g 1) =
      tensorL2OneFormCurvaturePotential g := by
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((tensorL2OneFormCurvaturePotential g).continuous.comp
        (tensorL2AlternatingProjection g 1).continuous)
      (tensorL2OneFormCurvaturePotential g).continuous
  | ih S =>
    simp only [ContinuousLinearMap.comp_apply, tensorL2TwoFormCurvaturePotential_coe_K1TwoFormCurvaturePotentialL2,
      tensorL2AlternatingProjection_coe, smoothTensorPotential_projection_right_K1TwoFormCurvaturePotentialL2]

omit [T2Space M] in
private theorem smoothFormToTensor_inner_pointwise_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M 1) (x : M) :
    tensorInnerPointwise g 0 1 x ((smoothFormToTensor g α).toFun x)
      ((smoothFormToTensor g β).toFun x) =
      inner0S g x 1 ((α x).toContinuousMultilinearMap : Tensor0SSpace 1 I x)
        ((β x).toContinuousMultilinearMap : Tensor0SSpace 1 I x) := by
  have hu : MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := rfl
  have heval (γ : DifferentialForm I M 1) :
      (smoothFormToTensor g γ).toSection x (unitZeroSec (I := I) (M := M) x) =
        (γ x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (γ x) v = (γ x) v
    rw [hu, one_smul]
  rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
    tensorInnerPointwise_eq_inner0S, heval, heval]

private theorem smoothFormPotential_inner_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M 1) :
    ⟪smoothFormToTensor g (smoothOneFormRicciPotential g α), smoothFormToTensor g β⟫_ℝ =
      ⟪smoothFormToTensor g α, smoothFormToTensor g (smoothOneFormRicciPotential g β)⟫_ℝ := by
  rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  unfold tensorL2Inner
  apply integral_congr_ae
  filter_upwards [] with x
  rw [smoothFormToTensor_inner_pointwise_K1TwoFormCurvaturePotentialL2, smoothFormToTensor_inner_pointwise_K1TwoFormCurvaturePotentialL2]
  exact oneFormRicciPotential_isSymmetric g x (α x) (β x)

private theorem smoothAlternatingProjection_inner_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 1) :
    ⟪smoothAlternatingProjection g 1 S, T⟫_ℝ =
      ⟪S, smoothAlternatingProjection g 1 T⟫_ℝ := by
  have h := (tensorL2AlternatingProjection_isStarProjection g 1).isSelfAdjoint.isSymmetric
    (S : TensorL2 0 1 g) (T : TensorL2 0 1 g)
  simpa only [ContinuousLinearMap.coe_coe, tensorL2AlternatingProjection_coe,
    UniformSpace.Completion.inner_coe] using h

private theorem smoothTensorPotential_inner_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 1) :
    ⟪smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S, T⟫_ℝ = ⟪S, smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g T⟫_ℝ := by
  calc
    ⟪smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S, T⟫_ℝ =
        ⟪smoothAlternatingProjection g 1 (smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S), T⟫_ℝ := by
      rw [smoothTensorPotential_projection_left_K1TwoFormCurvaturePotentialL2]
    _ = ⟪smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g S, smoothAlternatingProjection g 1 T⟫_ℝ :=
      smoothAlternatingProjection_inner_K1TwoFormCurvaturePotentialL2 g _ _
    _ = ⟪smoothAlternatingProjection g 1 S, smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g T⟫_ℝ := by
      rw [← smoothFormToTensor_smoothTensorAlternatingForm g 1 S,
        ← smoothFormToTensor_smoothTensorAlternatingForm g 1 T]
      exact smoothFormPotential_inner_K1TwoFormCurvaturePotentialL2 g _ _
    _ = ⟪S, smoothAlternatingProjection g 1 (smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g T)⟫_ℝ :=
      smoothAlternatingProjection_inner_K1TwoFormCurvaturePotentialL2 g _ _
    _ = ⟪S, smoothTensorPotential_K1TwoFormCurvaturePotentialL2 g T⟫_ℝ := by
      rw [smoothTensorPotential_projection_left_K1TwoFormCurvaturePotentialL2]

/-- The bounded L² curvature-potential realization is symmetric. -/
theorem tensorL2OneFormCurvaturePotential_isSymmetric
    (g : SmoothRiemannianMetric I M) : (tensorL2OneFormCurvaturePotential g).IsSymmetric := by
  intro u v
  refine UniformSpace.Completion.induction_on₂ u v ?_ ?_
  · exact isClosed_eq
      (((tensorL2OneFormCurvaturePotential g).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner
        ((tensorL2OneFormCurvaturePotential g).continuous.comp continuous_snd))
  · intro S T
    simpa only [ContinuousLinearMap.coe_coe, tensorL2TwoFormCurvaturePotential_coe_K1TwoFormCurvaturePotentialL2,
      UniformSpace.Completion.inner_coe] using smoothTensorPotential_inner_K1TwoFormCurvaturePotentialL2 g S T

private theorem tensorPotential_mapsTo_K1TwoFormCurvaturePotentialL2
    (g : SmoothRiemannianMetric I M) :
    ∀ x ∈ (tensorL2AlternatingProjection g 1).range,
      tensorL2OneFormCurvaturePotential g x ∈ (tensorL2AlternatingProjection g 1).range := by
  intro x _
  refine ⟨tensorL2OneFormCurvaturePotential g x, ?_⟩
  exact congrArg (fun A : TensorL2 0 1 g →L[ℝ] TensorL2 0 1 g => A x)
    (tensorL2OneFormCurvaturePotential_projection_left g)

/-- The actual bounded curvature potential on the canonical alternating L² range. -/
def alternatingL2OneFormCurvaturePotential (g : SmoothRiemannianMetric I M) :
    (tensorL2AlternatingProjection g 1).range →L[ℝ]
      (tensorL2AlternatingProjection g 1).range :=
  (tensorL2OneFormCurvaturePotential g).restrict (tensorPotential_mapsTo_K1TwoFormCurvaturePotentialL2 g)

@[simp] theorem alternatingL2OneFormCurvaturePotential_coe
    (g : SmoothRiemannianMetric I M) (u : (tensorL2AlternatingProjection g 1).range) :
    (alternatingL2OneFormCurvaturePotential g u : TensorL2 0 1 g) =
      tensorL2OneFormCurvaturePotential g (u : TensorL2 0 1 g) := rfl

/-- The range restriction commutes with its canonical subtype inclusion. -/
theorem alternatingL2OneFormCurvaturePotential_subtypeL
    (g : SmoothRiemannianMetric I M) :
    (tensorL2AlternatingProjection g 1).range.subtypeL.comp
        (alternatingL2OneFormCurvaturePotential g) =
      (tensorL2OneFormCurvaturePotential g).comp
        (tensorL2AlternatingProjection g 1).range.subtypeL := by
  ext u
  rfl

/-- Symmetry is preserved on the actual alternating L² space. -/
theorem alternatingL2OneFormCurvaturePotential_isSymmetric
    (g : SmoothRiemannianMetric I M) :
    (alternatingL2OneFormCurvaturePotential g).IsSymmetric := by
  intro u v
  exact tensorL2OneFormCurvaturePotential_isSymmetric g (u : TensorL2 0 1 g) (v : TensorL2 0 1 g)

end PortTwoFormCurvaturePotentialL2


section PortTwoFormCurvaturePotentialHs
open Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

omit [I.Boundaryless] in
private theorem potential_apply_smooth_tensor_K1TwoFormCurvaturePotentialHs (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 1) :
    tensorL2OneFormCurvaturePotential g (S : TensorL2 0 1 g) =
      (homTensorRSFieldApply g 0 1 1 (metricTensorOneFormRicciPotential g) S :
        TensorL2 0 1 g) := by
  have hS : homTensorRSFieldApply g 0 1 1 (metricTensorOneFormRicciPotential g) S =
      smoothFormToTensor g (smoothOneFormRicciPotential g (smoothTensorAlternatingForm g S)) := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    rfl
  rw [hS]
  have hP := congrArg (fun L : TensorL2 0 1 g →L[ℝ] TensorL2 0 1 g => L S)
    (tensorL2OneFormCurvaturePotential_projection_right g)
  rw [ContinuousLinearMap.comp_apply, tensorL2AlternatingProjection_coe,
    ← smoothFormToTensor_smoothTensorAlternatingForm g 1 S,
    tensorL2OneFormCurvaturePotential_smoothFormToTensor] at hP
  exact hP.symm

variable [NeZero (Module.finrank ℝ E)]

/-- The same geometric curvature potential acts at each integer spectral
Sobolev level, with its bound derived from the smooth metric field. -/
def tensorHsOneFormCurvaturePotential (g : SmoothRiemannianMetric I M) (n : ℕ) :
    TensorHs g 0 1 (n : ℝ) →L[ℝ] TensorHs g 0 1 (n : ℝ) :=
  homTensorRSFieldHs g 1 1 n (metricTensorOneFormRicciPotential g)

/-- Agreement with the actual smooth two-form curvature action. -/
@[simp] theorem tensorHsOneFormCurvaturePotential_smoothFormToTensor
    (g : SmoothRiemannianMetric I M) (n : ℕ) (α : DifferentialForm I M 1) :
    tensorHsOneFormCurvaturePotential g n
        (ccTensorToHs g 1 (n : ℝ) (smoothFormToTensor g α)) =
      ccTensorToHs g 1 (n : ℝ) (smoothFormToTensor g (smoothOneFormRicciPotential g α)) := by
  calc
    _ = ccTensorToHs g 1 (n : ℝ)
        (homTensorRSFieldApply g 0 1 1 (metricTensorOneFormRicciPotential g)
          (smoothFormToTensor g α)) :=
      homTensorRSFieldHs_ccTensorToHs g 1 1 n
        (metricTensorOneFormRicciPotential g) (smoothFormToTensor g α)
    _ = _ := by
      congr 1
      apply SmoothCcTensor.ext
      apply ContMDiffSection.ext
      intro x
      change (smoothFormToTensor g
        (smoothOneFormRicciPotential g
          (smoothTensorAlternatingForm g (smoothFormToTensor g α)))).toSection x = _
      rw [smoothTensorAlternatingForm_smoothFormToTensor]

/-- The completed Sobolev action has the original L² action as its realization. -/
theorem tensorHsOneFormCurvaturePotential_toL2
    (g : SmoothRiemannianMetric I M) (n : ℕ) :
    (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
        (by positivity : (0 : ℝ) ≤ n)).comp (tensorHsOneFormCurvaturePotential g n) =
      (tensorL2OneFormCurvaturePotential g).comp
        (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
          (by positivity : (0 : ℝ) ≤ n)) := by
  ext u
  let J := tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1)
    (by positivity : (0 : ℝ) ≤ n)
  refine (ccToHsLin_dense g 1 (by positivity : (0 : ℝ) ≤ n)).induction_on u ?_ ?_
  · exact isClosed_eq (J.continuous.comp (tensorHsOneFormCurvaturePotential g n).continuous)
      ((tensorL2OneFormCurvaturePotential g).continuous.comp J.continuous)
  intro S
  have hcore : tensorHsOneFormCurvaturePotential g n (ccTensorToHs g 1 (n : ℝ) S) =
      ccTensorToHs g 1 (n : ℝ)
        (homTensorRSFieldApply g 0 1 1 (metricTensorOneFormRicciPotential g) S) :=
    homTensorRSFieldHs_ccTensorToHs g 1 1 n (metricTensorOneFormRicciPotential g) S
  change J (tensorHsOneFormCurvaturePotential g n (ccTensorToHs g 1 (n : ℝ) S)) =
    tensorL2OneFormCurvaturePotential g (J (ccTensorToHs g 1 (n : ℝ) S))
  rw [hcore]
  simp only [J, tensorHsToL2_ccTensorToHs, SmoothCcTensor.toL2_apply,
    potential_apply_smooth_tensor_K1TwoFormCurvaturePotentialHs]

/-- Sobolev inclusion commutes with the fixed geometric potential. -/
theorem tensorHsInclusion_oneFormCurvaturePotential
    (g : SmoothRiemannianMetric I M) {n m : ℕ} (h : n ≤ m)
    (u : TensorHs g 0 1 (m : ℝ)) :
    tensorHsInclusion (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))
        (tensorHsOneFormCurvaturePotential g m u) =
      tensorHsOneFormCurvaturePotential g n
        (tensorHsInclusion (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ)) u) :=
  tensorHsInclusion_homTensorRSFieldHs g 1 1 h (metricTensorOneFormRicciPotential g) u

end PortTwoFormCurvaturePotentialHs


section PortTwoFormCurvatureResolvent
open Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

variable (g : SmoothRiemannianMetric I M)

/-- The alternating H¹ solution at the canonical coercive curvature shift. -/
def oneFormCurvatureShiftedSolution :
    (tensorL2AlternatingProjection g 1).range →L[ℝ]
      (tensorH1AlternatingProjection g 1).range :=
  shiftedPotentialSolution (alternatingTensorInclusion g 1)
    (alternatingL2OneFormCurvaturePotential g) le_rfl

/-- The actual weak equation on the alternating energy space. -/
theorem oneFormCurvatureShiftedSolution_spec
    (f : (tensorL2AlternatingProjection g 1).range)
    (v : (tensorH1AlternatingProjection g 1).range) :
    ⟪oneFormCurvatureShiftedSolution g f, v⟫ +
        ⟪alternatingL2OneFormCurvaturePotential g
          (alternatingTensorInclusion g 1 (oneFormCurvatureShiftedSolution g f)),
          alternatingTensorInclusion g 1 v⟫ +
        ‖alternatingL2OneFormCurvaturePotential g‖ *
          ⟪alternatingTensorInclusion g 1 (oneFormCurvatureShiftedSolution g f),
            alternatingTensorInclusion g 1 v⟫ =
      ⟪f, alternatingTensorInclusion g 1 v⟫ := by
  simpa only [oneFormCurvatureShiftedSolution, shiftedPotentialForm_apply,
    add_sub_cancel_right] using
    shiftedPotentialSolution_spec (alternatingTensorInclusion g 1)
      (alternatingL2OneFormCurvaturePotential g) le_rfl f v

/-- The weak equation determines the alternating energy solution uniquely. -/
theorem oneFormCurvatureShiftedSolution_unique
    (f : (tensorL2AlternatingProjection g 1).range)
    (u : (tensorH1AlternatingProjection g 1).range)
    (hu : ∀ v : (tensorH1AlternatingProjection g 1).range,
      ⟪u, v⟫ +
          ⟪alternatingL2OneFormCurvaturePotential g (alternatingTensorInclusion g 1 u),
            alternatingTensorInclusion g 1 v⟫ +
          ‖alternatingL2OneFormCurvaturePotential g‖ *
            ⟪alternatingTensorInclusion g 1 u, alternatingTensorInclusion g 1 v⟫ =
        ⟪f, alternatingTensorInclusion g 1 v⟫) :
    u = oneFormCurvatureShiftedSolution g f := by
  apply shiftedPotentialSolution_unique
  intro v
  simpa only [shiftedPotentialForm_apply, add_sub_cancel_right] using hu v

private theorem inner_projection_of_mem_range_K1TwoFormCurvatureResolvent
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (P : X →L[ℝ] X) (hP : IsStarProjection P) {u : X} (hu : u ∈ P.range) (v : X) :
    ⟪u, P v⟫ = ⟪u, v⟫ := by
  obtain ⟨w, rfl⟩ := hu
  have hi : P (P w) = P w := congrArg (fun A : X →L[ℝ] X => A w) hP.isIdempotentElem
  have hs := hP.isSelfAdjoint.isSymmetric (P w) v
  simpa only [ContinuousLinearMap.coe_coe, hi] using hs.symm

/-- Orthogonal antisymmetrization extends the weak equation to every tensor test. -/
theorem oneFormCurvatureShiftedSolution_tensor_spec
    (f : (tensorL2AlternatingProjection g 1).range) (v : TensorH1Compl g 0 1) :
    let u : TensorH1Compl g 0 1 := oneFormCurvatureShiftedSolution g f
    ⟪u, v⟫ +
        ⟪tensorL2OneFormCurvaturePotential g (TensorH1ComplToTensorL2 g 0 1 u),
          TensorH1ComplToTensorL2 g 0 1 v⟫ +
        ‖alternatingL2OneFormCurvaturePotential g‖ *
          ⟪TensorH1ComplToTensorL2 g 0 1 u, TensorH1ComplToTensorL2 g 0 1 v⟫ =
      ⟪(f : TensorL2 0 1 g), TensorH1ComplToTensorL2 g 0 1 v⟫ := by
  let u := oneFormCurvatureShiftedSolution g f
  have h := oneFormCurvatureShiftedSolution_spec g f
    ((tensorH1AlternatingProjection g 1).rangeRestrict v)
  change ⟪(u : TensorH1Compl g 0 1), tensorH1AlternatingProjection g 1 v⟫ +
      ⟪tensorL2OneFormCurvaturePotential g
          (TensorH1ComplToTensorL2 g 0 1 (u : TensorH1Compl g 0 1)),
        TensorH1ComplToTensorL2 g 0 1 (tensorH1AlternatingProjection g 1 v)⟫ +
      ‖alternatingL2OneFormCurvaturePotential g‖ *
        ⟪TensorH1ComplToTensorL2 g 0 1 (u : TensorH1Compl g 0 1),
          TensorH1ComplToTensorL2 g 0 1 (tensorH1AlternatingProjection g 1 v)⟫ =
    ⟪(f : TensorL2 0 1 g),
      TensorH1ComplToTensorL2 g 0 1 (tensorH1AlternatingProjection g 1 v)⟫ at h
  have hc : TensorH1ComplToTensorL2 g 0 1 (tensorH1AlternatingProjection g 1 v) =
      tensorL2AlternatingProjection g 1 (TensorH1ComplToTensorL2 g 0 1 v) :=
    congrArg (fun A : TensorH1Compl g 0 1 →L[ℝ] TensorL2 0 1 g => A v)
      (tensorAlternatingProjection_inclusion g 1)
  rw [hc, inner_projection_of_mem_range_K1TwoFormCurvatureResolvent _ (tensorH1AlternatingProjection_isStarProjection g 1)
    u.property v] at h
  have hj : TensorH1ComplToTensorL2 g 0 1 (u : TensorH1Compl g 0 1) ∈
      (tensorL2AlternatingProjection g 1).range :=
    (alternatingTensorInclusion g 1 u).property
  have hW : tensorL2OneFormCurvaturePotential g
      (TensorH1ComplToTensorL2 g 0 1 (u : TensorH1Compl g 0 1)) ∈
      (tensorL2AlternatingProjection g 1).range :=
    (alternatingL2OneFormCurvaturePotential g (alternatingTensorInclusion g 1 u)).property
  rw [inner_projection_of_mem_range_K1TwoFormCurvatureResolvent _ (tensorL2AlternatingProjection_isStarProjection g 1) hW,
    inner_projection_of_mem_range_K1TwoFormCurvatureResolvent _ (tensorL2AlternatingProjection_isStarProjection g 1) hj,
    inner_projection_of_mem_range_K1TwoFormCurvatureResolvent _ (tensorL2AlternatingProjection_isStarProjection g 1) f.property] at h
  exact h

/-- The weak solution is the actual rough tensor resolvent of its adjusted right side. -/
theorem oneFormCurvatureShiftedSolution_eq_tensorResolvent
    (f : (tensorL2AlternatingProjection g 1).range) :
    let u : TensorH1Compl g 0 1 := oneFormCurvatureShiftedSolution g f
    u = tensorResolvent g 0 1
      ((f : TensorL2 0 1 g) -
        tensorL2OneFormCurvaturePotential g (TensorH1ComplToTensorL2 g 0 1 u) -
        ‖alternatingL2OneFormCurvaturePotential g‖ • TensorH1ComplToTensorL2 g 0 1 u) := by
  apply ext_inner_right ℝ
  intro v
  rw [tensorResolvent_inner_eq_lpFunctional,
    real_inner_comm _ (TensorH1ComplToTensorL2 g 0 1 v)]
  simp only [inner_sub_left, inner_smul_left, conj_trivial]
  have h := oneFormCurvatureShiftedSolution_tensor_spec g f v
  dsimp only at h ⊢
  linarith

/-- The shifted variational curvature resolvent on the actual alternating L² space. -/
def oneFormCurvatureShiftedResolvent :
    (tensorL2AlternatingProjection g 1).range →L[ℝ]
      (tensorL2AlternatingProjection g 1).range :=
  (alternatingTensorInclusion g 1).comp (oneFormCurvatureShiftedSolution g)

/-- The ambient resolvent is the canonical inclusion of its energy solution. -/
theorem oneFormCurvatureShiftedResolvent_eq :
    oneFormCurvatureShiftedResolvent g =
      (alternatingTensorInclusion g 1).comp (oneFormCurvatureShiftedSolution g) := rfl

/-- Symmetry of the actual potential yields a self-adjoint resolvent. -/
theorem oneFormCurvatureShiftedResolvent_isSelfAdjoint :
    IsSelfAdjoint (oneFormCurvatureShiftedResolvent g) :=
  shiftedPotentialResolvent_isSelfAdjoint (alternatingTensorInclusion g 1)
    (alternatingL2OneFormCurvaturePotential g)
    (alternatingL2OneFormCurvaturePotential_isSymmetric g) le_rfl

/-- The shifted curvature resolvent is positive. -/
theorem oneFormCurvatureShiftedResolvent_inner_nonneg
    (f : (tensorL2AlternatingProjection g 1).range) :
    0 ≤ ⟪f, oneFormCurvatureShiftedResolvent g f⟫ :=
  shiftedPotentialResolvent_inner_nonneg (alternatingTensorInclusion g 1)
    (alternatingL2OneFormCurvaturePotential g) le_rfl f

/-- Density of the actual inclusion makes the shifted resolvent injective. -/
theorem oneFormCurvatureShiftedResolvent_injective :
    Function.Injective (oneFormCurvatureShiftedResolvent g) :=
  shiftedPotentialResolvent_injective (alternatingTensorInclusion g 1)
    (alternatingTensorInclusion_denseRange g 1)
    (alternatingL2OneFormCurvaturePotential g) le_rfl

end PortTwoFormCurvatureResolvent


section PortTwoFormCurvatureResolventRegularity
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

private theorem realization_of_coeff_K1TwoFormCurvatureResolventRegularity {σ : ℝ} (hσ : 0 ≤ σ)
    (v : TensorHs g 0 1 σ) (u : TensorL2 0 1 g)
    (h : ∀ i, v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 1) u i) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 1) hσ v = u := by
  apply (tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g 0 1)).repr.injective
  ext i
  change tensorL2Coeff _ (tensorHsToL2 _ hσ v) i = _
  rw [tensorHsToL2_tensorL2Coeff]
  exact h i

private theorem affine_source_even_sobolev_K1TwoFormCurvatureResolventRegularity
    (f : (tensorL2AlternatingProjection g 1).range) (F : SmoothCcTensor g 0 1) (a : ℝ)
    (hf : (f : TensorL2 0 1 g) = (F : TensorL2 0 1 g) +
      a • (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g)) (k : ℕ) :
    ∃ v : TensorHs g 0 1 ((2 * k : ℕ) : ℝ), ∀ i,
      v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 1)
        (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g) i := by
  let hc := tensorResolventL2_isCompactOperator g 0 1
  let u : TensorL2 0 1 g := oneFormCurvatureShiftedResolvent g f
  induction k with
  | zero =>
    have hzero : ((2 * 0 : ℕ) : ℝ) = 0 := by norm_num
    rw [hzero]
    refine ⟨(tensorHsZeroEquivL2 hc).symm u, ?_⟩
    exact tensorHsZeroEquivL2_symm_coeff hc u
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    have hvL : tensorHsToL2 hc (by positivity) v = u :=
      realization_of_coeff_K1TwoFormCurvatureResolventRegularity g (by positivity) v u hv
    let z : TensorHs g 0 1 ((2 * k : ℕ) : ℝ) :=
      ccTensorToHs g 1 ((2 * k : ℕ) : ℝ) F + a • v -
        tensorHsOneFormCurvaturePotential g (2 * k) v -
        ‖alternatingL2OneFormCurvaturePotential g‖ • v
    have hVL := congrArg (fun L => L v) (tensorHsOneFormCurvaturePotential_toL2 g (2 * k))
    simp only [ContinuousLinearMap.comp_apply] at hVL
    have hzL : tensorHsToL2 hc (by positivity) z =
        (f : TensorL2 0 1 g) - tensorL2OneFormCurvaturePotential g u -
          ‖alternatingL2OneFormCurvaturePotential g‖ • u := by
      simp only [z, map_sub, map_add, map_smul, tensorHsToL2_ccTensorToHs,
        SmoothCcTensor.toL2_apply]
      rw [hVL, hvL, ← hf]
    have horder : ((2 * (k + 1) : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) + 2 := by
      push_cast
      ring
    rw [horder]
    refine ⟨tensorHsEquivOfFractionalPower _ _ z, ?_⟩
    have hLift := tensorHsEquivOfFractionalPower_addTwo_toL2_apply g 0 1
      (by positivity : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ)) z
    rw [hzL] at hLift
    have hR : u = tensorResolventL2 g 0 1
        ((f : TensorL2 0 1 g) - tensorL2OneFormCurvaturePotential g u -
          ‖alternatingL2OneFormCurvaturePotential g‖ • u) :=
      congrArg (TensorH1ComplToTensorL2 g 0 1)
        (oneFormCurvatureShiftedSolution_eq_tensorResolvent g f)
    rw [← hR] at hLift
    intro i
    have hcoeff := congrArg (fun T => tensorL2Coeff hc T i) hLift
    rw [tensorHsToL2_tensorL2Coeff] at hcoeff
    exact hcoeff

private theorem affine_source_smooth_tensor_K1TwoFormCurvatureResolventRegularity
    (f : (tensorL2AlternatingProjection g 1).range) (F : SmoothCcTensor g 0 1) (a : ℝ)
    (hf : (f : TensorL2 0 1 g) = (F : TensorL2 0 1 g) +
      a • (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g)) :
    ∃ T : SmoothCcTensor g 0 1,
      (T : TensorL2 0 1 g) = (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g) := by
  apply spectralSmoothRealizesAsSmooth_holdsK1 g
  intro σ hσ
  obtain ⟨k, hk⟩ := exists_nat_gt σ
  obtain ⟨v, hv⟩ := affine_source_even_sobolev_K1TwoFormCurvatureResolventRegularity g f F a hf k
  have hσk : σ ≤ ((2 * k : ℕ) : ℝ) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨tensorHsInclusion hσk v, realization_of_coeff_K1TwoFormCurvatureResolventRegularity g hσ _ _ ?_⟩
  intro i
  exact hv i

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem form_representative_of_tensor_K1TwoFormCurvatureResolventRegularity
    (u : (tensorL2AlternatingProjection g 1).range) (T : SmoothCcTensor g 0 1)
    (hT : (T : TensorL2 0 1 g) = (u : TensorL2 0 1 g)) :
    smoothFormToAlternatingL2 g 1 (smoothTensorAlternatingForm g T) = u := by
  apply Subtype.ext
  rw [smoothFormToAlternatingL2_coe, smoothFormToTensor_smoothTensorAlternatingForm,
    ← tensorL2AlternatingProjection_coe, hT]
  obtain ⟨v, hv⟩ := u.property
  rw [← hv]
  exact tensorL2AlternatingProjection_idem g 1 v

omit [NeZero (Module.finrank ℝ E)] in
/-- A solution of the actual inhomogeneous affine resolvent equation is a
smooth differential form. The equation fixes the original completed solution. -/
theorem exists_smooth_of_oneFormCurvatureShiftedResolvent_eq
    (u : (tensorL2AlternatingProjection g 1).range) (α : DifferentialForm I M 1) (a : ℝ)
    (hu : u = oneFormCurvatureShiftedResolvent g
      (smoothFormToAlternatingL2 g 1 α + a • u)) :
    ∃ β : DifferentialForm I M 1, smoothFormToAlternatingL2 g 1 β = u := by
  by_cases hd : Module.finrank ℝ E = 0
  · have hP := tensorL2AlternatingProjection_eq_zero_of_finrank_lt g 1 (by omega)
    have hrange : (tensorL2AlternatingProjection g 1).range = ⊥ := by
      rw [hP]
      exact LinearMap.range_zero
    let : Subsingleton (tensorL2AlternatingProjection g 1).range :=
      Submodule.subsingleton_iff_eq_bot.mpr hrange
    exact ⟨0, Subsingleton.elim _ _⟩
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    obtain ⟨T, hT⟩ := affine_source_smooth_tensor_K1TwoFormCurvatureResolventRegularity g
      (smoothFormToAlternatingL2 g 1 α + a • u) (smoothFormToTensor g α) a
      (by rw [← hu]; rfl)
    refine ⟨smoothTensorAlternatingForm g T, form_representative_of_tensor_K1TwoFormCurvatureResolventRegularity g u T ?_⟩
    exact hT.trans (congrArg Subtype.val hu.symm)

omit [NeZero (Module.finrank ℝ E)] in
/-- Smooth forcing gives a smooth representative of the actual variational
curvature resolvent. -/
theorem exists_smooth_oneFormCurvatureShiftedResolvent (α : DifferentialForm I M 1) :
    ∃ β : DifferentialForm I M 1,
      smoothFormToAlternatingL2 g 1 β =
        oneFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 1 α) := by
  apply exists_smooth_of_oneFormCurvatureShiftedResolvent_eq g _ α 0
  simp only [zero_smul, add_zero]

omit [NeZero (Module.finrank ℝ E)] in
/-- Every eigenvector of the actual curvature resolvent has a smooth form
representative, including the zero vector. -/
theorem exists_smooth_oneFormCurvatureShiftedResolvent_eigenvector
    (f : (tensorL2AlternatingProjection g 1).range) (μ : ℝ)
    (hf : oneFormCurvatureShiftedResolvent g f = μ • f) :
    ∃ α : DifferentialForm I M 1, smoothFormToAlternatingL2 g 1 α = f := by
  by_cases hμ : μ = 0
  · have hf0 : f = 0 := (oneFormCurvatureShiftedResolvent_injective g) (by simpa [hμ] using hf)
    exact ⟨0, by rw [map_zero, hf0]⟩
  apply exists_smooth_of_oneFormCurvatureShiftedResolvent_eq g f 0 μ⁻¹
  rw [map_zero, zero_add, map_smul, hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]

end PortTwoFormCurvatureResolventRegularity


section PortTwoFormCurvatureCompactResolvent
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

variable (g : SmoothRiemannianMetric I M)

/-- The actual shifted curvature resolvent is compact, including dimension zero. -/
theorem oneFormCurvatureShiftedResolvent_isCompactOperator :
    IsCompactOperator (oneFormCurvatureShiftedResolvent g) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have hP := tensorL2AlternatingProjection_eq_zero_of_finrank_lt g 1 (by omega)
    have hrange : (tensorL2AlternatingProjection g 1).range = ⊥ := by
      rw [hP]
      exact LinearMap.range_zero
    let : Subsingleton (tensorL2AlternatingProjection g 1).range :=
      Submodule.subsingleton_iff_eq_bot.mpr hrange
    have hR : oneFormCurvatureShiftedResolvent g = 0 := by
      apply ContinuousLinearMap.ext
      intro f
      exact Subsingleton.elim _ _
    rw [hR]
    exact isCompactOperator_zero
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    exact shiftedPotentialResolvent_isCompactOperator (alternatingTensorInclusion g 1)
      (alternatingTensorInclusion_isCompactOperator g 1)
      (alternatingL2OneFormCurvaturePotential g) le_rfl

end PortTwoFormCurvatureCompactResolvent


section PortTwoFormCurvatureSpectrum
open Bundle Manifold Module.End
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

/-- The actual shifted curvature resolvent has strictly positive eigenvalues. -/
theorem oneFormCurvatureShiftedResolvent_eigenvalue_pos {μ : ℝ}
    (hμ : HasEigenvalue (oneFormCurvatureShiftedResolvent g).toLinearMap μ) : 0 < μ := by
  have hnonneg : 0 ≤ μ := eigenvalue_nonneg_of_nonneg hμ
    (fun f => oneFormCurvatureShiftedResolvent_inner_nonneg g f)
  have hne : μ ≠ 0 := by
    intro hz
    subst μ
    apply hμ
    change eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap 0 = ⊥
    rw [eigenspace_zero]
    exact LinearMap.ker_eq_bot.mpr (oneFormCurvatureShiftedResolvent_injective g)
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Every eigenspace of the actual shifted resolvent has finite dimension. -/
theorem oneFormCurvatureShiftedResolvent_eigenspace_finiteDimensional (μ : ℝ) :
    FiniteDimensional ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ) := by
  by_cases hμ : μ = 0
  · subst μ
    rw [eigenspace_zero, LinearMap.ker_eq_bot.mpr
      (oneFormCurvatureShiftedResolvent_injective g)]
    infer_instance
  · exact ContinuousLinearMap.finite_dimensional_eigenspace (oneFormCurvatureShiftedResolvent_isCompactOperator g) μ hμ

/-- The actual alternating L² space has a Hilbert basis of shifted-resolvent eigenvectors. -/
def oneFormCurvatureShiftedResolventEigenbasis :
    HilbertBasis
      (Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ)))
      ℝ (tensorL2AlternatingProjection g 1).range :=
  injectiveCompactSelfAdjointEigenbasis (oneFormCurvatureShiftedResolvent g)
    (oneFormCurvatureShiftedResolvent_isCompactOperator g)
    (oneFormCurvatureShiftedResolvent_isSelfAdjoint g)
    (oneFormCurvatureShiftedResolvent_injective g)

/-- The basis is tied to the actual resolvent and the eigenvalue recorded in its index. -/
theorem oneFormCurvatureShiftedResolventEigenbasis_apply
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    oneFormCurvatureShiftedResolvent g (oneFormCurvatureShiftedResolventEigenbasis g i) =
      (i.1 : ℝ) • oneFormCurvatureShiftedResolventEigenbasis g i :=
  injectiveCompactSelfAdjointEigenbasis_apply _ _ _ _ i

end PortTwoFormCurvatureSpectrum

end IndexTheory
