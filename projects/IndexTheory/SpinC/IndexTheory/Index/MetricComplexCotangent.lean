import IndexTheory.Index.SpinorDiracVariationCompact4
import IndexTheory.Index.SpinCBundleCliffordCompatibility4

noncomputable section
open Bundle Set
open scoped Manifold ContDiff ComplexConjugate
/-!
# The metric Hermitian complex cotangent bundle on an actual smooth coframe cover

The fibers use Euclidean Hermitian norms and real-induced unitary transitions.
The raw real-to-complex Hom operator norm is unchanged: its identification with
the new fibers is a continuous complex-linear equivalence, not an isometry.
All smoothness and real-form identifications are proved from actual coframes.
No initial coframe existence, rough coefficient hierarchy or elliptic gain is
asserted. Orientation is not needed for this cotangent complexification.
-/
namespace IndexTheory.Index.MetricComplexCotangent

abbrev R4 := EuclideanSpace ℝ (Fin 4)
abbrev C4 := EuclideanSpace ℂ (Fin 4)

/-- Real coordinates of the metric complex model. -/
def realPart (z : C4) : R4 := WithLp.toLp 2 (fun i => (z i).re)
/-- Imaginary coordinates of the same metric complex model. -/
def imagPart (z : C4) : R4 := WithLp.toLp 2 (fun i => (z i).im)
/-- Recombine the two real coordinate vectors. -/
def combine (u v : R4) : C4 := WithLp.toLp 2 (fun i => (u i : ℂ) + Complex.I * v i)

@[simp] theorem realPart_combine (u v : R4) : realPart (combine u v) = u := by
  ext i
  simp [realPart, combine]
@[simp] theorem imagPart_combine (u v : R4) : imagPart (combine u v) = v := by
  ext i
  simp [imagPart, combine]
@[simp] theorem combine_parts (z : C4) : combine (realPart z) (imagPart z) = z := by
  ext i
  apply Complex.ext <;> simp [combine,realPart,imagPart]

theorem norm_combine_sq (u v : R4) : ‖combine u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(u i : ℂ) + Complex.I * v i‖ ^ 2 = (u i)^2 + (v i)^2
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

/-- Complexification of an actual real coordinate map, without changing any
raw Hom operator norm. -/
def complexify (A : R4 →L[ℝ] R4) : C4 →L[ℂ] C4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => combine (A (realPart z)) (A (imagPart z))
      map_add' := by
        intro z w
        have hr : realPart (z+w) = realPart z + realPart w := by ext i; simp [realPart]
        have hi : imagPart (z+w) = imagPart z + imagPart w := by ext i; simp [imagPart]
        rw [hr,hi,map_add,map_add]
        ext i
        simp [combine, mul_add]
        ring
      map_smul' := by
        intro a z
        have hr : realPart (a • z) = a.re • realPart z - a.im • imagPart z := by
          ext i; simp [realPart,imagPart,Complex.mul_re]
        have hi : imagPart (a • z) = a.re • imagPart z + a.im • realPart z := by
          ext i; simp [realPart,imagPart,Complex.mul_im]
        rw [hr,hi,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
        ext i
        apply Complex.ext <;> simp [combine,Complex.mul_re,Complex.mul_im] }

@[simp] theorem complexify_apply (A : R4 →L[ℝ] R4) (z : C4) :
    complexify A z = combine (A (realPart z)) (A (imagPart z)) := rfl

@[simp] theorem complexify_id : complexify (ContinuousLinearMap.id ℝ R4) =
    ContinuousLinearMap.id ℂ C4 := by
  ext z i
  exact congrArg (fun w : C4 => w i) (combine_parts z)

@[simp] theorem complexify_comp (A B : R4 →L[ℝ] R4) :
    complexify (A.comp B) = (complexify A).comp (complexify B) := by
  ext z
  simp [complexify_apply]

/-- Real orthogonal coordinate changes act unitarily on the metric model. -/
theorem complexify_norm (A : R4 ≃ₗᵢ[ℝ] R4) (z : C4) :
    ‖complexify A.toContinuousLinearEquiv.toContinuousLinearMap z‖ = ‖z‖ := by
  have h : ‖complexify A.toContinuousLinearEquiv.toContinuousLinearMap z‖^2 = ‖z‖^2 := by
    rw [complexify_apply,norm_combine_sq]
    change ‖A (realPart z)‖ ^ 2 + ‖A (imagPart z)‖ ^ 2 = _
    rw [A.norm_map,A.norm_map]
    conv_rhs => rw [← combine_parts z, norm_combine_sq]
  nlinarith [norm_nonneg (complexify A.toContinuousLinearEquiv.toContinuousLinearMap z),norm_nonneg z]


/-- Complexification is continuous real-linear in its coefficients. -/
def complexifyL : (R4 →L[ℝ] R4) →L[ℝ] (C4 →L[ℂ] C4) :=
  LinearMap.toContinuousLinearMap
    { toFun := complexify
      map_add' := by
        intro A B
        ext z i
        apply Complex.ext <;> simp [complexify_apply,combine]
      map_smul' := by
        intro r A
        ext z i
        apply Complex.ext <;> simp [complexify_apply,combine] }

@[simp] theorem complexifyL_apply (A : R4 →L[ℝ] R4) : complexifyL A = complexify A := rfl

theorem complexify_inner (A : R4 ≃ₗᵢ[ℝ] R4) (z w : C4) :
    inner ℂ (complexify A.toContinuousLinearEquiv.toContinuousLinearMap z)
      (complexify A.toContinuousLinearEquiv.toContinuousLinearMap w) = inner ℂ z w := by
  exact (show C4 →ₗᵢ[ℂ] C4 from
    { toLinearMap := (complexify A.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap
      norm_map' := complexify_norm A }).inner_map_map z w

open Spin4 DifferentialGeometry
open Spin4.BundleCliffordCompatibility4

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A supplied actual metric coframe cover. Only geometric inverse-frame
smoothness is required; transition smoothness and the bundle are constructed. -/
structure MetricCoframeCover (g : SmoothRiemannianMetric I M) (ι : Type*) where
  baseSet : ι → Set M
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  indexAt : M → ι
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  coframe : ι → ∀ x : M, MetricTangentCoframe g x
  contMDiffOn_inverse : ∀ i (v : R4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((coframe i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (baseSet i)

variable {g : SmoothRiemannianMetric I M} {ι : Type*}
namespace MetricCoframeCover
variable (Q : MetricCoframeCover g ι)

/-- Actual tangent coordinate transition i to j. -/
def realTransition (i j : ι) (x : M) : R4 →L[ℝ] R4 :=
  ((Q.coframe j x).toContinuousLinearEquiv g).toContinuousLinearMap.comp
    ((Q.coframe i x).toContinuousLinearEquiv g).symm.toContinuousLinearMap

/-- The same transition retains its actual metric isometry. -/
def transitionIsometry (i j : ι) (x : M) : R4 ≃ₗᵢ[ℝ] R4 :=
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  (Q.coframe i x).symm.trans (Q.coframe j x)

@[simp] theorem transitionIsometry_clm (i j : ι) (x : M) :
    (Q.transitionIsometry i j x).toContinuousLinearEquiv.toContinuousLinearMap =
      Q.realTransition i j x := rfl

@[simp] theorem realTransition_self (i : ι) (x : M) :
    Q.realTransition i i x = ContinuousLinearMap.id ℝ R4 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (Q.coframe i x).toContinuousLinearEquiv g |>.apply_symm_apply v

theorem realTransition_comp (i j k : ι) (x : M) :
    (Q.realTransition j k x).comp (Q.realTransition i j x) = Q.realTransition i k x := by
  ext v
  simp only [realTransition, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

theorem contMDiffOn_realTransition (i j : ι) :
    ContMDiffOn I 𝓘(ℝ, R4 →L[ℝ] R4) ∞ (Q.realTransition i j)
      (Q.baseSet i ∩ Q.baseSet j) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_clm_of_pointwise
  intro v
  exact contMDiffAt_metricCoframe_section g (Q.coframe j) (Q.isOpen_baseSet j)
    (Q.contMDiffOn_inverse j) hx.2
    ((Q.contMDiffOn_inverse i v).contMDiffAt ((Q.isOpen_baseSet i).mem_nhds hx.1))

/-- Actual complex rank-four core with the real orthogonal transition entries.
The column convention is the metric identification of covector coefficients. -/
def complexCore : VectorBundleCore ℂ M C4 ι where
  baseSet := Q.baseSet
  isOpen_baseSet := Q.isOpen_baseSet
  indexAt := Q.indexAt
  mem_baseSet_at := Q.mem_baseSet_at
  coordChange i j x := complexify (Q.realTransition i j x)
  coordChange_self i x _ v := by rw [Q.realTransition_self,complexify_id]; rfl
  continuousOn_coordChange i j :=
    complexifyL.continuous.comp_continuousOn (Q.contMDiffOn_realTransition i j).continuousOn
  coordChange_comp i j k x _ v := by
    change ((complexify (Q.realTransition j k x)).comp
      (complexify (Q.realTransition i j x))) v = _
    rw [← complexify_comp,Q.realTransition_comp]

def realCore : VectorBundleCore ℝ M C4 ι where
  baseSet := Q.baseSet
  isOpen_baseSet := Q.isOpen_baseSet
  indexAt := Q.indexAt
  mem_baseSet_at := Q.mem_baseSet_at
  coordChange i j x := (Q.complexCore.coordChange i j x).restrictScalars ℝ
  coordChange_self := Q.complexCore.coordChange_self
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.restrictScalarsL ℂ C4 C4 ℝ ℝ).continuous.comp_continuousOn
      (Q.complexCore.continuousOn_coordChange i j)
  coordChange_comp := Q.complexCore.coordChange_comp

theorem realCore_sameFiberBundleCore :
    Q.realCore.toFiberBundleCore = Q.complexCore.toFiberBundleCore := rfl

instance realVectorBundle : VectorBundle ℝ C4 Q.complexCore.Fiber := Q.realCore.vectorBundle

instance realCoreIsContMDiff : Q.realCore.IsContMDiff I ∞ where
  contMDiffOn_coordChange i j := by
    exact (ContinuousLinearMap.restrictScalarsL ℂ C4 C4 ℝ ℝ).contDiff.contMDiff.comp_contMDiffOn
      (complexifyL.contDiff.contMDiff.comp_contMDiffOn (Q.contMDiffOn_realTransition i j))

instance contMDiffVectorBundle : ContMDiffVectorBundle ∞ C4 Q.complexCore.Fiber I :=
  Q.realCore.instContMDiffVectorBundle

instance fiberNormedAddCommGroup (x : M) : NormedAddCommGroup (Q.complexCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup C4)
instance fiberInnerProductSpace (x : M) : InnerProductSpace ℂ (Q.complexCore.Fiber x) :=
  inferInstanceAs (InnerProductSpace ℂ C4)

theorem complexCore_coordChange_inner (i j : ι) (x : M) (z w : C4) :
    inner ℂ (Q.complexCore.coordChange i j x z) (Q.complexCore.coordChange i j x w) =
      inner ℂ z w := by
  exact complexify_inner (Q.transitionIsometry i j x) z w

instance unitaryAtlas : HermitianSectionL2.UnitaryAtlas C4 Q.complexCore.Fiber where
  inner_trivializationAt x₀ x _ v w :=
    Q.complexCore_coordChange_inner (Q.indexAt x) (Q.indexAt x₀) x v w

theorem fiber_finrank (x : M) : Module.finrank ℂ (Q.complexCore.Fiber x) = 4 := by
  exact finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin 4)

end MetricCoframeCover

/-- Evaluation of an orthonormal complex covector coefficient column on a
real tangent coordinate vector. The pairing is bilinear, with no conjugate. -/
def modelEvaluation (z : C4) : R4 →L[ℝ] ℂ :=
  ∑ i : Fin 4, (EuclideanSpace.proj i).smulRight (z i)

@[simp] theorem modelEvaluation_apply (z : C4) (v : R4) :
    modelEvaluation z v = ∑ i : Fin 4, (v i : ℂ) * z i := by
  simp [modelEvaluation, Complex.real_smul]

theorem modelEvaluation_single (z : C4) (i : Fin 4) :
    modelEvaluation z (EuclideanSpace.single i 1) = z i := by
  simp only [modelEvaluation_apply, PiLp.single_apply]
  simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul]
  simp

variable {x : M}

/-- The genuine coefficient column of a complex-valued real covector. -/
def coordinates (p : MetricTangentCoframe g x)
    (α : TangentSpace I x →L[ℝ] ℂ) : C4 :=
  WithLp.toLp 2 (fun i => α ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1)))

/-- Evaluate a coefficient column on the original tangent space. -/
def evaluation (p : MetricTangentCoframe g x) (z : C4) : TangentSpace I x →L[ℝ] ℂ :=
  (modelEvaluation z).comp (p.toContinuousLinearEquiv g).toContinuousLinearMap

@[simp] theorem coordinates_evaluation (p : MetricTangentCoframe g x) (z : C4) :
    coordinates p (evaluation p z) = z := by
  ext i
  change modelEvaluation z ((p.toContinuousLinearEquiv g)
    ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1))) = z i
  rw [ContinuousLinearEquiv.apply_symm_apply, modelEvaluation_single]

@[simp] theorem evaluation_coordinates (p : MetricTangentCoframe g x)
    (α : TangentSpace I x →L[ℝ] ℂ) : evaluation p (coordinates p α) = α := by
  apply ContinuousLinearMap.ext
  intro X
  have hex : ∑ i : Fin 4, ((p.toContinuousLinearEquiv g) X) i •
      (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1) = X := by
    have h := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr ((p.toContinuousLinearEquiv g) X)
    simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
      map_sum,map_smul,ContinuousLinearEquiv.symm_apply_apply] using congrArg (p.toContinuousLinearEquiv g).symm h
  change modelEvaluation (coordinates p α) ((p.toContinuousLinearEquiv g) X) = α X
  rw [modelEvaluation_apply]
  have h := congrArg α hex
  simp only [map_sum,map_smul] at h
  exact h

/-- The coordinate identification is a genuine continuous complex-linear
equivalence with the raw Hom topology, not an operator-norm isometry. -/
def coordinatesEquiv (p : MetricTangentCoframe g x) :
    (TangentSpace I x →L[ℝ] ℂ) ≃L[ℂ] C4 := by
  let e : (TangentSpace I x →L[ℝ] ℂ) ≃ₗ[ℂ] C4 :=
    { toFun := coordinates p
      invFun := evaluation p
      left_inv := evaluation_coordinates p
      right_inv := coordinates_evaluation p
      map_add' := by intro α β; ext i; rfl
      map_smul' := by intro z α; ext i; rfl }
  letI : FiniteDimensional ℂ (TangentSpace I x →L[ℝ] ℂ) := e.symm.finiteDimensional
  exact e.toContinuousLinearEquiv

/-- Real and imaginary covector coordinates are the actual metric sharps. -/
theorem coordinates_eq_combine_sharp (p : MetricTangentCoframe g x)
    (α : TangentSpace I x →L[ℝ] ℂ) :
    coordinates p α = combine
      ((p.toContinuousLinearEquiv g) (metricCovectorSharp g x (Complex.reCLM.comp α)))
      ((p.toContinuousLinearEquiv g) (metricCovectorSharp g x (Complex.imCLM.comp α))) := by
  ext i
  change α _ = (((p.toContinuousLinearEquiv g)
    (metricCovectorSharp g x (Complex.reCLM.comp α))) i : ℂ) + Complex.I *
    (((p.toContinuousLinearEquiv g) (metricCovectorSharp g x (Complex.imCLM.comp α))) i : ℂ)
  rw [show ((p.toContinuousLinearEquiv g)
      (metricCovectorSharp g x (Complex.reCLM.comp α))) i = _ from
    metricCovectorSharp_coframe g x p (Complex.reCLM.comp α) i]
  rw [show ((p.toContinuousLinearEquiv g)
      (metricCovectorSharp g x (Complex.imCLM.comp α))) i = _ from
    metricCovectorSharp_coframe g x p (Complex.imCLM.comp α) i]
  apply Complex.ext <;> simp

namespace MetricCoframeCover
variable (Q : MetricCoframeCover g ι)

/-- Actual covector columns obey the real orthogonal transition, in the
correct dual convention. This is proved from the metric sharp. -/
theorem coordinates_transition (i j : ι) (x : M) (α : TangentSpace I x →L[ℝ] ℂ) :
    Q.complexCore.coordChange i j x (coordinates (Q.coframe i x) α) =
      coordinates (Q.coframe j x) α := by
  change complexify (Q.realTransition i j x) _ = _
  rw [coordinates_eq_combine_sharp,complexify_apply,realPart_combine,imagPart_combine,
    coordinates_eq_combine_sharp]
  simp only [realTransition,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Identification of the actual core fiber with complex-valued real
covectors on the original tangent space. -/
def fiberEquiv (x : M) : (TangentSpace I x →L[ℝ] ℂ) ≃L[ℂ] Q.complexCore.Fiber x :=
  coordinatesEquiv (Q.coframe (Q.indexAt x) x)

/-- Every local trivialization evaluates the same intrinsic covector. -/
theorem localTriv_fiberEquiv (i : ι) (x : M) (α : TangentSpace I x →L[ℝ] ℂ) :
    (Q.complexCore.localTriv i ⟨x,Q.fiberEquiv x α⟩).2 = coordinates (Q.coframe i x) α :=
  Q.coordinates_transition (Q.indexAt x) i x α


/-- The canonical chart center uses exactly the supplied cover and indexAt. -/
theorem trivializationAt_baseSet (x : M) :
    (trivializationAt C4 Q.complexCore.Fiber x).baseSet = Q.baseSet (Q.indexAt x) := rfl

/-- Every supplied orthonormal coframe computes the intrinsic Hermitian norm. -/
theorem fiberEquiv_norm_sq (i : ι) (x : M) (α : TangentSpace I x →L[ℝ] ℂ) :
    ‖Q.fiberEquiv x α‖ ^ 2 = ∑ r : Fin 4,
      ‖α (((Q.coframe i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖ ^ 2 := by
  have hn := complexify_norm (Q.transitionIsometry (Q.indexAt x) i x) (Q.fiberEquiv x α)
  change ‖Q.complexCore.coordChange (Q.indexAt x) i x
    (coordinates (Q.coframe (Q.indexAt x) x) α)‖ = ‖Q.fiberEquiv x α‖ at hn
  rw [Q.coordinates_transition] at hn
  rw [← hn,EuclideanSpace.norm_sq_eq]
  rfl

/-- The existing original real-base Hom carrier with complex values. -/
abbrev SmoothComplexOneForm := ContMDiffSection I (R4 →L[ℝ] ℂ) ∞
  (fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℂ x)

/-- Smoothness of actual covector columns follows from actual frame evaluation. -/
theorem contMDiffAt_coordinates (α : SmoothComplexOneForm (I := I) (M := M))
    (i : ι) {x : M} (hx : x ∈ Q.baseSet i) :
    ContMDiffAt I 𝓘(ℝ, C4) ∞ (fun y => coordinates (Q.coframe i y) (α y)) x := by
  apply PiLp.contDiff_toLp.contMDiff.contMDiffAt.comp x
  apply contMDiffAt_pi_space.mpr
  intro r
  have h := α.contMDiff.contMDiffAt.clm_bundle_apply
    ((Q.contMDiffOn_inverse i (EuclideanSpace.single r 1)).contMDiffAt
      ((Q.isOpen_baseSet i).mem_nhds hx))
  rw [contMDiffAt_section] at h
  exact h

/-- Smooth identification from the original complex Hom bundle into the
constructed Hermitian core. Smoothness is proved, not an input field. -/
def fromComplexForm (α : SmoothComplexOneForm (I := I) (M := M)) :
    ContMDiffSection I C4 ∞ Q.complexCore.Fiber where
  toFun x := Q.fiberEquiv x (α x)
  contMDiff_toFun := by
    intro x
    rw [contMDiffAt_section]
    simpa only [show (trivializationAt C4 Q.complexCore.Fiber x) =
      Q.complexCore.localTriv (Q.indexAt x) from rfl,Q.localTriv_fiberEquiv] using
      Q.contMDiffAt_coordinates α (Q.indexAt x) (Q.mem_baseSet_at x)

/-- Smooth inverse identification on the SAME original cotangent Hom bundle. -/
def toComplexForm (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    SmoothComplexOneForm (I := I) (M := M) where
  toFun x := (Q.fiberEquiv x).symm (s x)
  contMDiff_toFun := by
    intro x
    let i := Q.indexAt x
    have hi : x ∈ Q.baseSet i := Q.mem_baseSet_at x
    apply Spin4.BundleConnectionSmooth4.Helpers.contMDiffAt_cotangent_of_metricFrame g
      (Q.coframe i) (fun y => (Q.fiberEquiv y).symm (s y))
    · intro r
      exact (Q.contMDiffOn_inverse i (EuclideanSpace.single r 1)).contMDiffAt
        ((Q.isOpen_baseSet i).mem_nhds hi)
    · intro r
      have hs := ((Q.realCore.localTriv i).contMDiffAt_section_iff hi).mp
        s.contMDiff.contMDiffAt
      have h := (((EuclideanSpace.proj r : C4 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
        (n := ∞)).contMDiff.contMDiffAt.comp x hs
      convert h using 1
      ext y
      have he := Q.localTriv_fiberEquiv i y ((Q.fiberEquiv y).symm (s y))
      rw [ContinuousLinearEquiv.apply_symm_apply] at he
      exact (congrArg (fun z : C4 => z r) he).symm

@[simp] theorem toComplexForm_fromComplexForm (α : SmoothComplexOneForm (I := I) (M := M)) :
    Q.toComplexForm (Q.fromComplexForm α) = α := by
  apply ContMDiffSection.ext
  intro x
  exact (Q.fiberEquiv x).symm_apply_apply (α x)

@[simp] theorem fromComplexForm_toComplexForm (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    Q.fromComplexForm (Q.toComplexForm s) = s := by
  apply ContMDiffSection.ext
  intro x
  exact (Q.fiberEquiv x).apply_symm_apply (s x)

/-- Actual smooth complex-valued real covectors and actual core sections have
the same algebraic carrier through the proved smooth identifications. -/
def smoothFormEquiv : SmoothComplexOneForm (I := I) (M := M) ≃
    ContMDiffSection I C4 ∞ Q.complexCore.Fiber where
  toFun := Q.fromComplexForm
  invFun := Q.toComplexForm
  left_inv := Q.toComplexForm_fromComplexForm
  right_inv := Q.fromComplexForm_toComplexForm


/-- A fixed continuous real-linear value map preserves the original smooth
cotangent Hom section; proof uses actual local frame evaluations. -/
def mapForm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G)
    (α : ContMDiffSection I (R4 →L[ℝ] F) ∞
      (fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M F x)) :
    ContMDiffSection I (R4 →L[ℝ] G) ∞
      (fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M G x) where
  toFun x := L.comp (α x)
  contMDiff_toFun := by
    intro x
    let i := Q.indexAt x
    have hi : x ∈ Q.baseSet i := Q.mem_baseSet_at x
    apply Spin4.BundleConnectionSmooth4.Helpers.contMDiffAt_cotangent_of_metricFrame g
      (Q.coframe i) (fun y => L.comp (α y))
    · intro r
      exact (Q.contMDiffOn_inverse i (EuclideanSpace.single r 1)).contMDiffAt
        ((Q.isOpen_baseSet i).mem_nhds hi)
    · intro r
      have h := α.contMDiff.contMDiffAt.clm_bundle_apply
        ((Q.contMDiffOn_inverse i (EuclideanSpace.single r 1)).contMDiffAt
          ((Q.isOpen_baseSet i).mem_nhds hi))
      rw [contMDiffAt_section] at h
      exact L.contDiff.contMDiff.contMDiffAt.comp x h

/-- The literal original smooth real one-form becomes a genuine Hermitian
cotangent section, without changing its original real Hom carrier. -/
def fromRealForm (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    ContMDiffSection I C4 ∞ Q.complexCore.Fiber :=
  Q.fromComplexForm (Q.mapForm Complex.ofRealCLM β)

/-- The real part lands in the literal original smooth real one-form carrier. -/
def realPartForm (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) :=
  Q.mapForm Complex.reCLM (Q.toComplexForm s)

/-- The imaginary part uses that same original real one-form carrier. -/
def imagPartForm (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) :=
  Q.mapForm Complex.imCLM (Q.toComplexForm s)

@[simp] theorem realPartForm_fromRealForm
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    Q.realPartForm (Q.fromRealForm β) = β := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro X
  change (Q.toComplexForm (Q.fromComplexForm (Q.mapForm Complex.ofRealCLM β)) x X).re = β x X
  rw [Q.toComplexForm_fromComplexForm]
  rfl

@[simp] theorem imagPartForm_fromRealForm
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    Q.imagPartForm (Q.fromRealForm β) = 0 := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro X
  change (Q.toComplexForm (Q.fromComplexForm (Q.mapForm Complex.ofRealCLM β)) x X).im = 0
  rw [Q.toComplexForm_fromComplexForm]
  rfl

/-- The intrinsic conjugation of original complex-valued covectors. -/
def conjugateSection (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    ContMDiffSection I C4 ∞ Q.complexCore.Fiber :=
  Q.fromComplexForm (Q.mapForm Complex.conjCLE.toContinuousLinearMap (Q.toComplexForm s))

/-- Because the atlas has real transitions, conjugation is componentwise in
every actual fiber, despite the possibly discontinuous indexAt selection. -/
theorem conjugateSection_apply (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber)
    (x : M) (r : Fin 4) :
    (Q.conjugateSection s x : C4).ofLp r = star ((s x : C4).ofLp r) := by
  have h := congrArg (fun z : C4 => z r) ((Q.fiberEquiv x).apply_symm_apply (s x))
  change star ((Q.fiberEquiv x).symm (s x)
    (((Q.coframe (Q.indexAt x) x).toContinuousLinearEquiv g).symm
      (EuclideanSpace.single r 1))) = star ((s x : C4).ofLp r)
  exact congrArg star h

/-- Fixed smooth sections are exactly those with zero original imaginary
one-form, not an arbitrary complex submodule. -/
theorem conjugateSection_eq_self_iff (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) :
    Q.conjugateSection s = s ↔ Q.imagPartForm s = 0 := by
  constructor
  · intro h
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro X
    have he := congrArg (fun t => Q.toComplexForm t x X) h
    change (Q.toComplexForm s x X).im = 0
    change Q.toComplexForm (Q.fromComplexForm _) x X = Q.toComplexForm s x X at he
    rw [Q.toComplexForm_fromComplexForm] at he
    have him := congrArg Complex.im he
    change -(Q.toComplexForm s x X).im = (Q.toComplexForm s x X).im at him
    linarith
  · intro h
    apply ContMDiffSection.ext
    intro x
    apply (Q.fiberEquiv x).symm.injective
    apply ContinuousLinearMap.ext
    intro X
    have hi := congrArg (fun β => β x X) h
    change (Q.toComplexForm s x X).im = 0 at hi
    change Q.toComplexForm (Q.fromComplexForm
      (Q.mapForm Complex.conjCLE.toContinuousLinearMap (Q.toComplexForm s))) x X = Q.toComplexForm s x X
    rw [Q.toComplexForm_fromComplexForm]
    change star (Q.toComplexForm s x X) = Q.toComplexForm s x X
    apply Complex.ext <;> simp [hi]

/-- The original smooth real carrier is bijective to the actual conjugation
fixed smooth Hermitian cotangent sections. -/
def realSmoothEquiv : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) ≃
    {s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber // Q.conjugateSection s = s} where
  toFun β := ⟨Q.fromRealForm β, (Q.conjugateSection_eq_self_iff _).mpr
    (Q.imagPartForm_fromRealForm β)⟩
  invFun s := Q.realPartForm s.1
  left_inv := Q.realPartForm_fromRealForm
  right_inv s := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    apply (Q.fiberEquiv x).symm.injective
    apply ContinuousLinearMap.ext
    intro X
    have hi := congrArg (fun β => β x X) ((Q.conjugateSection_eq_self_iff s.1).mp s.2)
    change (Q.toComplexForm s.1 x X).im = 0 at hi
    change Q.toComplexForm (Q.fromComplexForm
      (Q.mapForm Complex.ofRealCLM (Q.realPartForm s.1))) x X = Q.toComplexForm s.1 x X
    rw [Q.toComplexForm_fromComplexForm]
    change ((Q.toComplexForm s.1 x X).re : ℂ) = Q.toComplexForm s.1 x X
    apply Complex.ext <;> simp [hi]


/-- The norm is the genuine metric cometric norm on the original real form. -/
theorem fromRealForm_norm_sq
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) (x : M) :
    ‖Q.fromRealForm β x‖ ^ 2 = β x (metricCovectorSharp g x (β x)) := by
  let p := Q.coframe (Q.indexAt x) x
  change ‖coordinates p (Complex.ofRealCLM.comp (β x))‖ ^ 2 = _
  rw [← metricCovectorSharp_norm_sq g x p (β x), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro r _
  rw [metricCovectorSharp_coframe]
  change ‖(β x ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1)) : ℂ)‖ ^ 2 = _
  simp

/-- The same pointwise norm is computed by any supplied orthonormal coframe. -/
theorem fromRealForm_norm_sq_coframe
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M))
    (i : ι) (x : M) :
    ‖Q.fromRealForm β x‖ ^ 2 = ∑ r : Fin 4,
      (β x (((Q.coframe i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) ^ 2 := by
  rw [Q.fromRealForm_norm_sq]
  exact Spin4.VariationCompact4.covectorSizeSq_coframe g β x (Q.coframe i x)

/-- Multiplication by i produces the original imaginary determinant one-form. -/
theorem imaginarySection_original
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) (x : M) :
    Q.toComplexForm (Complex.I • Q.fromRealForm β) x = imaginaryOneForm β x := by
  change (Q.fiberEquiv x).symm (Complex.I • (Q.fiberEquiv x (Complex.ofRealCLM.comp (β x)))) = _
  rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The actual local real-form coefficients are the original evaluations. -/
theorem localTriv_fromRealForm
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M))
    (i : ι) (x : M) (r : Fin 4) :
    (Q.complexCore.localTriv i ⟨x,Q.fromRealForm β x⟩).2.ofLp r =
      (β x (((Q.coframe i x).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single r 1)) : ℂ) := by
  change (Q.complexCore.localTriv i ⟨x,Q.fiberEquiv x (Complex.ofRealCLM.comp (β x))⟩).2.ofLp r = _
  rw [Q.localTriv_fiberEquiv]
  rfl

/-- Conjugation is componentwise in EVERY actual bundle chart. -/
theorem conjugateSection_localTriv
    (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (i : ι) (x : M) (r : Fin 4) :
    (Q.complexCore.localTriv i ⟨x,Q.conjugateSection s x⟩).2.ofLp r =
      star ((Q.complexCore.localTriv i ⟨x,s x⟩).2.ofLp r) := by
  change (Q.complexCore.localTriv i
    ⟨x,Q.fiberEquiv x (Complex.conjCLE.toContinuousLinearMap.comp (Q.toComplexForm s x))⟩).2.ofLp r = _
  rw [Q.localTriv_fiberEquiv]
  have he := Q.localTriv_fiberEquiv i x (Q.toComplexForm s x)
  change (Q.complexCore.localTriv i ⟨x,Q.fiberEquiv x ((Q.fiberEquiv x).symm (s x))⟩).2 = _ at he
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  rw [he]
  rfl

theorem conjugateSection_involutive : Function.Involutive Q.conjugateSection := by
  intro s
  apply ContMDiffSection.ext
  intro x
  apply PiLp.ext
  intro r
  rw [Q.conjugateSection_apply,Q.conjugateSection_apply,star_star]

theorem conjugateSection_norm (s : ContMDiffSection I C4 ∞ Q.complexCore.Fiber) (x : M) :
    ‖Q.conjugateSection s x‖ = ‖s x‖ := by
  have h : ‖Q.conjugateSection s x‖^2 = ‖s x‖^2 := by
    calc
      ‖Q.conjugateSection s x‖^2 = ∑ r, ‖(Q.conjugateSection s x : C4).ofLp r‖^2 :=
        EuclideanSpace.norm_sq_eq _
      _ = ∑ r, ‖(s x : C4).ofLp r‖^2 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Q.conjugateSection_apply,norm_star]
      _ = ‖s x‖^2 := (EuclideanSpace.norm_sq_eq _).symm
  nlinarith [norm_nonneg (Q.conjugateSection s x),norm_nonneg (s x)]

/-- The real and imaginary coefficient identifications have the same metric norm. -/
theorem imaginarySection_norm_sq
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) (x : M) :
    ‖(Complex.I • Q.fromRealForm β) x‖ ^ 2 = β x (metricCovectorSharp g x (β x)) := by
  change ‖Complex.I • Q.fromRealForm β x‖ ^ 2 = _
  rw [norm_smul, Complex.norm_I, one_mul,Q.fromRealForm_norm_sq]

/-- Scalar addition remains addition of the same original real one-forms. -/
theorem fromRealForm_add
    (β γ : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    Q.fromRealForm (β+γ) = Q.fromRealForm β + Q.fromRealForm γ := by
  apply ContMDiffSection.ext
  intro x
  change Q.fiberEquiv x (Complex.ofRealCLM.comp (β x + γ x)) = _
  rw [ContinuousLinearMap.comp_add,map_add]
  rfl

theorem fromRealForm_real_smul (a : ℝ)
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    Q.fromRealForm (a • β) = a • Q.fromRealForm β := by
  apply ContMDiffSection.ext
  intro x
  change Q.fiberEquiv x (Complex.ofRealCLM.comp (a • β x)) = _
  change coordinates (Q.coframe (Q.indexAt x) x) (Complex.ofRealCLM.comp (a • β x)) =
    a • coordinates (Q.coframe (Q.indexAt x) x) (Complex.ofRealCLM.comp (β x))
  ext r
  simp [coordinates,Complex.real_smul]

/-- Real-linear embedding of the literal original smooth form carrier. -/
def realSmoothLinear : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M) →ₗ[ℝ]
    ContMDiffSection I C4 ∞ Q.complexCore.Fiber where
  toFun := Q.fromRealForm
  map_add' := Q.fromRealForm_add
  map_smul' := Q.fromRealForm_real_smul

theorem realSmoothLinear_injective : Function.Injective Q.realSmoothLinear := by
  intro β γ h
  simpa only [realSmoothLinear,LinearMap.coe_mk,AddHom.coe_mk,Q.realPartForm_fromRealForm]
    using congrArg Q.realPartForm h

section Integration
open MeasureTheory DifferentialGeometry.Integral.Measure
variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual metric complex-cotangent Hilbert completion for the SAME
Riemannian volume. No pointwise interpretation of completed elements is claimed. -/
abbrev L2Space := HermitianSectionL2.L2Space (F := C4) (V := Q.complexCore.Fiber) I
  (riemannianVolumeMeasure I M g)

/-- The original real form enters the same genuine Hermitian L2 completion. -/
def realL2 (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) : Q.L2Space :=
  HermitianSectionL2.smoothEmbedding I (riemannianVolumeMeasure I M g) (Q.fromRealForm β)

theorem realL2_norm_sq
    (β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M)) :
    ‖Q.realL2 β‖ ^ 2 = ∫ x, β x (metricCovectorSharp g x (β x)) ∂riemannianVolumeMeasure I M g := by
  refine (HermitianSectionL2.norm_smoothEmbedding_sq (F := C4) (V := Q.complexCore.Fiber)
    I (riemannianVolumeMeasure I M g) (Q.fromRealForm β)).trans ?_
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall (Q.fromRealForm_norm_sq β)

theorem realL2_injective : Function.Injective Q.realL2 := by
  intro β γ h
  apply Q.realSmoothLinear_injective
  exact (HermitianSectionL2.smoothEmbedding (F := C4) (V := Q.complexCore.Fiber) I
    (riemannianVolumeMeasure I M g)).injective h

end Integration
end MetricCoframeCover
end IndexTheory.Index.MetricComplexCotangent
