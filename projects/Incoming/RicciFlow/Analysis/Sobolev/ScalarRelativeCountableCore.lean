/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1CountableCore
import RicciFlow.Analysis.Sobolev.ScalarRelativeForm
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Supported countable cores in native relative scalar H¹

A single smooth compact family supported in an arbitrary set is dense in the
existing native relative domain. Its literal finite prefixes have coherent,
injective linear scalar realizations with the original physical pairings.
Canonical H¹ orthogonal projections give whole-sequence approximation of every
relative target, including actual supported scalar representatives and vanishing
nonnegative residual energy. The same family and finite realized union have the
same scalar L² closure as the actual image of the relative domain.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Concrete helper: canonical supported compact lift in the EXISTING relative domain. -/
def scalarRelativeCompactLift (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hc : HasCompactSupport f) (hD : tsupport f ⊆ D) : scalarRelativeFormDomain g D :=
  ⟨smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g f hf hc⟩ : SmoothCcTensorH1 g 0 0), by
    rw [← SetLike.mem_coe, scalarRelativeFormDomain_coe]
    exact subset_closure ⟨f, hf, hc, hD, rfl⟩⟩

/-- Concrete helper: the literal first-n span INSIDE the existing relative domain. -/
def scalarRelativeCountableSpan (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (n : ℕ) : Submodule ℝ (scalarRelativeFormDomain g D) :=
  Submodule.span ℝ (Set.range (fun i : Fin n =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2))

/-- Derived finite-span instance, proved from Fin n rather than assuming density. -/
instance instFiniteDimensionalScalarRelativeCountableSpan (g : SmoothRiemannianMetric I M)
    (D : Set M) (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (n : ℕ) : FiniteDimensional ℝ (scalarRelativeCountableSpan g D v hv n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Concrete canonical helper: native relative H¹ orthogonal projection onto the literal span.
The projection instance is derived from the actual finite-dimensional subspace. -/
def scalarRelativeCountableProjection (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (n : ℕ) : scalarRelativeFormDomain g D →L[ℝ] scalarRelativeCountableSpan g D v hv n :=
  let : CompleteSpace (scalarRelativeCountableSpan g D v hv n) :=
    FiniteDimensional.complete ℝ (scalarRelativeCountableSpan g D v hv n)
  (scalarRelativeCountableSpan g D v hv n).orthogonalProjectionOnto

private def supportedCompactScalars (D : Set M) : Submodule ℝ C^∞⟮I, M; ℝ⟯ where
  carrier := {f | HasCompactSupport (f : M → ℝ) ∧ tsupport (f : M → ℝ) ⊆ D}
  zero_mem' := by
    constructor
    · simpa only [ContMDiffMap.coe_zero] using
        (HasCompactSupport.zero : HasCompactSupport (0 : M → ℝ))
    · simp
  add_mem' := by
    rintro f h ⟨hfc, hfD⟩ ⟨hhc, hhD⟩
    have hadd : ((f + h : C^∞⟮I, M; ℝ⟯) : M → ℝ) = (fun x => f x + h x) := by
      ext x
      rfl
    constructor
    · simpa only [ContMDiffMap.coe_add] using hfc.add hhc
    · rw [hadd]
      exact (tsupport_add _ _).trans (union_subset hfD hhD)
  smul_mem' := by
    intro c f hf
    change HasCompactSupport ((c • f : C^∞⟮I, M; ℝ⟯) : M → ℝ) ∧ _
    have heq : ((c • f : C^∞⟮I, M; ℝ⟯) : M → ℝ) =
        (fun _ : M => c) • (f : M → ℝ) := by
      ext x
      simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
    rw [heq]
    exact ⟨hf.1.smul_left, (tsupport_smul_subset_right (fun _ : M => c) _).trans hf.2⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma supportedScalar_compact {D : Set M} (f : supportedCompactScalars (I := I) D) :
    HasCompactSupport (f.val : M → ℝ) := f.property.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma supportedScalar_support {D : Set M} (f : supportedCompactScalars (I := I) D) :
    tsupport (f.val : M → ℝ) ⊆ D := f.property.2

private def supportedScalarLift (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : supportedCompactScalars (I := I) D) : scalarRelativeFormDomain g D :=
  scalarRelativeCompactLift g D f.val f.val.contMDiff
    (supportedScalar_compact f) (supportedScalar_support f)

omit [I.Boundaryless] in
private lemma supportedScalar_memLp (g : SmoothRiemannianMetric I M) {D : Set M}
    (f : supportedCompactScalars (I := I) D) :
    MemLp (f.val : M → ℝ) 2 (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact f.val.contMDiff.continuous.memLp_of_hasCompactSupport (supportedScalar_compact f)

private lemma scalarH1ToL2_supportedScalarLift (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : supportedCompactScalars (I := I) D) :
    scalarH1ToL2 g (supportedScalarLift g D f : TensorH1Compl g 0 0) =
      (supportedScalar_memLp g f).toLp f.val := by
  change scalarH1ToL2 g (smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g f.val f.val.contMDiff (supportedScalar_compact f)⟩ :
      SmoothCcTensorH1 g 0 0)) = _
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  apply MemLp.toLp_congr
  exact Eventually.of_forall fun x =>
    congrFun (SmoothCcTensor.scalar0_ofScalar g f.val f.val.contMDiff
      (supportedScalar_compact f)) x

private def supportedScalarToRelative (g : SmoothRiemannianMetric I M) (D : Set M) :
    supportedCompactScalars (I := I) D →ₗ[ℝ] scalarRelativeFormDomain g D where
  toFun := supportedScalarLift g D
  map_add' f h := by
    apply Subtype.ext
    apply scalarH1ToL2_injective g
    rw [Submodule.coe_add, map_add, scalarH1ToL2_supportedScalarLift,
      scalarH1ToL2_supportedScalarLift, scalarH1ToL2_supportedScalarLift]
    simpa only [Submodule.coe_add, ContMDiffMap.coe_add] using
      MemLp.toLp_add (supportedScalar_memLp g f) (supportedScalar_memLp g h)
  map_smul' c f := by
    apply Subtype.ext
    apply scalarH1ToL2_injective g
    rw [Submodule.coe_smul, map_smul, scalarH1ToL2_supportedScalarLift,
      scalarH1ToL2_supportedScalarLift]
    simpa only [Submodule.coe_smul, ContMDiffMap.coe_smul, RingHom.id_apply] using
      MemLp.toLp_const_smul c (supportedScalar_memLp g f)

private def supportedScalarRaw (D : Set M) :
    supportedCompactScalars (I := I) D →ₗ[ℝ] (M → ℝ) where
  toFun f := f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma inner_supportedScalarLift (g : SmoothRiemannianMetric I M) (D : Set M)
    (f h : supportedCompactScalars (I := I) D) :
    ⟪(supportedScalarLift g D f : TensorH1Compl g 0 0),
      (supportedScalarLift g D h : TensorH1Compl g 0 0)⟫_ℝ =
      (∫ x, f.val x * h.val x ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g f.val x) (gradFun g h.val x)
        ∂riemannianVolumeMeasure I M g := by
  change ⟪((⟨SmoothCcTensor.ofScalar g f.val f.val.contMDiff (supportedScalar_compact f)⟩ :
    SmoothCcTensorH1 g 0 0) : TensorH1Compl g 0 0),
    ((⟨SmoothCcTensor.ofScalar g h.val h.val.contMDiff (supportedScalar_compact h)⟩ :
    SmoothCcTensorH1 g 0 0) : TensorH1Compl g 0 0)⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_eq_scalar0_energy]
  dsimp only
  rw [SmoothCcTensor.scalar0_ofScalar, SmoothCcTensor.scalar0_ofScalar]

private lemma energy_supportedScalarLift (g : SmoothRiemannianMetric I M) (D : Set M)
    (f h : supportedCompactScalars (I := I) D) :
    scalarMinimalEnergy g (supportedScalarLift g D f : TensorH1Compl g 0 0)
      (supportedScalarLift g D h : TensorH1Compl g 0 0) =
      ∫ x, g.inner x (gradFun g f.val x) (gradFun g h.val x)
        ∂riemannianVolumeMeasure I M g := by
  change scalarMinimalEnergy g (smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g f.val f.val.contMDiff (supportedScalar_compact f)⟩ :
      SmoothCcTensorH1 g 0 0)) (smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g h.val h.val.contMDiff (supportedScalar_compact h)⟩ :
      SmoothCcTensorH1 g 0 0)) = _
  rw [scalarMinimalEnergy_smoothToTensorH1Compl]
  dsimp only
  rw [SmoothCcTensor.scalar0_ofScalar, SmoothCcTensor.scalar0_ofScalar]

omit [I.Boundaryless] in
private lemma integrable_supportedScalar_mul (g : SmoothRiemannianMetric I M) {D : Set M}
    (f h : supportedCompactScalars (I := I) D) :
    Integrable (fun x => f.val x * h.val x) (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (f.val.contMDiff.continuous.mul h.val.contMDiff.continuous).integrable_of_hasCompactSupport
    (supportedScalar_compact h).mul_left

private lemma integrable_supportedScalar_gradient (g : SmoothRiemannianMetric I M) {D : Set M}
    (f h : supportedCompactScalars (I := I) D) :
    Integrable (fun x => g.inner x (gradFun g f.val x) (gradFun g h.val x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hp : Continuous (fun x => g.inner x (gradFun g f.val x) (gradFun g h.val x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g f.val) (gradG g h.val)
  apply hp.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (supportedScalar_compact f)
  intro x hx
  by_contra hnot
  have hz : gradFun g f.val x = 0 := by
    by_contra hne
    exact hnot (support_gradFun_subset g f.val hne)
  exact hx (by simp only [hz, map_zero, zero_apply])

/-- Arbitrary supported families have coherent injective raw scalar realizations
on every literal prefix, with exact native and physical compatibility. -/
theorem exists_coherent_scalarRelativeCountableSpan_realization
    (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D) :
  let Q := scalarRelativeFormDomain g D
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P : ℕ → Submodule ℝ Q := fun n =>
    Submodule.span ℝ (Set.range (fun i : Fin n => a i))
  (∀ n, FiniteDimensional ℝ (P n)) ∧
  ∃ (hmono : Monotone P)
    (J : ∀ n, P n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : P n), MemLp (J n b) 2 (riemannianVolumeMeasure I M g)),
    (∀ n, Function.Injective (J n)) ∧
    (∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b)) ∧
    (∀ n (b : P n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n (b : P n), scalarH1ToL2 g ((b : Q) : TensorH1Compl g 0 0) =
      (hmem n b).toLp (J n b)) ∧
    (∀ n (b c : P n), Integrable (fun x => J n b x * J n c x)
      (riemannianVolumeMeasure I M g)) ∧
    (∀ n (b c : P n), Integrable
      (fun x => g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x))
      (riemannianVolumeMeasure I M g)) ∧
    (∀ n (b c : P n),
      ⟪((b : Q) : TensorH1Compl g 0 0), ((c : Q) : TensorH1Compl g 0 0)⟫_ℝ =
        (∫ x, J n b x * J n c x ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g) ∧
    (∀ n (b c : P n),
      scalarMinimalEnergy g ((b : Q) : TensorH1Compl g 0 0)
        ((c : Q) : TensorH1Compl g 0 0) =
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g) ∧
    (∀ n (b : P n), ‖((b : Q) : TensorH1Compl g 0 0)‖ ^ 2 =
      (∫ x, (J n b x) ^ 2 ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n b) x)
        ∂riemannianVolumeMeasure I M g) := by
  let Q := scalarRelativeFormDomain g D
  let P := scalarRelativeCountableSpan g D v hv
  let K := supportedScalarToRelative g D
  have hmono : Monotone P := by
    intro m n hmn
    apply Submodule.span_mono
    rintro b ⟨i, rfl⟩
    exact ⟨⟨i, lt_of_lt_of_le i.isLt hmn⟩, rfl⟩
  have hle (n : ℕ) : P n ≤ K.range := by
    apply Submodule.span_le.mpr
    rintro b ⟨i, rfl⟩
    exact ⟨⟨⟨v i, (hv i).1⟩, (hv i).2.1, (hv i).2.2⟩, rfl⟩
  let : Module.Free ℝ K.range := Module.Free.of_divisionRing ℝ K.range
  let : Module.Projective ℝ K.range := Module.Projective.of_free
  obtain ⟨L, hL⟩ := K.rangeRestrict.exists_rightInverse_of_surjective K.range_rangeRestrict
  let J : ∀ n, P n →ₗ[ℝ] (M → ℝ) := fun n =>
    (supportedScalarRaw D).comp (L.comp (Submodule.inclusion (hle n)))
  have hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D := fun n b =>
    ⟨(L (Submodule.inclusion (hle n) b)).val.contMDiff,
      supportedScalar_compact _, supportedScalar_support _⟩
  have hmem : ∀ n (b : P n), MemLp (J n b) 2 (riemannianVolumeMeasure I M g) :=
    fun n b => supportedScalar_memLp g (L (Submodule.inclusion (hle n) b))
  have hK (n : ℕ) (b : P n) : K (L (Submodule.inclusion (hle n) b)) = (b : Q) :=
    congrArg Subtype.val (LinearMap.congr_fun hL (Submodule.inclusion (hle n) b))
  have hJi : ∀ n, Function.Injective (J n) := by
    intro n b c he
    apply Subtype.ext
    have hraw : L (Submodule.inclusion (hle n) b) = L (Submodule.inclusion (hle n) c) := by
      apply Subtype.ext
      exact ContMDiffMap.ext (fun x => congrFun he x)
    exact (hK n b).symm.trans ((congrArg K hraw).trans (hK n c))
  have hcom (n : ℕ) (b : P n) : smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0) :=
    congrArg Subtype.val (hK n b)
  have hclass (n : ℕ) (b : P n) : scalarH1ToL2 g ((b : Q) : TensorH1Compl g 0 0) =
      (hmem n b).toLp (J n b) := by
    rw [← hK n b]
    exact scalarH1ToL2_supportedScalarLift g D (L (Submodule.inclusion (hle n) b))
  have hcoh : ∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b) := by
    let : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
      riemannianVolumeMeasure_isOpenPosMeasure g
    intro m n hmn b
    apply MeasureTheory.Measure.eq_of_ae_eq (μ := riemannianVolumeMeasure I M g) ?_
      (hJ m b).1.continuous
      (hJ n (Submodule.inclusion (hmono hmn) b)).1.continuous
    apply ((hmem m b).toLp_eq_toLp_iff
      (hmem n (Submodule.inclusion (hmono hmn) b))).mp
    rw [← hclass m b, ← hclass n (Submodule.inclusion (hmono hmn) b)]
    rfl
  have hpair (n : ℕ) (b c : P n) :
      ⟪((b : Q) : TensorH1Compl g 0 0), ((c : Q) : TensorH1Compl g 0 0)⟫_ℝ =
        (∫ x, J n b x * J n c x ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g := by
    rw [← hK n b, ← hK n c]
    exact inner_supportedScalarLift g D
      (L (Submodule.inclusion (hle n) b)) (L (Submodule.inclusion (hle n) c))
  have henergy (n : ℕ) (b c : P n) :
      scalarMinimalEnergy g ((b : Q) : TensorH1Compl g 0 0)
        ((c : Q) : TensorH1Compl g 0 0) =
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g := by
    rw [← hK n b, ← hK n c]
    exact energy_supportedScalarLift g D
      (L (Submodule.inclusion (hle n) b)) (L (Submodule.inclusion (hle n) c))
  refine ⟨(fun n => instFiniteDimensionalScalarRelativeCountableSpan g D v hv n),
    hmono, J, hJ, hmem, hJi, hcoh, hcom, hclass, ?_, ?_, hpair, henergy, ?_⟩
  · intro n b c
    exact integrable_supportedScalar_mul g
      (L (Submodule.inclusion (hle n) b)) (L (Submodule.inclusion (hle n) c))
  · intro n b c
    exact integrable_supportedScalar_gradient g
      (L (Submodule.inclusion (hle n) b)) (L (Submodule.inclusion (hle n) c))
  · intro n b
    calc
      ‖((b : Q) : TensorH1Compl g 0 0)‖ ^ 2 =
          ⟪((b : Q) : TensorH1Compl g 0 0), ((b : Q) : TensorH1Compl g 0 0)⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
      _ = _ := hpair n b b
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => (pow_two (J n b x)).symm)

private lemma denseRange_supportedScalarToRelative (g : SmoothRiemannianMetric I M)
    (D : Set M) : DenseRange (supportedScalarToRelative g D) := by
  rw [Metric.denseRange_iff]
  intro A ε hε
  obtain ⟨f, hf, hc, hfD, happ⟩ := scalarRelativeFormDomain_exists_smooth_approx
    g D (A : TensorH1Compl g 0 0) A.property ε hε
  let u : supportedCompactScalars (I := I) D := ⟨⟨f, hf⟩, hc, hfD⟩
  refine ⟨u, ?_⟩
  rw [dist_eq_norm]
  change ‖(A : TensorH1Compl g 0 0) - smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g f hf hc⟩ : SmoothCcTensorH1 g 0 0)‖ < ε
  exact happ

private lemma exists_dense_supportedScalar_family (g : SmoothRiemannianMetric I M)
    (D : Set M) :
    ∃ (v : ℕ → M → ℝ)
      (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧
        HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D),
      DenseRange (fun i =>
        scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2) := by
  let : SecondCountableTopology (TensorH1Compl g 0 0) :=
    UniformSpace.secondCountable_of_separable (TensorH1Compl g 0 0)
  let : SecondCountableTopology (scalarRelativeFormDomain g D) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let B : Set (scalarRelativeFormDomain g D) := Set.range (supportedScalarToRelative g D)
  let : Nonempty B := ⟨⟨supportedScalarToRelative g D 0, ⟨0, rfl⟩⟩⟩
  let d : ℕ → B := denseSeq B
  choose u hu using fun n => (d n).property
  refine ⟨(fun n => (u n).val), (fun n => ⟨(u n).val.contMDiff,
    supportedScalar_compact (u n), supportedScalar_support (u n)⟩), ?_⟩
  have hd : DenseRange (fun n => (d n).val) :=
    (denseRange_supportedScalarToRelative g D).denseRange_val.comp
      (denseRange_denseSeq B) continuous_subtype_val
  change DenseRange (fun n => supportedScalarToRelative g D (u n))
  simpa only [← hu] using hd

private lemma scalarRelativeCountableProjection_tendsto
    (g : SmoothRiemannianMetric I M) (D : Set M) (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (hmono : Monotone (scalarRelativeCountableSpan g D v hv))
    (hd : Dense (⋃ n, (scalarRelativeCountableSpan g D v hv n :
      Set (scalarRelativeFormDomain g D)))) (A : scalarRelativeFormDomain g D) :
    Tendsto (fun n => (scalarRelativeCountableProjection g D v hv n A :
      scalarRelativeFormDomain g D)) atTop (𝓝 A) := by
  let P := scalarRelativeCountableSpan g D v hv
  let : ∀ n, FiniteDimensional ℝ (P n) :=
    fun n => instFiniteDimensionalScalarRelativeCountableSpan g D v hv n
  let : ∀ n, CompleteSpace (P n) := fun n => FiniteDimensional.complete ℝ (P n)
  have hdSup : Dense ((iSup P : Submodule ℝ (scalarRelativeFormDomain g D)) :
      Set (scalarRelativeFormDomain g D)) := by
    apply hd.mono
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact (le_iSup P n) hn
  have htop : ⊤ ≤ (⨆ n, P n).topologicalClosure :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hdSup).symm.le
  have hlim := Submodule.starProjection_tendsto_self P hmono A htop
  simpa only [scalarRelativeCountableProjection,
    Submodule.coe_orthogonalProjectionOnto_apply] using hlim


/-- One supported family serves every relative target through coherent finite
realizations and literal canonical whole-sequence orthogonal approximation. -/
theorem exists_dense_scalarRelativeCountableCore (g : SmoothRiemannianMetric I M) (D : Set M) :
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D),
  let Q := scalarRelativeFormDomain g D
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P : ℕ → Submodule ℝ Q := fun n =>
    Submodule.span ℝ (Set.range (fun i : Fin n => a i))
  DenseRange a ∧
  Dense (⋃ n, (P n : Set Q)) ∧
  (∀ n, FiniteDimensional ℝ (P n)) ∧
  ∃ (hmono : Monotone P)
    (J : ∀ n, P n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : P n), MemLp (J n b) 2 (riemannianVolumeMeasure I M g)),
    (∀ n, Function.Injective (J n)) ∧
    (∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b)) ∧
    (∀ n (b : P n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n (b : P n), scalarH1ToL2 g ((b : Q) : TensorH1Compl g 0 0) =
      (hmem n b).toLp (J n b)) ∧
    (∀ n (b c : P n), Integrable (fun x => J n b x * J n c x)
      (riemannianVolumeMeasure I M g)) ∧
    (∀ n (b c : P n), Integrable
      (fun x => g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x))
      (riemannianVolumeMeasure I M g)) ∧
    (∀ n (b c : P n),
      ⟪((b : Q) : TensorH1Compl g 0 0), ((c : Q) : TensorH1Compl g 0 0)⟫_ℝ =
        (∫ x, J n b x * J n c x ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g) ∧
    (∀ n (b c : P n),
      scalarMinimalEnergy g ((b : Q) : TensorH1Compl g 0 0)
        ((c : Q) : TensorH1Compl g 0 0) =
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g) ∧
    (∀ n (b : P n), ‖((b : Q) : TensorH1Compl g 0 0)‖ ^ 2 =
      (∫ x, (J n b x) ^ 2 ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n b) x)
        ∂riemannianVolumeMeasure I M g) ∧
    let C : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
      Set.range (fun i => scalarH1ToL2 g (a i : TensorH1Compl g 0 0))
    let F : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
      ⋃ n, Set.range (fun b : P n => (hmem n b).toLp (J n b))
    let R : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
      Set.range (fun A : Q => scalarH1ToL2 g (A : TensorH1Compl g 0 0))
    closure C = closure F ∧ closure F = closure R ∧
    ∀ A : Q,
      scalarH1ToL2 g (A : TensorH1Compl g 0 0) ∈ closure C ∧
      scalarH1ToL2 g (A : TensorH1Compl g 0 0) ∈ closure F ∧
      let q : ∀ n, P n := fun n => scalarRelativeCountableProjection g D v hv n A
      let w : ℕ → M → ℝ := fun n => J n (q n)
      let e : ℕ → TensorH1Compl g 0 0 := fun n =>
        (A : TensorH1Compl g 0 0) - (((q n) : Q) : TensorH1Compl g 0 0)
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n) ∧ HasCompactSupport (w n) ∧ tsupport (w n) ⊆ D) ∧
      Tendsto (fun n => ((q n) : Q)) atTop (𝓝 A) ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (w n) (hJ n (q n)).1 (hJ n (q n)).2.1⟩ :
          SmoothCcTensorH1 g 0 0)) atTop (𝓝 (A : TensorH1Compl g 0 0)) ∧
      Tendsto (fun n => scalarH1ToL2 g (((q n) : Q) : TensorH1Compl g 0 0))
        atTop (𝓝 (scalarH1ToL2 g (A : TensorH1Compl g 0 0))) ∧
      Tendsto (fun n => (hmem n (q n)).toLp (w n))
        atTop (𝓝 (scalarH1ToL2 g (A : TensorH1Compl g 0 0))) ∧
      (∀ n, 0 ≤ scalarMinimalEnergy g (e n) (e n)) ∧
      Tendsto (fun n => scalarMinimalEnergy g (e n) (e n)) atTop (𝓝 0) := by
  obtain ⟨v, hv, hd⟩ := exists_dense_supportedScalar_family g D
  let Q := scalarRelativeFormDomain g D
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P := scalarRelativeCountableSpan g D v hv
  change DenseRange a at hd
  obtain ⟨hfd, hmono, J, hJ, hmem, hJi, hcoh, hcom, hclass, hmass, hgrad, hpair,
    henergy, hnorm⟩ := exists_coherent_scalarRelativeCountableSpan_realization g D v hv
  have hgen (i : ℕ) : a i ∈ P (i + 1) :=
    Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩
  have hdP : Dense (⋃ n, (P n : Set Q)) := by
    apply hd.mono
    rintro x ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i + 1, hgen i⟩
  let j : Q →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  let C : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
    Set.range (fun i => scalarH1ToL2 g (a i : TensorH1Compl g 0 0))
  let F : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
    ⋃ n, Set.range (fun b : P n => (hmem n b).toLp (J n b))
  let R : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
    Set.range (fun A : Q => scalarH1ToL2 g (A : TensorH1Compl g 0 0))
  have hC (A : Q) : scalarH1ToL2 g (A : TensorH1Compl g 0 0) ∈ closure C := by
    have hh := j.continuous.range_subset_closure_image_dense hd (Set.mem_range_self A)
    change j A ∈ closure (Set.range (fun i => j (a i)))
    rw [Set.range_comp']
    exact hh
  have hCF : C ⊆ F := by
    rintro x ⟨i, rfl⟩
    refine Set.mem_iUnion.mpr ⟨i + 1, ⟨⟨a i, hgen i⟩, ?_⟩⟩
    exact (hclass (i + 1) ⟨a i, hgen i⟩).symm
  have hFR : F ⊆ R := by
    intro x hx
    obtain ⟨n, b, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨(b : Q), hclass n b⟩
  have hRC : R ⊆ closure C := by
    rintro x ⟨A, rfl⟩
    exact hC A
  have heqCF : closure C = closure F := by
    apply le_antisymm (closure_mono hCF)
    exact closure_minimal (hFR.trans hRC) isClosed_closure
  have heqFR : closure F = closure R := by
    apply le_antisymm (closure_mono hFR)
    exact closure_minimal (hRC.trans (closure_mono hCF)) isClosed_closure
  refine ⟨v, hv, hd, hdP, hfd, hmono, J, hJ, hmem, hJi, hcoh, hcom, hclass,
    hmass, hgrad, hpair, henergy, hnorm, heqCF, heqFR, ?_⟩
  intro A
  refine ⟨hC A, (closure_mono hCF) (hC A), ?_⟩
  let q : ∀ n, P n := fun n => scalarRelativeCountableProjection g D v hv n A
  let w : ℕ → M → ℝ := fun n => J n (q n)
  let e : ℕ → TensorH1Compl g 0 0 := fun n =>
    (A : TensorH1Compl g 0 0) - (((q n) : Q) : TensorH1Compl g 0 0)
  have hlimQ : Tendsto (fun n => ((q n) : Q)) atTop (𝓝 A) :=
    scalarRelativeCountableProjection_tendsto g D v hv hmono hdP A
  have hlimH : Tendsto (fun n => (((q n) : Q) : TensorH1Compl g 0 0)) atTop
      (𝓝 (A : TensorH1Compl g 0 0)) :=
    (continuous_subtype_val.tendsto A).comp hlimQ
  have hlimj : Tendsto (fun n => scalarH1ToL2 g (((q n) : Q) : TensorH1Compl g 0 0))
      atTop (𝓝 (scalarH1ToL2 g (A : TensorH1Compl g 0 0))) :=
    ((scalarH1ToL2 g).continuous.tendsto (A : TensorH1Compl g 0 0)).comp hlimH
  have hrawLift (n : ℕ) : smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (w n) (hJ n (q n)).1 (hJ n (q n)).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = (((q n) : Q) : TensorH1Compl g 0 0) := hcom n (q n)
  have hrawClass (n : ℕ) : (hmem n (q n)).toLp (w n) =
      scalarH1ToL2 g (((q n) : Q) : TensorH1Compl g 0 0) := (hclass n (q n)).symm
  have hlimRawH : Tendsto (fun n => smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (w n) (hJ n (q n)).1 (hJ n (q n)).2.1⟩ :
        SmoothCcTensorH1 g 0 0)) atTop (𝓝 (A : TensorH1Compl g 0 0)) := by
    simpa only [hrawLift] using hlimH
  have hlimRawL : Tendsto (fun n => (hmem n (q n)).toLp (w n))
      atTop (𝓝 (scalarH1ToL2 g (A : TensorH1Compl g 0 0))) := by
    simpa only [hrawClass] using hlimj
  have he0 : Tendsto e atTop (𝓝 (0 : TensorH1Compl g 0 0)) := by
    have hcA : Tendsto (fun _ : ℕ => (A : TensorH1Compl g 0 0)) atTop
        (𝓝 (A : TensorH1Compl g 0 0)) := tendsto_const_nhds
    simpa only [e, sub_self] using hcA.sub hlimH
  have hje0 : Tendsto (fun n => scalarH1ToL2 g (e n)) atTop
      (𝓝 (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g))) := by
    simpa only [map_zero, Function.comp_def] using
      ((scalarH1ToL2 g).continuous.tendsto (0 : TensorH1Compl g 0 0)).comp he0
  have hform (n : ℕ) : scalarMinimalEnergy g (e n) (e n) =
      ‖e n‖ ^ 2 - ‖scalarH1ToL2 g (e n)‖ ^ 2 := by
    have hh := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (e n)
    linarith
  have hE0 : Tendsto (fun n => scalarMinimalEnergy g (e n) (e n)) atTop (𝓝 0) := by
    simpa only [hform, norm_zero, zero_pow two_ne_zero, sub_self] using
      (he0.norm.pow 2).sub (hje0.norm.pow 2)
  exact ⟨(fun n => hJ n (q n)), hlimQ, hlimRawH, hlimj, hlimRawL,
    (fun n => scalarMinimalEnergy_nonneg g (e n)), hE0⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
