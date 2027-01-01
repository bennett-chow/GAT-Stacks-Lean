import SpinCIndex.evidence.ProColumnConnectionConsumer
import SpinCIndex.evidence.ProHermitianMetricConsumer
import IndexTheory.SpinCIndex.ConnectionColumnCurvature

/-! Canonical local unitary frames of the original cocycle bundles. Their
inverse sections are smooth on the actual chart, and the original column
connection is exactly the supplied spin-c connection form there. No global
smooth frame, curvature formula or geometric square is assumed. -/

noncomputable section
open Bundle DifferentialGeometry Filter
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProCocycleColumnConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

local instance : FiniteDimensional ℝ positiveSpinors :=
  FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors :=
  FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)

/-- The original positive cocycle chart, as a complex unitary fiber map.
It is total as a fiber map; smoothness is asserted only on its actual chart. -/
def positiveChartCoframe (i : ι) (x : M) :
    C.positiveCore.Fiber x ≃ₗᵢ[ℂ] positiveSpinors :=
  spinCPositiveEquiv (C.transition (C.indexAt x) i x)

/-- The original negative chart of the same cocycle. -/
def negativeChartCoframe (i : ι) (x : M) :
    C.negativeCore.Fiber x ≃ₗᵢ[ℂ] negativeSpinors :=
  spinCNegativeEquiv (C.transition (C.indexAt x) i x)

theorem positiveChartCoframe_apply (i : ι) (x : M) (v : C.positiveCore.Fiber x) :
    positiveChartCoframe C i x v = (C.positiveCore.localTriv i ⟨x, v⟩).2 := rfl

theorem negativeChartCoframe_apply (i : ι) (x : M) (v : C.negativeCore.Fiber x) :
    negativeChartCoframe C i x v = (C.negativeCore.localTriv i ⟨x, v⟩).2 := rfl

/-- Smoothness of actual constant-coordinate sections follows from the original
bundle atlas. It is not a new smooth-frame hypothesis. -/
theorem positiveChartCoframe_inverse_smooth (i : ι) {x : M}
    (hx : x ∈ C.baseSet i) (w : positiveSpinors) :
    ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, (positiveChartCoframe C i y).symm w⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) x := by
  let e := C.positiveRealCore.localTriv i
  let : MemTrivializationAtlas e := ⟨⟨i, rfl⟩⟩
  apply (e.contMDiffAt_section_iff (IB := I) hx).mpr
  change ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞
    (fun y => positiveChartCoframe C i y ((positiveChartCoframe C i y).symm w)) x
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞ (fun _ : M => w) x)

theorem negativeChartCoframe_inverse_smooth (i : ι) {x : M}
    (hx : x ∈ C.baseSet i) (w : negativeSpinors) :
    ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, (negativeChartCoframe C i y).symm w⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) x := by
  let e := C.negativeRealCore.localTriv i
  let : MemTrivializationAtlas e := ⟨⟨i, rfl⟩⟩
  apply (e.contMDiffAt_section_iff (IB := I) hx).mpr
  change ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞
    (fun y => negativeChartCoframe C i y ((negativeChartCoframe C i y).symm w)) x
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞ (fun _ : M => w) x)

variable [I.Boundaryless]

/-- The actual positive column connection in its original cocycle chart is
exactly the supplied positive spin-c form, including its sign. -/
theorem originalPositiveColumn_eq_cocycleForm (A : SpinCConnectionForms4 C)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    columnConnectionForm A.positiveCovariantDerivative
      (realUnitaryCoframe (positiveChartCoframe C i)) x = A.positiveForm i x := by
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro w
  rw [columnConnectionForm_apply A.positiveCovariantDerivative _
    (fun v => (positiveChartCoframe_inverse_smooth C i hx v).of_le (by simp))]
  change (C.positiveCore.localTriv i
    ⟨x, A.positiveCovariantDerivative (fun y => (positiveChartCoframe C i y).symm w) x X⟩).2 = _
  rw [A.positiveCovariantDerivative_localFormula
    ((positiveChartCoframe_inverse_smooth C i hx w).mdifferentiableAt (by simp)) i hx X]
  have hc : coreChartCoordinates C.positiveRealCore i
      (fun y => (positiveChartCoframe C i y).symm w) = fun _ : M => w := by
    funext y
    exact (positiveChartCoframe C i y).apply_symm_apply w
  rw [hc, mvfderiv_const]
  exact zero_add _

theorem originalNegativeColumn_eq_cocycleForm (A : SpinCConnectionForms4 C)
    (i : ι) {x : M} (hx : x ∈ C.baseSet i) :
    columnConnectionForm A.negativeCovariantDerivative
      (realUnitaryCoframe (negativeChartCoframe C i)) x = A.negativeForm i x := by
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro w
  rw [columnConnectionForm_apply A.negativeCovariantDerivative _
    (fun v => (negativeChartCoframe_inverse_smooth C i hx v).of_le (by simp))]
  change (C.negativeCore.localTriv i
    ⟨x, A.negativeCovariantDerivative (fun y => (negativeChartCoframe C i y).symm w) x X⟩).2 = _
  rw [A.negativeCovariantDerivative_localFormula
    ((negativeChartCoframe_inverse_smooth C i hx w).mdifferentiableAt (by simp)) i hx X]
  have hc : coreChartCoordinates C.negativeRealCore i
      (fun y => (negativeChartCoframe C i y).symm w) = fun _ : M => w := by
    funext y
    exact (negativeChartCoframe C i y).apply_symm_apply w
  rw [hc, mvfderiv_const]
  exact zero_add _

variable [IsManifold I ∞ M] [T2Space M]
attribute [local instance] ProHermitianMetricConsumer.originalPositiveRealMetric
  ProHermitianMetricConsumer.originalNegativeRealMetric

/-- The original positive covariant-curvature commutator is Cartan's expression
for the supplied cocycle form. The Lie bracket is retained for moving fields.
Smoothness of the ORIGINAL connection remains an explicit upstream input. -/
theorem originalPositiveCurvature_eq_cocycleForm (A : SpinCConnectionForms4 C)
    [CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    (i : ι) {x : M} (hx : x ∈ C.baseSet i)
    (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 1 (T% X) x)
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 1 (T% Y) x)
    (w : positiveSpinors) :
    positiveChartCoframe C i x
      (A.positiveCovariantDerivative
          (fun y => A.positiveCovariantDerivative
            (fun z => (positiveChartCoframe C i z).symm w) y (Y y)) x (X x) -
        A.positiveCovariantDerivative
          (fun y => A.positiveCovariantDerivative
            (fun z => (positiveChartCoframe C i z).symm w) y (X y)) x (Y x) -
        A.positiveCovariantDerivative (fun z => (positiveChartCoframe C i z).symm w)
          x (VectorField.mlieBracket I X Y x)) =
      (mvfderiv I (fun y => A.positiveForm i y (Y y)) x (X x) -
        mvfderiv I (fun y => A.positiveForm i y (X y)) x (Y x) +
        A.positiveForm i x (X x) * A.positiveForm i x (Y x) -
        A.positiveForm i x (Y x) * A.positiveForm i x (X x) -
        A.positiveForm i x (VectorField.mlieBracket I X Y x)) w := by
  have hq : ∀ᶠ y in 𝓝 x, ∀ v : positiveSpinors,
      ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 2
        (fun z => (⟨z, (realUnitaryCoframe (positiveChartCoframe C i) z).symm v⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) y := by
    filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy v
    exact (positiveChartCoframe_inverse_smooth C i hy v).of_le (by simp)
  have hfield (Z : ∀ y, TangentSpace I y) :
      (fun y => columnConnectionForm A.positiveCovariantDerivative
        (realUnitaryCoframe (positiveChartCoframe C i)) y (Z y)) =ᶠ[𝓝 x]
        (fun y => A.positiveForm i y (Z y)) := by
    filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
    rw [originalPositiveColumn_eq_cocycleForm C A i hy]
  have hc := column_curvature_constFrame A.positiveCovariantDerivative
    (realUnitaryCoframe (positiveChartCoframe C i)) hq X Y hX hY w
  have hd (Z : ∀ y, TangentSpace I y) :
      mvfderiv I (fun y => columnConnectionForm A.positiveCovariantDerivative
        (realUnitaryCoframe (positiveChartCoframe C i)) y (Z y)) x =
        mvfderiv I (fun y => A.positiveForm i y (Z y)) x := by
    unfold mvfderiv
    rw [(hfield Z).mfderiv_eq]
    rfl
  rw [hd X, hd Y, originalPositiveColumn_eq_cocycleForm C A i hx] at hc
  exact hc

/-- The same original curvature identity on the negative chiral bundle. -/
theorem originalNegativeCurvature_eq_cocycleForm (A : SpinCConnectionForms4 C)
    [CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (i : ι) {x : M} (hx : x ∈ C.baseSet i)
    (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 1 (T% X) x)
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 1 (T% Y) x)
    (w : negativeSpinors) :
    negativeChartCoframe C i x
      (A.negativeCovariantDerivative
          (fun y => A.negativeCovariantDerivative
            (fun z => (negativeChartCoframe C i z).symm w) y (Y y)) x (X x) -
        A.negativeCovariantDerivative
          (fun y => A.negativeCovariantDerivative
            (fun z => (negativeChartCoframe C i z).symm w) y (X y)) x (Y x) -
        A.negativeCovariantDerivative (fun z => (negativeChartCoframe C i z).symm w)
          x (VectorField.mlieBracket I X Y x)) =
      (mvfderiv I (fun y => A.negativeForm i y (Y y)) x (X x) -
        mvfderiv I (fun y => A.negativeForm i y (X y)) x (Y x) +
        A.negativeForm i x (X x) * A.negativeForm i x (Y x) -
        A.negativeForm i x (Y x) * A.negativeForm i x (X x) -
        A.negativeForm i x (VectorField.mlieBracket I X Y x)) w := by
  have hq : ∀ᶠ y in 𝓝 x, ∀ v : negativeSpinors,
      ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 2
        (fun z => (⟨z, (realUnitaryCoframe (negativeChartCoframe C i) z).symm v⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) y := by
    filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy v
    exact (negativeChartCoframe_inverse_smooth C i hy v).of_le (by simp)
  have hfield (Z : ∀ y, TangentSpace I y) :
      (fun y => columnConnectionForm A.negativeCovariantDerivative
        (realUnitaryCoframe (negativeChartCoframe C i)) y (Z y)) =ᶠ[𝓝 x]
        (fun y => A.negativeForm i y (Z y)) := by
    filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
    rw [originalNegativeColumn_eq_cocycleForm C A i hy]
  have hc := column_curvature_constFrame A.negativeCovariantDerivative
    (realUnitaryCoframe (negativeChartCoframe C i)) hq X Y hX hY w
  have hd (Z : ∀ y, TangentSpace I y) :
      mvfderiv I (fun y => columnConnectionForm A.negativeCovariantDerivative
        (realUnitaryCoframe (negativeChartCoframe C i)) y (Z y)) x =
        mvfderiv I (fun y => A.negativeForm i y (Z y)) x := by
    unfold mvfderiv
    rw [(hfield Z).mfderiv_eq]
    rfl
  rw [hd X, hd Y, originalNegativeColumn_eq_cocycleForm C A i hx] at hc
  exact hc

#check @originalPositiveCurvature_eq_cocycleForm
#print axioms originalPositiveCurvature_eq_cocycleForm
#check @originalNegativeCurvature_eq_cocycleForm
#print axioms originalNegativeCurvature_eq_cocycleForm

#check @positiveChartCoframe
#print axioms positiveChartCoframe
#check @negativeChartCoframe
#print axioms negativeChartCoframe
#check @positiveChartCoframe_apply
#print axioms positiveChartCoframe_apply
#check @negativeChartCoframe_apply
#print axioms negativeChartCoframe_apply
#check @positiveChartCoframe_inverse_smooth
#print axioms positiveChartCoframe_inverse_smooth
#check @negativeChartCoframe_inverse_smooth
#print axioms negativeChartCoframe_inverse_smooth
#check @originalPositiveColumn_eq_cocycleForm
#print axioms originalPositiveColumn_eq_cocycleForm
#check @originalNegativeColumn_eq_cocycleForm
#print axioms originalNegativeColumn_eq_cocycleForm

end IndexTheory.SpinCIndex.ProCocycleColumnConsumer
