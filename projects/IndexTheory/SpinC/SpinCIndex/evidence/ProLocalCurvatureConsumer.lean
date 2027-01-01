import SpinCIndex.evidence.ProCocycleColumnConsumer
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections

/-! Local smooth frames evaluate the SAME intrinsic bundle curvature.
The cutoff extensions used in the proof agree near the point; no global
trivialization or global smoothness of a locally chosen frame is assumed. -/

noncomputable section
open Bundle Manifold DifferentialGeometry Filter Set
open DifferentialGeometry.Geometry.Curvature
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProLocalCurvatureConsumer

section General
variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V)
  [hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

private theorem covApply_mdiff_local {x : M}
    {X : ∀ y, TangentSpace I y} {Z : ∀ y, V y}
    (hX : ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (T% X) x)
    (hZ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% Z) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (covApply cov X Z)) x :=
  ((hcov.contMDiffAt (m := 1) hZ (by norm_num)).mdifferentiableAt (by simp)).clm_bundle_apply
    (hX.mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] hcov in
private theorem covApply_germ_eq {x : M}
    {X X' : ∀ y, TangentSpace I y} {Z Z' : ∀ y, V y}
    (hZ : ∀ᶠ y in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Z) y)
    (hZ' : ∀ᶠ y in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Z') y)
    (hXeq : X =ᶠ[𝓝 x] X') (hZeq : ∀ᶠ y in 𝓝 x, Z y = Z' y) :
    ∀ᶠ y in 𝓝 x, covApply cov X Z y = covApply cov X' Z' y := by
  filter_upwards [hZ, hZ', hXeq, (eventually_eventually_nhds.2 hZeq)] with y hy hy' hXy hZy
  change cov Z y (X y) = cov Z' y (X' y)
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hy hy' univ_mem hZy, hXy]

/-- The covariant-curvature expression depends only on the three smooth germs.
Both occurrences of the differentiated section and the Lie bracket are kept. -/
theorem curvature_germ_congr {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X X' Y Y' : ∀ y, TangentSpace I y} {Z Z' : ∀ y, V y}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% X) U)
    (hX' : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% X') U)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% Y) U)
    (hY' : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% Y') U)
    (hZ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% Z) U)
    (hZ' : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% Z') U)
    (hXeq : X =ᶠ[𝓝 x] X') (hYeq : Y =ᶠ[𝓝 x] Y') (hZeq : ∀ᶠ y in 𝓝 x, Z y = Z' y) :
    riemannSec cov X Y Z x = riemannSec cov X' Y' Z' x := by
  have hZa : ∀ᶠ y in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Z) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hZ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hZa' : ∀ᶠ y in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% Z') y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hZ'.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcx := covApply_germ_eq cov hZa hZa' hXeq hZeq
  have hcy := covApply_germ_eq cov hZa hZa' hYeq hZeq
  have hdX := covApply_mdiff_local cov
    ((hX.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
    ((hZ.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
  have hdX' := covApply_mdiff_local cov
    ((hX'.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
    ((hZ'.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
  have hdY := covApply_mdiff_local cov
    ((hY.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
    ((hZ.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
  have hdY' := covApply_mdiff_local cov
    ((hY'.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
    ((hZ'.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
  unfold riemannSec
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hdY hdY' univ_mem hcy,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hdX hdX' univ_mem hcx,
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hZa.self_of_nhds hZa'.self_of_nhds univ_mem hZeq,
    hXeq.self_of_nhds, hYeq.self_of_nhds, hXeq.mlieBracket_vectorField_eq hYeq]

variable [CompleteSpace E] [I.Boundaryless]

/-- Evaluate the actual intrinsic bundle curvature using fields and sections
smooth only on an open neighborhood. Global extensions are constructed with
cutoffs, used through their germs, and do not alter the original connection. -/
theorem intrinsic_curvature_eq_local {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X Y : ∀ y, TangentSpace I y} {Z : ∀ y, V y}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% X) U)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% Y) U)
    (hZ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% Z) U) :
    riemannOp cov x (X x) (Y x) (Z x) = riemannSec cov X Y Z x := by
  obtain ⟨X', hXe⟩ := exists_contMDiffSection_eqOn_nhd
    (s := fun _ : Unit => X) (fun _ => hX) hU hx
  obtain ⟨Y', hYe⟩ := exists_contMDiffSection_eqOn_nhd
    (s := fun _ : Unit => Y) (fun _ => hY) hU hx
  obtain ⟨Z', hZe⟩ := exists_contMDiffSection_eqOn_nhd
    (s := fun _ : Unit => Z) (fun _ => hZ) hU hx
  have hxg : (fun y => X' () y) =ᶠ[𝓝 x] X := hXe.mono (fun _ h => h ())
  have hyg : (fun y => Y' () y) =ᶠ[𝓝 x] Y := hYe.mono (fun _ h => h ())
  have hzg : ∀ᶠ y in 𝓝 x, Z' () y = Z y := hZe.mono (fun _ h => h ())
  rw [← hxg.self_of_nhds, ← hyg.self_of_nhds, ← hzg.self_of_nhds,
    riemannOp_apply_smooth cov (X' ()).contMDiff (Y' ()).contMDiff (Z' ()).contMDiff]
  exact curvature_germ_congr cov hU hx (X' ()).contMDiff.contMDiffOn hX
    (Y' ()).contMDiff.contMDiffOn hY (Z' ()).contMDiff.contMDiffOn hZ hxg hyg hzg

/-- Tensoriality for locally smooth data: only the three values at the point
matter. This permits comparison of a cocycle frame and an independently
constructed radial frame without globalizing either frame. -/
theorem curvature_local_pointwise_congr {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X X' Y Y' : ∀ y, TangentSpace I y} {Z Z' : ∀ y, V y}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% X) U)
    (hX' : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% X') U)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% Y) U)
    (hY' : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% Y') U)
    (hZ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% Z) U)
    (hZ' : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% Z') U)
    (hXeq : X x = X' x) (hYeq : Y x = Y' x) (hZeq : Z x = Z' x) :
    riemannSec cov X Y Z x = riemannSec cov X' Y' Z' x := by
  rw [← intrinsic_curvature_eq_local cov hU hx hX hY hZ,
    ← intrinsic_curvature_eq_local cov hU hx hX' hY' hZ', hXeq, hYeq, hZeq]

#check @curvature_local_pointwise_congr
#print axioms curvature_local_pointwise_congr
#check @curvature_germ_congr
#print axioms curvature_germ_congr
#check @intrinsic_curvature_eq_local
#print axioms intrinsic_curvature_eq_local
end General

section Original
open ProCocycleColumnConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- The actual intrinsic positive spinor curvature in its actual cocycle chart.
Only local smoothness of the vector fields is used. -/
theorem originalPositiveIntrinsicCurvature_eq_cocycleForm
    [CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞]
    (i : ι) {U : Set M} (hU : IsOpen U) (hUi : U ⊆ C.baseSet i) {x : M} (hx : x ∈ U)
    (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% X) U)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% Y) U)
    (w : positiveSpinors) :
    positiveChartCoframe C i x
      (riemannOp A.positiveCovariantDerivative x (X x) (Y x)
        ((positiveChartCoframe C i x).symm w)) =
      (mvfderiv I (fun y => A.positiveForm i y (Y y)) x (X x) -
        mvfderiv I (fun y => A.positiveForm i y (X y)) x (Y x) +
        A.positiveForm i x (X x) * A.positiveForm i x (Y x) -
        A.positiveForm i x (Y x) * A.positiveForm i x (X x) -
        A.positiveForm i x (VectorField.mlieBracket I X Y x)) w := by
  have hZ : ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, (positiveChartCoframe C i y).symm w⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) U :=
    fun y hy => (positiveChartCoframe_inverse_smooth C i (hUi hy) w).contMDiffWithinAt
  rw [intrinsic_curvature_eq_local A.positiveCovariantDerivative hU hx hX hY hZ]
  exact originalPositiveCurvature_eq_cocycleForm C A i (hUi hx) X Y
    ((hX.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
    ((hY.contMDiffAt (hU.mem_nhds hx)).of_le (by simp)) w

/-- The same intrinsic curvature comparison for the original negative bundle. -/
theorem originalNegativeIntrinsicCurvature_eq_cocycleForm
    [CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞]
    (i : ι) {U : Set M} (hU : IsOpen U) (hUi : U ⊆ C.baseSet i) {x : M} (hx : x ∈ U)
    (X Y : ∀ y, TangentSpace I y)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% X) U)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞ (T% Y) U)
    (w : negativeSpinors) :
    negativeChartCoframe C i x
      (riemannOp A.negativeCovariantDerivative x (X x) (Y x)
        ((negativeChartCoframe C i x).symm w)) =
      (mvfderiv I (fun y => A.negativeForm i y (Y y)) x (X x) -
        mvfderiv I (fun y => A.negativeForm i y (X y)) x (Y x) +
        A.negativeForm i x (X x) * A.negativeForm i x (Y x) -
        A.negativeForm i x (Y x) * A.negativeForm i x (X x) -
        A.negativeForm i x (VectorField.mlieBracket I X Y x)) w := by
  have hZ : ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, (negativeChartCoframe C i y).symm w⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) U :=
    fun y hy => (negativeChartCoframe_inverse_smooth C i (hUi hy) w).contMDiffWithinAt
  rw [intrinsic_curvature_eq_local A.negativeCovariantDerivative hU hx hX hY hZ]
  exact originalNegativeCurvature_eq_cocycleForm C A i (hUi hx) X Y
    ((hX.contMDiffAt (hU.mem_nhds hx)).of_le (by simp))
    ((hY.contMDiffAt (hU.mem_nhds hx)).of_le (by simp)) w

#check @originalPositiveIntrinsicCurvature_eq_cocycleForm
#print axioms originalPositiveIntrinsicCurvature_eq_cocycleForm
#check @originalNegativeIntrinsicCurvature_eq_cocycleForm
#print axioms originalNegativeIntrinsicCurvature_eq_cocycleForm
end Original
end IndexTheory.SpinCIndex.ProLocalCurvatureConsumer
