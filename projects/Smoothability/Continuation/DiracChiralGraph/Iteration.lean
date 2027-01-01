import Continuation.DiracChiralGraph.Projection
import Continuation.DiracResidualBounds.ScalarIteration

/-! Every finite original heat-operator power and its graph polynomial commute with chirality. -/
noncomputable section
open Bundle Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
attribute [local instance] NativeChiralCompatibility_local_1 NativeChiralCompatibility_local_2
  NativeChiralCompatibility_local_3 NativeChiralCompatibility_local_4
  NativeChiralCompatibility_local_5 NativeChiralCompatibility_local_6
  NativeChiralCompatibility_local_7 NativeChiralCompatibility_local_8
  NativeChiralCompatibility_local_9 NativeChiralCompatibility_local_10
  NativeChiralCompatibility_local_11 NativeChiralCompatibility_local_12
  NativeChiralCompatibility_local_13 NativeChiralCompatibility_local_14
  NativeChiralCompatibility_local_15
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
local notation "E₊" => Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)
local notation "E₋" => Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] (s : TangentSpinLift I M)
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)

local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover

private local instance fullFiberNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance fullFiberReal (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance fullFiberFinite (x : M) : FiniteDimensional ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)

private local instance positiveFiberAdd (x : M) : IsTopologicalAddGroup (V₊ x) :=
  inferInstanceAs (IsTopologicalAddGroup Spin4.positiveSpinors)
private local instance negativeFiberAdd (x : M) : IsTopologicalAddGroup (V₋ x) :=
  inferInstanceAs (IsTopologicalAddGroup Spin4.negativeSpinors)
private local instance positiveFiberSMul (x : M) : ContinuousSMul ℝ (V₊ x) :=
  inferInstanceAs (ContinuousSMul ℝ Spin4.positiveSpinors)
private local instance negativeFiberSMul (x : M) : ContinuousSMul ℝ (V₋ x) :=
  inferInstanceAs (ContinuousSMul ℝ Spin4.negativeSpinors)


/-- Every finite original heat-operator power commutes with the actual positive projection. -/
theorem positiveNativeConnectionLaplace_iterate_projection
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (j : ℕ) (x : M) :
    let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
      s.spinCurvatureEndomorphism y (σ y)
    let Lc := fun σ y => rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative σ y -
      positiveNativeCurvatureEndomorphism s y (σ y)
    positiveNativeSpinorProjection s x (((L^[j]) ψ) x) =
      ((Lc^[j]) (fun y => positiveNativeSpinorProjection s y (ψ y))) x := by
  let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
    s.spinCurvatureEndomorphism y (σ y)
  let Lc := fun σ y => rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative σ y -
    positiveNativeCurvatureEndomorphism s y (σ y)
  change positiveNativeSpinorProjection s x (((L^[j]) ψ) x) =
    ((Lc^[j]) (fun y => positiveNativeSpinorProjection s y (ψ y))) x
  have hs (k : ℕ) : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (((L^[k]) ψ) y)) :=
    contMDiffOn_univ.mp (contMDiffOn_iterate_originalHeatOperator s isOpen_univ hψ.contMDiffOn k)
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    have hp := positiveNativeConnectionLaplace_projection s ((L^[j]) ψ) (hs j) x
    have heq : (fun y => positiveNativeSpinorProjection s y (((L^[j]) ψ) y)) =
        ((Lc^[j]) (fun y => positiveNativeSpinorProjection s y (ψ y))) := funext ih
    exact hp.trans (congrArg (fun σ => Lc σ x) heq)

/-- The original graph polynomial projects to the actual positive graph polynomial. -/
theorem positiveNativeConnectionLaplace_graph_projection
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
      s.spinCurvatureEndomorphism y (σ y)
    let Lc := fun σ y => rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative σ y -
      positiveNativeCurvatureEndomorphism s y (σ y)
    let Pc := fun y => positiveNativeSpinorProjection s y (ψ y)
    positiveNativeSpinorProjection s x (ψ x - (2 : ℝ) • L ψ x + L (L ψ) x) =
      Pc x - (2 : ℝ) • Lc Pc x + Lc (Lc Pc) x := by
  have h1 := positiveNativeConnectionLaplace_iterate_projection s ψ hψ 1 x
  have h2 := positiveNativeConnectionLaplace_iterate_projection s ψ hψ 2 x
  simp only [Function.iterate_one] at h1
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h2
  dsimp only
  rw [map_add, map_sub, ContinuousLinearMap.map_smul_of_tower, h1, h2]


/-- Every finite original heat-operator power commutes with the actual negative projection. -/
theorem negativeNativeConnectionLaplace_iterate_projection
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
    (j : ℕ) (x : M) :
    let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
      s.spinCurvatureEndomorphism y (σ y)
    let Lc := fun σ y => rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative σ y -
      negativeNativeCurvatureEndomorphism s y (σ y)
    negativeNativeSpinorProjection s x (((L^[j]) ψ) x) =
      ((Lc^[j]) (fun y => negativeNativeSpinorProjection s y (ψ y))) x := by
  let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
    s.spinCurvatureEndomorphism y (σ y)
  let Lc := fun σ y => rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative σ y -
    negativeNativeCurvatureEndomorphism s y (σ y)
  change negativeNativeSpinorProjection s x (((L^[j]) ψ) x) =
    ((Lc^[j]) (fun y => negativeNativeSpinorProjection s y (ψ y))) x
  have hs (k : ℕ) : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (((L^[k]) ψ) y)) :=
    contMDiffOn_univ.mp (contMDiffOn_iterate_originalHeatOperator s isOpen_univ hψ.contMDiffOn k)
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    have hp := negativeNativeConnectionLaplace_projection s ((L^[j]) ψ) (hs j) x
    have heq : (fun y => negativeNativeSpinorProjection s y (((L^[j]) ψ) y)) =
        ((Lc^[j]) (fun y => negativeNativeSpinorProjection s y (ψ y))) := funext ih
    exact hp.trans (congrArg (fun σ => Lc σ x) heq)

/-- The original graph polynomial projects to the actual negative graph polynomial. -/
theorem negativeNativeConnectionLaplace_graph_projection
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
      s.spinCurvatureEndomorphism y (σ y)
    let Lc := fun σ y => rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative σ y -
      negativeNativeCurvatureEndomorphism s y (σ y)
    let Pc := fun y => negativeNativeSpinorProjection s y (ψ y)
    negativeNativeSpinorProjection s x (ψ x - (2 : ℝ) • L ψ x + L (L ψ) x) =
      Pc x - (2 : ℝ) • Lc Pc x + Lc (Lc Pc) x := by
  have h1 := negativeNativeConnectionLaplace_iterate_projection s ψ hψ 1 x
  have h2 := negativeNativeConnectionLaplace_iterate_projection s ψ hψ 2 x
  simp only [Function.iterate_one] at h1
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h2
  dsimp only
  rw [map_add, map_sub, ContinuousLinearMap.map_smul_of_tower, h1, h2]

end Smoothability.SpinSpinCCompatibility
