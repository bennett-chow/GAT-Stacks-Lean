import Continuation.DiracResidualContinuity.GeneralContinuity
import Continuation.DiracResidualBounds.ScalarIteration

/-! Continuous original graph-forcing families from joint continuity of operator iterates. -/

noncomputable section

open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {s : TangentSpinLift I M}

private local instance consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private local instance graphSpinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]

/-- Joint continuity of the first three original operator iterates produces continuous
actual smooth residual and graph-forcing families in their original L2 norms. -/
theorem exists_continuous_original_graph_family
    (R : P → ∀ y : M, s.spinorCore.Fiber y)
    (hR : ∀ p, ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (R p y)))
    (hjoint : ∀ j ≤ 2,
      let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
        s.spinCurvatureEndomorphism y (σ y)
      Continuous (fun q : P × M => TotalSpace.mk' S q.2 (((L^[j]) (R q.1)) q.2))) :
    ∃ r Φ : P → s.SmoothSpinorL2,
      Continuous r ∧ Continuous Φ ∧
      (∀ p y, s.toSpinorSection (r p) y = R p y) ∧
      ∀ p y,
        let L := fun σ z => rawBundleConnLap s.metric s.spinConnection σ z -
          s.spinCurvatureEndomorphism z (σ z)
        s.toSpinorSection (Φ p) y = s.toSpinorSection (r p) y -
          (2 : ℝ) • L (s.toSpinorSection (r p)) y + L (L (s.toSpinorSection (r p))) y := by
  let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
    s.spinCurvatureEndomorphism y (σ y)
  have hs (j : ℕ) (p : P) : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (((L^[j]) (R p)) y)) := by
    rw [← contMDiffOn_univ]
    exact contMDiffOn_iterate_originalHeatOperator s isOpen_univ (hR p).contMDiffOn j
  let A : ℕ → P → s.SmoothSpinorL2 := fun j p => ⟨(L^[j]) (R p), hs j p⟩
  have hA (j : ℕ) (hj : j ≤ 2) : Continuous (A j) := by
    apply s.continuous_smoothSpinorL2_of_joint_continuous
    exact hjoint j hj
  let r := A 0
  let Φ := fun p => A 0 p - (2 : ℂ) • A 1 p + A 2 p
  refine ⟨r, Φ, hA 0 (by omega), ((hA 0 (by omega)).sub
    ((hA 1 (by omega)).const_smul (2 : ℂ))).add (hA 2 le_rfl), ?_, ?_⟩
  · intro p y
    rfl
  · intro p y
    have hr : (s.toSpinorSection (r p) : ∀ y : M, s.spinorCore.Fiber y) = R p := rfl
    dsimp only
    rw [hr]
    change (L^[0]) (R p) y - (2 : ℂ) • (L^[1]) (R p) y + (L^[2]) (R p) y = _
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      ofNat_smul_eq_nsmul, two_nsmul]
    rfl

end Smoothability.SpinSpinCCompatibility
