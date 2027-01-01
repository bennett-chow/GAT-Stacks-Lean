import Continuation.SpinCCompatibility.NativeChiralCompatibility

/-! # Equality of the actual native chiral Dirac operators -/

noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Matrix Topology
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
open Spin4.BundleSquareTransport4.Helpers
local notation "S" => Fin 4 → ℂ
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance NativeDiracCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance NativeDiracCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance NativeDiracCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance NativeDiracCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance NativeDiracCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance NativeDiracCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance NativeDiracCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance NativeDiracCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance NativeDiracCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance NativeDiracCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance NativeDiracCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance NativeDiracCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance NativeDiracCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeDiracCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance NativeDiracCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance


/-- The donor's actual native Dirac operator intertwines with the accepted original
positive chiral operator under the constructed smooth bundle equivalences. -/
theorem nativeDiracPlus_intertwines (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => TotalSpace.mk' E(1) y (ψ y)) x) :
    Spin4.bundleDiracPlus (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover) (fun y => positiveFiberEquiv s y (ψ y)) x =
      negativeFiberEquiv s x (s.positiveSpinorDirac ψ x) := by
  let c := s.smoothFrameLiftCover
  let A := spinCConnectionForms c
  let φ : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2
  have hx := c.mem_cover x
  have hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (φ y)) x :=
    (s.contMDiff_positiveSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have hi : (s.chiralSpinorInclusion (-1) ⟨x, s.positiveSpinorDirac ψ x⟩).2 =
      s.spinorDirac φ x :=
    congrArg (fun z : s.spinorCore.TotalSpace => id (α := S) z.2)
      (s.positiveSpinorDirac_inclusion x ψ hψ)
  have ht : ((id (α := Spin4.negativeSpinors)
      (negativeFiberEquiv s x (s.positiveSpinorDirac ψ x))) : Spin4.SpinorFiber) =
      modelEquiv (originalCoordinates s x x (s.spinorDirac φ x)) := by
    exact (chiralFiberEquiv_coe s (-1) x (s.positiveSpinorDirac ψ x)).trans
      (congrArg (fun z => modelEquiv (originalCoordinates s x x z)) hi)
  apply Subtype.ext
  rw [Spin4.bundleDiracPlus_selectedFormula]
  change (∑ a : Fin 4,
    (Spin4.chiralSymbolPlus (EuclideanSpace.single a 1)
      (id (α := Spin4.positiveSpinors)
        (A.positiveCovariantDerivative (fun y => positiveFiberEquiv s y (ψ y)) x
          (((metricCoframe c x x).toContinuousLinearEquiv s.metric).symm
            (EuclideanSpace.single a 1)))) : Spin4.SpinorFiber)) =
      ((id (α := Spin4.negativeSpinors)
        (negativeFiberEquiv s x (s.positiveSpinorDirac ψ x))) : Spin4.SpinorFiber)
  rw [ht, original_dirac_canonical_formula s x x hx φ hφ]
  apply Finset.sum_congr rfl
  intro a _
  rw [chiralSymbolPlus_coe, fiberSymbol_axis, metricCoframe_symm_single c x x hx]
  exact congrArg (Spin4.matrixAction (Spin4.clifford a))
    ((positiveConnection_native s ψ x hψ (c.frameColumn x a x)).trans
      (original_connection_coordinates s x x hx φ hφ (c.frameColumn x a x)))

/-- The donor's actual native Dirac operator intertwines with the accepted original
negative chiral operator under the constructed smooth bundle equivalences. -/
theorem nativeDiracMinus_intertwines (ψ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => TotalSpace.mk' E((-1)) y (ψ y)) x) :
    Spin4.bundleDiracMinus (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover) (fun y => negativeFiberEquiv s y (ψ y)) x =
      positiveFiberEquiv s x (s.negativeSpinorDirac ψ x) := by
  let c := s.smoothFrameLiftCover
  let A := spinCConnectionForms c
  let φ : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2
  have hx := c.mem_cover x
  have hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (φ y)) x :=
    (s.contMDiff_negativeSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have hi : (s.chiralSpinorInclusion 1 ⟨x, s.negativeSpinorDirac ψ x⟩).2 =
      s.spinorDirac φ x :=
    congrArg (fun z : s.spinorCore.TotalSpace => id (α := S) z.2)
      (s.negativeSpinorDirac_inclusion x ψ hψ)
  have ht : ((id (α := Spin4.positiveSpinors)
      (positiveFiberEquiv s x (s.negativeSpinorDirac ψ x))) : Spin4.SpinorFiber) =
      modelEquiv (originalCoordinates s x x (s.spinorDirac φ x)) := by
    exact (chiralFiberEquiv_coe s 1 x (s.negativeSpinorDirac ψ x)).trans
      (congrArg (fun z => modelEquiv (originalCoordinates s x x z)) hi)
  apply Subtype.ext
  rw [Spin4.bundleDiracMinus_selectedFormula]
  change (∑ a : Fin 4,
    (Spin4.chiralSymbolMinus (EuclideanSpace.single a 1)
      (id (α := Spin4.negativeSpinors)
        (A.negativeCovariantDerivative (fun y => negativeFiberEquiv s y (ψ y)) x
          (((metricCoframe c x x).toContinuousLinearEquiv s.metric).symm
            (EuclideanSpace.single a 1)))) : Spin4.SpinorFiber)) =
      ((id (α := Spin4.positiveSpinors)
        (positiveFiberEquiv s x (s.negativeSpinorDirac ψ x))) : Spin4.SpinorFiber)
  rw [ht, original_dirac_canonical_formula s x x hx φ hφ]
  apply Finset.sum_congr rfl
  intro a _
  rw [chiralSymbolMinus_coe, fiberSymbol_axis, metricCoframe_symm_single c x x hx]
  exact congrArg (Spin4.matrixAction (Spin4.clifford a))
    ((negativeConnection_native s ψ x hψ (c.frameColumn x a x)).trans
      (original_connection_coordinates s x x hx φ hφ (c.frameColumn x a x)))

end Smoothability.SpinSpinCCompatibility
