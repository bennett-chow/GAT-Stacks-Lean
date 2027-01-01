import Continuation.SpinCCompatibility.NativeChiralCompatibility
import Continuation.SpinCCompatibility.Donor.ConnectionEnergy4
import Smoothability.Topology.TangentSpinorGradient
import Smoothability.Topology.TangentSpinorHermitianRegularity

/-! # Preservation of the actual Hermitian pairings and connection energy -/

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

local instance HermitianEnergyCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance HermitianEnergyCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance HermitianEnergyCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance HermitianEnergyCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance HermitianEnergyCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance HermitianEnergyCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance HermitianEnergyCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
local instance HermitianEnergyCompatibility_local_8
    (r : ℂ) (x : M) : IsTopologicalAddGroup ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup E(r))
local instance HermitianEnergyCompatibility_local_9
    (r : ℂ) (x : M) : ContinuousSMul ℝ ((s.chiralSpinorCore r).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ E(r))
local instance HermitianEnergyCompatibility_local_10
    (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r
local instance HermitianEnergyCompatibility_local_11
    (r : ℂ) : VectorBundle ℝ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_realVectorBundle r
local instance HermitianEnergyCompatibility_local_12
    (r : ℂ) : VectorBundle ℂ E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas_vectorBundle r
local instance HermitianEnergyCompatibility_local_13
    : ContMDiffVectorBundle ∞ E(1) (s.chiralSpinorCore 1).Fiber I :=
  s.positiveSpinorSmoothAtlas_contMDiffVectorBundle
local instance HermitianEnergyCompatibility_local_14
    : ContMDiffVectorBundle ∞ E(-1) (s.chiralSpinorCore (-1)).Fiber I :=
  s.negativeSpinorSmoothAtlas_contMDiffVectorBundle
local instance HermitianEnergyCompatibility_local_15
    (r : ℂ) (a : M) : MemTrivializationAtlas (originalChiralChart s r a) := by
  unfold originalChiralChart
  infer_instance



/-- Actual smooth chart coordinates preserve the accepted Hermitian fiber pairing. -/
theorem originalCoordinates_hermitian (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ φ : s.spinorCore.Fiber x) :
    spinorHermitian (originalCoordinates s a x ψ) (originalCoordinates s a x φ) =
      s.spinorHermitianFiber x ψ φ := by
  simp only [originalCoordinates]
  rw [
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
      (s.spinorConnectionChart a) hx ψ,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ)
      (s.spinorConnectionChart a) hx φ]
  exact s.spinorHermitianFiber_connectionChart a x hx ψ φ

/-- The positive bundle equivalence preserves the actual Hermitian metric. -/
theorem positiveFiberEquiv_hermitian (x : M) (ψ φ : (s.chiralSpinorCore 1).Fiber x) :
    inner ℂ (positiveFiberEquiv s x ψ) (positiveFiberEquiv s x φ) =
      s.spinorHermitianFiber x (s.chiralSpinorInclusion 1 ⟨x, ψ⟩).2
        (s.chiralSpinorInclusion 1 ⟨x, φ⟩).2 := by
  exact (congrArg₂ (inner ℂ)
    (chiralFiberEquiv_coe s 1 x ψ) (chiralFiberEquiv_coe s 1 x φ)).trans
    ((model_hermitian _ _).trans
      (originalCoordinates_hermitian s x x (s.smoothFrameLiftCover.mem_cover x) _ _))

/-- Pairing native positive covariant derivatives gives the same original fiber form. -/
theorem positiveConnection_pairing (ψ φ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => TotalSpace.mk' E(1) y (ψ y)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => TotalSpace.mk' E(1) y (φ y)) x) (v w : TangentSpace I x) :
    inner ℂ
      ((spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative
        (fun y => positiveFiberEquiv s y (ψ y)) x v)
      ((spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative
        (fun y => positiveFiberEquiv s y (φ y)) x w) =
      s.spinorHermitianFiber x
        (s.spinConnection (fun y =>
          (id (α := s.spinorCore.Fiber y) (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2)) x v)
        (s.spinConnection (fun y =>
          (id (α := s.spinorCore.Fiber y) (s.chiralSpinorInclusion 1 ⟨y, φ y⟩).2)) x w) := by
  exact (congrArg₂ (inner ℂ)
    (positiveConnection_native s ψ x hψ v) (positiveConnection_native s φ x hφ w)).trans
    ((model_hermitian _ _).trans
      (originalCoordinates_hermitian s x x (s.smoothFrameLiftCover.mem_cover x) _ _))

/-- The donor's actual coframe-independent covariant energy is the original gradient pairing. -/
theorem positiveConnection_energy (ψ φ : ∀ y, (s.chiralSpinorCore 1).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => TotalSpace.mk' E(1) y (ψ y)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
      (fun y => TotalSpace.mk' E(1) y (φ y)) x) :
    Spin4.ConnectionEnergy4.covariantEnergy
      (spinCConnectionForms s.smoothFrameLiftCover).positiveCovariantDerivative s.metric
      (fun y => positiveFiberEquiv s y (ψ y)) (fun y => positiveFiberEquiv s y (φ y)) x =
      s.spinorGradientHermitian (fun y =>
          (id (α := s.spinorCore.Fiber y) (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2))
        (fun y =>
          (id (α := s.spinorCore.Fiber y) (s.chiralSpinorInclusion 1 ⟨y, φ y⟩).2)) x := by
  rw [Spin4.ConnectionEnergy4.covariantEnergy_coframe _ _ _ _ x
    (metricCoframe s.smoothFrameLiftCover x x),
    s.spinorGradientHermitian_inChart x x (s.smoothFrameLiftCover.mem_cover x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [metricCoframe_symm_single s.smoothFrameLiftCover x x
    (s.smoothFrameLiftCover.mem_cover x)]
  exact positiveConnection_pairing s ψ φ x hψ hφ _ _

/-- The negative bundle equivalence preserves the actual Hermitian metric. -/
theorem negativeFiberEquiv_hermitian (x : M) (ψ φ : (s.chiralSpinorCore (-1)).Fiber x) :
    inner ℂ (negativeFiberEquiv s x ψ) (negativeFiberEquiv s x φ) =
      s.spinorHermitianFiber x (s.chiralSpinorInclusion (-1) ⟨x, ψ⟩).2
        (s.chiralSpinorInclusion (-1) ⟨x, φ⟩).2 := by
  exact (congrArg₂ (inner ℂ)
    (chiralFiberEquiv_coe s (-1) x ψ) (chiralFiberEquiv_coe s (-1) x φ)).trans
    ((model_hermitian _ _).trans
      (originalCoordinates_hermitian s x x (s.smoothFrameLiftCover.mem_cover x) _ _))

/-- Pairing native negative covariant derivatives gives the same original fiber form. -/
theorem negativeConnection_pairing (ψ φ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => TotalSpace.mk' E((-1)) y (ψ y)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => TotalSpace.mk' E((-1)) y (φ y)) x) (v w : TangentSpace I x) :
    inner ℂ
      ((spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative
        (fun y => negativeFiberEquiv s y (ψ y)) x v)
      ((spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative
        (fun y => negativeFiberEquiv s y (φ y)) x w) =
      s.spinorHermitianFiber x
        (s.spinConnection (fun y =>
          (id (α := s.spinorCore.Fiber y) (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2)) x v)
        (s.spinConnection (fun y =>
          (id (α := s.spinorCore.Fiber y) (s.chiralSpinorInclusion (-1) ⟨y, φ y⟩).2)) x w) := by
  exact (congrArg₂ (inner ℂ)
    (negativeConnection_native s ψ x hψ v) (negativeConnection_native s φ x hφ w)).trans
    ((model_hermitian _ _).trans
      (originalCoordinates_hermitian s x x (s.smoothFrameLiftCover.mem_cover x) _ _))

/-- The donor's actual coframe-independent covariant energy is the original gradient pairing. -/
theorem negativeConnection_energy (ψ φ : ∀ y, (s.chiralSpinorCore (-1)).Fiber y)
    (x : M) (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => TotalSpace.mk' E((-1)) y (ψ y)) x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E((-1))))
      (fun y => TotalSpace.mk' E((-1)) y (φ y)) x) :
    Spin4.ConnectionEnergy4.covariantEnergy
      (spinCConnectionForms s.smoothFrameLiftCover).negativeCovariantDerivative s.metric
      (fun y => negativeFiberEquiv s y (ψ y)) (fun y => negativeFiberEquiv s y (φ y)) x =
      s.spinorGradientHermitian (fun y =>
          (id (α := s.spinorCore.Fiber y) (s.chiralSpinorInclusion (-1) ⟨y, ψ y⟩).2))
        (fun y =>
          (id (α := s.spinorCore.Fiber y) (s.chiralSpinorInclusion (-1) ⟨y, φ y⟩).2)) x := by
  rw [Spin4.ConnectionEnergy4.covariantEnergy_coframe _ _ _ _ x
    (metricCoframe s.smoothFrameLiftCover x x),
    s.spinorGradientHermitian_inChart x x (s.smoothFrameLiftCover.mem_cover x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [metricCoframe_symm_single s.smoothFrameLiftCover x x
    (s.smoothFrameLiftCover.mem_cover x)]
  exact negativeConnection_pairing s ψ φ x hψ hφ _ _

end Smoothability.SpinSpinCCompatibility
