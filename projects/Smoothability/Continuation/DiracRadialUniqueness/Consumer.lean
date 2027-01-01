import Continuation.DiracRadialUniqueness.All
import Smoothability.Topology.TangentSpinConnectionRegularity

/-! Original spinor-map uniqueness, and a singular-center counterexample probe. -/
noncomputable section
open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)
private local instance spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance spinorFinite (x : M) : FiniteDimensional ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance spinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

example :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ R T : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u, ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p) →
      (∀ u, ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, T y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p) →
      R p = T p →
    ∀ b : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) 1 b p → b p = 0 →
      (∀ u, ∀ᶠ q in 𝓝 p, s.spinConnection (fun y => R y u) q
        (mgradient I (normalPhase p U) q) + b q • R q u = 0) →
      (∀ u, ∀ᶠ q in 𝓝 p, s.spinConnection (fun y => T y u) q
        (mgradient I (normalPhase p U) q) + b q • T q u = 0) →
      ∀ᶠ q in 𝓝 p, R q = T q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU R T hR hT hRT b hb hb₀ hrR hrT
  have h := eventually_eq_of_covariantDerivative_normalPhase_family s.spinConnection
    (s.spinorConnectionChart p) hU (s.smoothFrameLiftCover.mem_cover p)
    (R := fun y => (R y).restrictScalars ℝ) (T := fun y => (T y).restrictScalars ℝ)
    hR hT (congrArg (fun L => L.restrictScalars ℝ) hRT) hb hb₀ hrR hrT
  filter_upwards [h] with q hq
  exact ContinuousLinearMap.ext (fun u => congrArg (fun L => L u) hq)

end Smoothability.TangentSpinLift

open scoped Topology in
example :
    (∀ x : ℝ, fderiv ℝ (fun y : ℝ => y) x x =
      (ContinuousLinearMap.id ℝ ℝ) x) ∧
    ¬((fun x : ℝ => x) =ᶠ[𝓝 0] (0 : ℝ → ℝ)) := by
  constructor
  · intro x
    simp
  · intro h
    have hd := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h.fderiv_eq
    norm_num at hd
