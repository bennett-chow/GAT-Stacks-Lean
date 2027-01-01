import Continuation.DiracLeadingIdentification.PhaseGerm
import Continuation.DiracRadialUniqueness.All
import Smoothability.Topology.TangentSpinConnectionRegularity

/-! Uniqueness of the original normalized leading spinor transport coefficient. -/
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

/-- Normalized leading spinor coefficients solving the original Gaussian transport
law agree near the center, even when their original normal domains differ. -/
theorem spinor_leading_transport_eventuallyEq :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U V : Set (TangentSpace I p)},
      IsNormalDomain I M p U → IsNormalDomain I M p V →
    ∀ B T : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u, ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, B y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p) →
      (∀ u, ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, T y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p) →
      B p = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) →
      T p = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) →
      (∀ u, ∀ᶠ q in 𝓝 p, s.spinConnection (fun y => B y u) q
        (mgradient I (normalPhase p U) q) +
          ((laplaceBeltrami I (normalPhase p U) q - 4) / 2) • B q u = 0) →
      (∀ u, ∀ᶠ q in 𝓝 p, s.spinConnection (fun y => T y u) q
        (mgradient I (normalPhase p V) q) +
          ((laplaceBeltrami I (normalPhase p V) q - 4) / 2) • T q u = 0) →
      ∀ᶠ q in 𝓝 p, B q = T q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U V hU hV B T hB hT hB₀ hT₀ hrB hrT
  let δ : M → ℝ := fun q => (laplaceBeltrami I (normalPhase p U) q - 4) / 2
  have hδ : ContMDiffAt I 𝓘(ℝ, ℝ) 1 δ p :=
    ((contMDiffOn_normalPhase_transport_weight hU 4).contMDiffAt
      (hU.isOpen_image.mem_nhds hU.self_mem_image)).of_le (by simp)
  have hδ₀ : δ p = 0 := by
    let u : s.spinorCore.Fiber p := fun _ => 1
    have hu : u ≠ 0 := by
      intro h
      have h0 := congrArg (fun v : s.spinorCore.Fiber p => v 0) h
      change (1 : ℂ) = 0 at h0
      exact one_ne_zero h0
    have h := (hrB u).self_of_nhds
    rw [mgradient_normalPhase_self hU, map_zero, zero_add, hB₀,
      ContinuousLinearMap.id_apply] at h
    exact (smul_eq_zero.mp h).resolve_right hu
  have hder := normalPhase_derivatives_eventuallyEq hU hV
  have hrT' (u : s.spinorCore.Fiber p) : ∀ᶠ q in 𝓝 p,
      s.spinConnection (fun y => T y u) q (mgradient I (normalPhase p U) q) +
        δ q • T q u = 0 := by
    filter_upwards [hder.1, hder.2, hrT u] with q hg hl ht
    dsimp only [δ]
    rw [hg, hl]
    exact ht
  have h := eventually_eq_of_covariantDerivative_normalPhase_family s.spinConnection
    (s.spinorConnectionChart p) hU (s.smoothFrameLiftCover.mem_cover p)
    (R := fun y => (B y).restrictScalars ℝ) (T := fun y => (T y).restrictScalars ℝ)
    hB hT (congrArg (fun L => L.restrictScalars ℝ) (hB₀.trans hT₀.symm)) hδ hδ₀ hrB hrT'
  filter_upwards [h] with q hq
  exact ContinuousLinearMap.ext (fun u => congrArg (fun L => L u) hq)

end Smoothability.TangentSpinLift
