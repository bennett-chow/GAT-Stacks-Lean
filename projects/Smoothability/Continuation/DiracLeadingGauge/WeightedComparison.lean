import Continuation.DiracLeadingIdentification.NativeUniqueness
import Continuation.DiracLeadingAmplitude.WeightedConnection

/-! Identifying the same leading coefficient using the original parallel transport. -/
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

/-- A normalized leading coefficient equals the reciprocal-density multiple of the
same original normalized parallel transport. The scalar radial law is checked explicitly. -/
theorem spinor_leading_eq_inv_sqrt_parallel :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U V : Set (TangentSpace I p)},
      IsNormalDomain I M p U → IsNormalDomain I M p V →
    ∀ B R : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u, ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, B y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p) →
      (∀ u, ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, R y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p) →
      B p = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) →
      R p = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) →
    ∀ J : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ J p → J p = 1 →
      (∀ᶠ q in 𝓝 p, mvfderiv I J q (mgradient I (normalPhase p V) q) =
        (laplaceBeltrami I (normalPhase p V) q - 4) * J q) →
      (∀ u, ∀ᶠ q in 𝓝 p, s.spinConnection (fun y => B y u) q
        (mgradient I (normalPhase p U) q) +
          ((laplaceBeltrami I (normalPhase p U) q - 4) / 2) • B q u = 0) →
      (∀ u, ∀ᶠ q in 𝓝 p, s.spinConnection (fun y => R y u) q
        (mgradient I (normalPhase p V) q) = 0) →
      ∀ᶠ q in 𝓝 p, B q = (Real.sqrt (J q))⁻¹ • R q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U V hU hV B R hB hR hB₀ hR₀ J hJ hJ₀ hJrad hBtr hRpar
  let A := fun y => (Real.sqrt (J y))⁻¹ • R y
  have hpos₀ : 0 < J p := by rw [hJ₀]; norm_num
  have hweight : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (Real.sqrt (J y))⁻¹) p :=
    ((Real.contDiffAt_sqrt hpos₀.ne').contMDiffAt.comp p hJ).inv₀
      (Real.sqrt_pos.mpr hpos₀).ne'
  have hA (u : s.spinorCore.Fiber p) : ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => (⟨y, A y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p :=
    hweight.smul_section (hR u)
  have hA₀ : A p = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber p) := by
    apply ContinuousLinearMap.ext
    intro u
    change (Real.sqrt (J p))⁻¹ • R p u = u
    rw [hJ₀, Real.sqrt_one, inv_one, one_smul, hR₀]
    rfl
  apply s.spinor_leading_transport_eventuallyEq p hU hV B A hB hA hB₀ hA₀ hBtr
  intro u
  have hpos : ∀ᶠ q in 𝓝 p, 0 < J q :=
    hJ.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos₀)
  have hJn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    (hJ.of_le (by simp))
  have hRn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
    ((hR u).of_le (by simp))
  filter_upwards [hpos, hJn, hRn, hJrad, hRpar u] with q hq hJq hRq hJrq hRqpar
  have hw := s.spinConnection.inv_sqrt_smul_apply
    (hRq.mdifferentiableAt (by simp)) (hJq.mdifferentiableAt (by simp)) hq
    (mgradient I (normalPhase p V) q)
  rw [hRqpar, smul_zero, hJrq, zero_sub] at hw
  have hfrac : ((laplaceBeltrami I (normalPhase p V) q - 4) * J q) / (2 * J q) =
      (laplaceBeltrami I (normalPhase p V) q - 4) / 2 := by field_simp [hq.ne']
  rw [hfrac] at hw
  change s.spinConnection (fun y => A y u) q (mgradient I (normalPhase p V) q) =
    -(((laplaceBeltrami I (normalPhase p V) q - 4) / 2) • A q u) at hw
  rw [hw]
  exact neg_add_cancel _

end Smoothability.TangentSpinLift
