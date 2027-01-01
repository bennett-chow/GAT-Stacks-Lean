import Continuation.DiracEulerJet.NativeCoefficients
import Continuation.DiracEulerJet.NativeRadial
import Continuation.DiracEulerJet.WeightedDerivative

/-! Removing the actual leading scalar weight from the original transport recurrence. -/
noncomputable section
open Bundle Filter Set IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)
private abbrev spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] spinorNorm
private abbrev spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
attribute [local instance] spinorSpace
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

private abbrev spinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
attribute [local instance] spinorComplexSpace
private local instance spinorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
private local instance spinorChartMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance


/-- The same original coefficient and source admit smooth complex matrices whose
normalization by the leading scalar weight satisfies the unweighted Euler recurrence. -/
theorem exists_smooth_normalized_spinor_recurrence :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (p : M) {U : Set (TangentSpace I p)}, IsNormalDomain I M p U →
    ∀ {W : Set M}, IsOpen W → p ∈ W →
    ∀ B₀ B F : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y,
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) 1
        (fun y => (⟨y, B₀ y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ u : s.spinorCore.Fiber p, ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, B y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) W) →
      (∀ u : s.spinorCore.Fiber p, ContMDiffAt I (I.prod 𝓘(ℝ, S)) ∞
        (fun y => (⟨y, F y u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) p) →
    ∀ (a : M → ℝ) (k : ℝ),
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p,
        s.spinConnection (fun z => B₀ z u) y
          (mgradient I (Smoothability.normalPhase p U) y) + a y • B₀ y u = 0) →
      (∀ y ∈ W, ∀ u : s.spinorCore.Fiber p,
        s.spinConnection (fun z => B z u) y
          (mgradient I (Smoothability.normalPhase p U) y) + (k + a y) • B y u = F y u) →
    ∀ P : TangentSpace I p → S ≃L[ℝ] S,
      ContDiffAt ℝ ∞ (fun v => (P v).toContinuousLinearMap) 0 →
      (∀ᶠ v in 𝓝 0, ∃ Q : S ≃L[ℂ] S, Q.restrictScalars ℝ = P v) →
    ∀ q : TangentSpace I p → ℝ, ContDiffAt ℝ ∞ q 0 → q 0 ≠ 0 →
    let e := s.spinorConnectionChart p
    let f := riemannianExp I M p
    (∀ᶠ v in 𝓝 0,
      gaugeTransformConnectionForm (chartConnectionForm s.spinConnection e f) P v v = 0) →
    (∀ᶠ v in 𝓝 0, ∀ u : S,
      (P v).symm (e.continuousLinearMapAt ℝ (f v) (B₀ (f v) (e.symmL ℝ p u))) = q v • u) →
    ∃ C T : TangentSpace I p → S →L[ℂ] S,
      ContDiffAt ℝ ∞ C 0 ∧ ContDiffAt ℝ ∞ T 0 ∧
      (∀ᶠ v in 𝓝 0, (C v).restrictScalars ℝ = (P v).symm.toContinuousLinearMap.comp
        ((e.continuousLinearMapAt ℝ (f v)).comp
          (((B (f v)).restrictScalars ℝ).comp (e.symmL ℝ p)))) ∧
      (∀ᶠ v in 𝓝 0, (T v).restrictScalars ℝ = (P v).symm.toContinuousLinearMap.comp
        ((e.continuousLinearMapAt ℝ (f v)).comp
          (((F (f v)).restrictScalars ℝ).comp (e.symmL ℝ p)))) ∧
      ContDiffAt ℝ ∞ (fun v => (q v)⁻¹ • C v) 0 ∧
      (∀ᶠ v in 𝓝 0,
        fderiv ℝ (fun w => (q w)⁻¹ • C w) v v + k • ((q v)⁻¹ • C v) =
          (q v)⁻¹ • T v) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p U hU W hW hpW B₀ B F hB₀ hB hF a k hlead htransport P hP hcomplex
    q hq hq0 hrad hscalar
  let e := s.spinorConnectionChart p
  let f := riemannianExp I M p
  have hf : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ f 0 :=
    contMDiffAt_riemannianExp (hU.subset_expDomain hU.zero_mem)
  have hf0 : f 0 = p := riemannianExp_zero p
  have he : f 0 ∈ s.smoothFrameLiftCover.cover p := by
    rw [hf0]
    exact s.smoothFrameLiftCover.mem_cover p
  obtain ⟨C, hC, hCreal⟩ := s.exists_smooth_complex_spinor_coefficients p hf he B
    (fun u => by simpa only [hf0] using (hB u).contMDiffAt (hW.mem_nhds hpW))
    P hP hcomplex
  obtain ⟨T, hT, hTreal⟩ := s.exists_smooth_complex_spinor_coefficients p hf he F
    (fun u => by simpa only [hf0] using hF u) P hP hcomplex
  refine ⟨C, T, hC, hT, hCreal, hTreal, (hq.inv hq0).smul hC, ?_⟩
  have hWe : ∀ᶠ v in 𝓝 0, f v ∈ W :=
    hf.continuousAt.preimage_mem_nhds (hW.mem_nhds (hf0 ▸ hpW))
  have hevent : ∀ᶠ v in 𝓝 0, f v ∈ e.baseSet :=
    hf.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  have hP₁ : ContDiffAt ℝ 1 (fun v => (P v).toContinuousLinearMap) 0 := hP.of_le (by simp)
  have hC₁ : ContDiffAt ℝ 1 C 0 := hC.of_le (by simp)
  have hq₁ : ContDiffAt ℝ 1 q 0 := hq.of_le (by simp)
  filter_upwards [hU.isOpen.mem_nhds hU.zero_mem, hWe, hevent, hrad,
    hP₁.eventually (by simp), hC₁.eventually (by simp), hq₁.eventually (by simp),
    hq.continuousAt.eventually_ne hq0, hscalar.eventually_nhds,
    hCreal.eventually_nhds, hTreal] with v hv hw hev hr hPv hCv hqv hqne hs hc ht
  have hpd := hPv.differentiableAt one_ne_zero
  have hcd := hCv.differentiableAt one_ne_zero
  have hqd := hqv.differentiableAt one_ne_zero
  have hweight : fderiv ℝ q v v + a (f v) * q v = 0 := by
    let u : S := fun _ => 1
    have hg : (fun w => q w • u) =ᶠ[𝓝 v]
        fun w => (P w).symm
          (e.continuousLinearMapAt ℝ (f w) (B₀ (f w) (e.symmL ℝ p u))) :=
      hs.mono fun w hsw => (hsw u).symm
    have hd := congrArg (fun L : TangentSpace I p →L[ℝ] S => L v)
      (hqd.hasFDerivAt.smul_const u).fderiv
    have h := normalChartGauge_radial_equation s.spinConnection e hU hv
      (((hB₀ (e.symmL ℝ p u)).contMDiffAt (hW.mem_nhds hw)).mdifferentiableAt one_ne_zero)
      hev P hpd hr (a (f v)) 0 (hlead (f v) hw (e.symmL ℝ p u))
    change fderiv ℝ _ v v + a (f v) • _ = _ at h
    rw [← hg.fderiv_eq, ← hg.self_of_nhds, hd, map_zero, map_zero] at h
    have hu := congrArg (fun z : S => (z 0).re) h
    simpa only [ContinuousLinearMap.smulRight_apply, u, Pi.smul_apply,
      Pi.add_apply, Pi.zero_apply, Complex.real_smul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, mul_one, mul_zero, sub_zero, Complex.zero_re] using hu
  have hrec : fderiv ℝ C v v + (k + a (f v)) • C v = T v := by
    refine s.spinor_coefficients_radial_equation p hU v hv hev B F ?_ P hpd hr C hcd hc
      (T v) (fun u => congrArg (fun L : S →L[ℝ] S => L u) ht) (k + a (f v)) ?_
    · intro u
      exact ((hB u).contMDiffAt (hW.mem_nhds hw)).mdifferentiableAt (by simp)
    · intro u
      exact htransport (f v) hw u
  exact (fderiv_inv_smul_add_of_weight_equation hqd hcd hqne v (a (f v)) k hweight).trans
    (congrArg ((q v)⁻¹ • ·) hrec)

end Smoothability.TangentSpinLift
