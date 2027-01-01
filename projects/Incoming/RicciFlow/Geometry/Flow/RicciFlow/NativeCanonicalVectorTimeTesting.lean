/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricFluxTimeDual
import RicciFlow.Analysis.Sobolev.VectorH1CountableCore
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorLocalDual
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Multiplication

/-! # canonical vector mass against time-dependent H1 tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
private lemma dual_path_testing {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {T : ℝ} (p : timeH1 (V →L[ℝ] ℝ) T)
    (a : V →L[ℝ] ℝ) (flux massR : ℝ → V →L[ℝ] ℝ)
    (mass : Icc (0 : ℝ) T → V →L[ℝ] ℝ)
    (hi : p.initial = a) (hf : p.deriv =ᵐ[timeMeasure T] flux)
    (hm : ∀ t : Icc (0 : ℝ) T, p.toFun t = mass t)
    (hmR : ∀ r (hr : r ∈ Icc (0 : ℝ) T), mass ⟨r, hr⟩ = massR r)
    (ζ : timeH1 V T) :
    let P := fun t : Icc (0 : ℝ) T => mass t (ζ.toFun t)
    let R := fun r : ℝ => flux r (ζ.toFun r) + massR r (ζ.deriv r)
    ∃! z : timeH1 ℝ T,
      z.initial = a ζ.initial ∧ (z.deriv =ᵐ[timeMeasure T] R) ∧
      (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
      (∀ a b : Icc (0 : ℝ) T,
        IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) := by
  intro P R
  obtain ⟨z, hzi, hzt, hzd⟩ := exists_timeH1_clm_apply p ζ
  have hzR : z.deriv =ᵐ[timeMeasure T] R := by
    filter_upwards [hzd, hf, ae_restrict_mem measurableSet_Icc] with r hzr hfr hr
    change z.deriv r = flux r (ζ.toFun r) + massR r (ζ.deriv r)
    rw [hzr, hfr, hm ⟨r, hr⟩, hmR r hr]
  have hzP (t : Icc (0 : ℝ) T) : z.toFun t = P t := by
    exact (hzt t t.property).trans (DFunLike.congr_fun (hm t) (ζ.toFun t))
  refine ⟨z, ⟨?_, hzR, hzP, ?_⟩, ?_⟩
  · simpa only [hi] using hzi
  · intro a b
    have he := ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc a.property b.property)) le_rfl) hzR
    refine ⟨(z.intervalIntegrable_deriv a.property b.property).congr_ae he, ?_⟩
    rw [← hzP b, ← hzP a, z.toFun_sub_toFun a.property b.property]
    exact intervalIntegral.integral_congr_ae_restrict he
  · intro z' hz'
    apply timeH1.ext (hz'.1.trans (hzi.trans (congrArg (fun L => L ζ.initial) hi)).symm)
    exact Lp.ext (hz'.2.1.trans hzR.symm)

private lemma strengthen_dual_path_testing {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {T N : ℝ}
    (a : V →L[ℝ] ℝ) (flux massR : ℝ → V →L[ℝ] ℝ)
    (mass : Icc (0 : ℝ) T → V →L[ℝ] ℝ)
    (hmR : ∀ r (hr : r ∈ Icc (0 : ℝ) T), mass ⟨r, hr⟩ = massR r)
    (h : ∃! p : timeH1 (V →L[ℝ] ℝ) T,
      (∀ v, p.initial v = a v) ∧ (p.deriv =ᵐ[timeMeasure T] flux) ∧
      (∀ (t : Icc (0 : ℝ) T) v, p.toFun t v = mass t v) ∧ ‖p.deriv‖ ≤ N) :
    ∃! p : timeH1 (V →L[ℝ] ℝ) T,
      (∀ v, p.initial v = a v) ∧ (p.deriv =ᵐ[timeMeasure T] flux) ∧
      (∀ (t : Icc (0 : ℝ) T) v, p.toFun t v = mass t v) ∧ ‖p.deriv‖ ≤ N ∧
      ∀ ζ : timeH1 V T,
        let P := fun t : Icc (0 : ℝ) T => mass t (ζ.toFun t)
        let R := fun r : ℝ => flux r (ζ.toFun r) + massR r (ζ.deriv r)
        ∃! z : timeH1 ℝ T,
          z.initial = a ζ.initial ∧ (z.deriv =ᵐ[timeMeasure T] R) ∧
          (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
          (∀ a b : Icc (0 : ℝ) T,
            IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) := by
  obtain ⟨p, hp, hu⟩ := h
  refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, ?_⟩, ?_⟩
  · intro ζ
    exact dual_path_testing p a flux massR mass (ContinuousLinearMap.ext hp.1)
      hp.2.1 (fun t => ContinuousLinearMap.ext (hp.2.2.1 t)) hmR ζ
  · intro p' hp'
    exact hu p' ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩



set_option maxHeartbeats 1200000 in
-- Elaborate the retained canonical witnesses after the recorded default timeout.
def nativeCanonicalVectorTimeTestingContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    let F := (hw V).choose
    let b := (hw V).choose_spec.choose
    ∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
      (_hcomp : HasCompactSupport χ) (_hsupp : tsupport χ ⊆ (V.val : Set M)),
      let χV := fun x : V.val => χ x
      let hχV := hχ.comp contMDiff_subtype_val
      ∃ Aχ Bχ : ℝ, ∃ hAχ : 0 ≤ Aχ, ∃ hBχ : 0 ≤ Bχ,
        ∃ haχ : ∀ x, |χV x| ≤ Aχ,
        ∃ hbχ : ∀ x, Real.sqrt (qV.inner x (gradFun qV χV x) (gradFun qV χV x)) ≤ Bχ,
          let Lχ := vectorH1Mul qV χV hχV Aχ Bχ hAχ hBχ haχ hbχ
          let j := TensorH1ComplToTensorL2 qV 1 0
          ∃ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
            (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ (V.val : Set M)),
            (∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧
            let Hψ := (hw V).choose_spec.choose_spec.2 ψ hψ hcψ hsψ
            let M₀ := Hψ.choose_spec.choose_spec.choose_spec.choose
            ∃ C : ℝ, 1 ≤ C ∧ ∀ Z : Test,
              let u := (exists_unique_native_source_open_extension q V.val
                Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose b
              let Y := (Hψ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose
              ∃! p : timeH1 (TensorH1Compl qV 1 0 →L[ℝ] ℝ) T,
                (∀ z, p.initial z = ⟪u, j (Lχ z)⟫_ℝ) ∧
                (p.deriv =ᵐ[timeMeasure T] fun r =>
                  (vectorMetricFamilyFlux qV g F.metricBound F.connectionBound F.ricciBound
                    (pr r) (Y r)).comp Lχ) ∧
                (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z =
                  vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t) (j (Lχ z))) ∧
                ‖p.deriv‖ ≤ C * Real.sqrt M₀ ∧
                ∀ ζ : timeH1 (TensorH1Compl qV 1 0) T,
                  let P := fun t : Icc (0 : ℝ) T =>
                    vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t)
                      (j (Lχ (ζ.toFun t)))
                  let R := fun r : ℝ =>
                    vectorMetricFamilyFlux qV g F.metricBound F.connectionBound F.ricciBound
                      (pr r) (Y r) (Lχ (ζ.toFun r)) +
                    vectorL2FamilyMass qV g F.metricBound (pr r) (hc.choose V Z (pt r))
                      (j (Lχ (ζ.deriv r)))
                  ∃! z : timeH1 ℝ T,
                    z.initial = ⟪u, j (Lχ ζ.initial)⟫_ℝ ∧
                    (z.deriv =ᵐ[timeMeasure T] R) ∧
                    (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
                    (∀ a b : Icc (0 : ℝ) T,
                      IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r)

set_option maxHeartbeats 2400000 in
-- Normalize the retained witnesses after recorded default and local1200000 timeouts.
/-- The canonical cutoff mass satisfies the product rule for every temporal H1 test. -/
theorem native_canonical_vector_time_testing
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hd : nativeCanonicalVectorLocalDualContract S k hT ht hw) :
    nativeCanonicalVectorTimeTestingContract S k hT ht hw := by
  unfold nativeCanonicalVectorTimeTestingContract
  intro q O _σO Test hc pt pr V qV g F b χ hχ hcomp hsupp χV hχV
  have hData :
    ∃ Aχ Bχ : ℝ, ∃ hAχ : 0 ≤ Aχ, ∃ hBχ : 0 ≤ Bχ,
      ∃ haχ : ∀ x, |χV x| ≤ Aχ,
      ∃ hbχ : ∀ x, Real.sqrt (qV.inner x (gradFun qV χV x) (gradFun qV χV x)) ≤ Bχ,
        let Lχ := vectorH1Mul qV χV hχV Aχ Bχ hAχ hBχ haχ hbχ
        let j := TensorH1ComplToTensorL2 qV 1 0
        ∃ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
          (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ (V.val : Set M)),
          (∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧
          let Hψ := (hw V).choose_spec.choose_spec.2 ψ hψ hcψ hsψ
          let M₀ := Hψ.choose_spec.choose_spec.choose_spec.choose
          ∃ C : ℝ, 1 ≤ C ∧ ∀ Z : Test,
            let u := (exists_unique_native_source_open_extension q V.val
              Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose b
            let Y := (Hψ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose
            ∃! p : timeH1 (TensorH1Compl qV 1 0 →L[ℝ] ℝ) T,
              (∀ z, p.initial z = ⟪u, j (Lχ z)⟫_ℝ) ∧
              (p.deriv =ᵐ[timeMeasure T] fun r =>
                (vectorMetricFamilyFlux qV g F.metricBound F.connectionBound F.ricciBound
                  (pr r) (Y r)).comp Lχ) ∧
              (∀ (t : Icc (0 : ℝ) T) z, p.toFun t z =
                vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t) (j (Lχ z))) ∧
              ‖p.deriv‖ ≤ C * Real.sqrt M₀ := hd V χ hχ hcomp hsupp
  obtain ⟨Aχ, Bχ, hAχ, hBχ, haχ, hbχ, hCut⟩ := hData
  refine ⟨Aχ, Bχ, hAχ, hBχ, haχ, hbχ, ?_⟩
  intro Lχ j
  obtain ⟨ψ, hψ, hcψ, hsψ, hnear, hBound⟩ := hCut
  refine ⟨ψ, hψ, hcψ, hsψ, hnear, ?_⟩
  intro Hψ M₀
  obtain ⟨C, hC, hEach⟩ := hBound
  refine ⟨C, hC, ?_⟩
  intro Z u Y
  let a := (innerSL ℝ u).comp (j.comp Lχ)
  let flux := fun r => (vectorMetricFamilyFlux qV g F.metricBound F.connectionBound
    F.ricciBound (pr r) (Y r)).comp Lχ
  let mass := fun t : Icc (0 : ℝ) T =>
    (vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t)).comp (j.comp Lχ)
  let massR := fun r =>
    (vectorL2FamilyMass qV g F.metricBound (pr r) (hc.choose V Z (pt r))).comp
      (j.comp Lχ)
  have hmR (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : mass ⟨r, hr⟩ = massR r := by
    simp only [mass, massR, pt, projIcc_of_mem hT.le hr]
  exact strengthen_dual_path_testing (N := C * Real.sqrt M₀) a flux massR mass hmR
    (hEach Z)

end DifferentialGeometry.PDE.RicciFlow
end
