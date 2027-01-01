/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricFluxTimeDual
import RicciFlow.Analysis.Sobolev.VectorH1CountableCore
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorMassTrace

/-! # Canonical cutoff moving mass in the actual H1 dual -/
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
private lemma dual_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℝ) (L : V →L[ℝ] V) (F : timeL2 (V →L[ℝ] ℝ) T) :
    ∃ Q : timeL2 (V →L[ℝ] ℝ) T,
      (Q =ᵐ[timeMeasure T] fun r => (F r).comp L) ∧ ‖Q‖ ≤ ‖L‖ * ‖F‖ := by
  let A := (ContinuousLinearMap.compL ℝ V V ℝ).flip L
  let Q := A.compLpL 2 (timeMeasure T) F
  have hQ : Q =ᵐ[timeMeasure T] fun r => (F r).comp L := A.coeFn_compLpL F
  refine ⟨Q, hQ, ?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hQ] with r hr
  rw [hr]
  exact (ContinuousLinearMap.opNorm_comp_le (F r) L).trans_eq (mul_comm _ _)

private lemma dual_mass_path {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T N : ℝ} (hT : 0 ≤ T) (a : V →L[ℝ] ℝ)
    (flux : ℝ → V →L[ℝ] ℝ) (mass : Icc (0 : ℝ) T → V →L[ℝ] ℝ)
    (F : timeL2 (V →L[ℝ] ℝ) T) (hF : F =ᵐ[timeMeasure T] flux)
    (hn : ‖F‖ ≤ N) (core : A → V) (hd : DenseRange core)
    (hm : ∀ t x, mass t (core x) = a (core x) + ∫ r in (0 : ℝ)..t, flux r (core x)) :
    ∃! p : timeH1 (V →L[ℝ] ℝ) T,
      p.initial = a ∧ (p.deriv =ᵐ[timeMeasure T] flux) ∧
        (∀ t : Icc (0 : ℝ) T, p.toFun t = mass t) ∧ ‖p.deriv‖ ≤ N := by
  let p := timeH1.mk a F
  refine ⟨p, ⟨rfl, hF, ?_, hn⟩, ?_⟩
  · intro t
    apply DFunLike.coe_injective
    apply hd.equalizer (p.toFun t).continuous (mass t).continuous
    funext x
    change p.toFun t (core x) = mass t (core x)
    have hi := p.intervalIntegrable_deriv ⟨le_rfl, hT⟩ t.property
    change IntervalIntegrable (fun r => F r) volume 0 t at hi
    have heI := ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hT⟩ t.property)) le_rfl) hF
    calc
      p.toFun t (core x) = a (core x) + ∫ r in (0 : ℝ)..t, F r (core x) := by
        change (a + ∫ r in (0 : ℝ)..t, F r) (core x) = _
        rw [add_apply, ContinuousLinearMap.intervalIntegral_apply hi]
      _ = a (core x) + ∫ r in (0 : ℝ)..t, flux r (core x) := by
        congr 1
        apply intervalIntegral.integral_congr_ae_restrict
        filter_upwards [heI] with r hr
        rw [hr]
      _ = mass t (core x) := (hm t x).symm
  · intro p' hp'
    apply timeH1.ext hp'.1
    exact Lp.ext (hp'.2.1.trans hF.symm)

private lemma cutoff_restrict_support {X : Type*} [TopologicalSpace X]
    (V : TopologicalSpace.Opens X) (χ : X → ℝ) :
    tsupport (fun x : V => χ x) ⊆ (Subtype.val : V → X) ⁻¹' tsupport χ := by
  apply closure_minimal ?_ ((isClosed_tsupport χ).preimage continuous_subtype_val)
  intro x hx
  exact subset_tsupport χ hx

private lemma compact_support_restrict {X : Type*} [TopologicalSpace X]
    (V : TopologicalSpace.Opens X) (χ : X → ℝ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ (V : Set X)) : HasCompactSupport (fun x : V => χ x) := by
  have hK := Topology.IsInducing.subtypeVal.isCompact_preimage' hc
    (by simpa only [Subtype.range_coe] using hs)
  exact hK.of_isClosed_subset (isClosed_tsupport _) (cutoff_restrict_support V χ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩



set_option maxHeartbeats 1200000 in
-- Elaborate the retained canonical witnesses after the recorded default normalization timeout.
def nativeCanonicalVectorLocalDualContract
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
                ‖p.deriv‖ ≤ C * Real.sqrt M₀

set_option maxHeartbeats 1200000 in
-- Normalize the retained weak-equation witnesses after the recorded default timeout.
/-- Cutoff moving mass is a temporal H1 path in the actual H1 dual with original trace. -/
theorem native_canonical_vector_local_dual
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) :
    nativeCanonicalVectorLocalDualContract S k hT ht hw := by
  unfold nativeCanonicalVectorLocalDualContract
  intro q O _σO Test hc pt pr V qV g F b
  have hp : Continuous pr := by
    apply Continuous.subtype_mk
    exact continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  have hFlux := exists_vectorMetricFamilyFlux_time_dual qV g
    F.metricBound F.connectionBound F.ricciBound
      (isSolutionOn_restrictOpen S hS V.val).smoothMetric hKD
      (zero_le_one.trans F.curvatureConstant_ge_one) T pr hp
  let L := hFlux.choose
  have hL : 1 ≤ L := hFlux.choose_spec.1
  intro χ hχ hcomp hsupp χV hχV
  have hBounds := exists_vectorMultiplier_bounds_of_compactSupport qV χV hχV
    (compact_support_restrict V.val χ hcomp hsupp)
  let Aχ := hBounds.choose
  let Bχ := hBounds.choose_spec.choose
  have hAχ := hBounds.choose_spec.choose_spec.1
  have hBχ := hBounds.choose_spec.choose_spec.2.1
  have haχ := hBounds.choose_spec.choose_spec.2.2.1
  have hbχ := hBounds.choose_spec.choose_spec.2.2.2
  refine ⟨Aχ, Bχ, hAχ, hBχ, haχ, hbχ, ?_⟩
  intro Lχ j
  have hCutoff := DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
    (I := I) hcomp V.val.isOpen hsupp
  let ψ := hCutoff.choose
  have hψ := hCutoff.choose_spec.1
  have hcψ := hCutoff.choose_spec.2.1
  have hsψ := hCutoff.choose_spec.2.2.1
  have hnψ := hCutoff.choose_spec.2.2.2.2
  have hnear (x : M) (hx : x ∈ tsupport χ) : ∀ᶠ y in 𝓝 x, ψ y = 1 :=
    (eventually_nhdsSet_iff_forall.mp hnψ) x hx
  refine ⟨ψ, hψ, hcψ, hsψ, hnear, ?_⟩
  intro Hψ M₀
  let C := max 1 (‖Lχ‖ * L)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro Z u Y
  have hY := (Hψ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose_spec.1
  have hYn : ‖Y‖ ^ 2 ≤ M₀ := hY.2.1
  let f := (hFlux.choose_spec.2 Y).choose
  have hf := (hFlux.choose_spec.2 Y).choose_spec.1
  have hCompose := dual_comp T Lχ f
  let Q := hCompose.choose
  have hQ := hCompose.choose_spec.1
  have hQn := hCompose.choose_spec.2
  let flux := fun r => (vectorMetricFamilyFlux qV g F.metricBound F.connectionBound
    F.ricciBound (pr r) (Y r)).comp Lχ
  have hQf : Q =ᵐ[timeMeasure T] flux := by
    filter_upwards [hQ, hf.1] with r hqr hfr
    exact hqr.trans (congrArg (fun a => a.comp Lχ) hfr)
  have hQbound : ‖Q‖ ≤ C * Real.sqrt M₀ := calc
    ‖Q‖ ≤ ‖Lχ‖ * ‖f‖ := hQn
    _ ≤ ‖Lχ‖ * (L * ‖Y‖) := mul_le_mul_of_nonneg_left hf.2 (norm_nonneg _)
    _ = (‖Lχ‖ * L) * ‖Y‖ := (mul_assoc _ _ _).symm
    _ ≤ (‖Lχ‖ * L) * Real.sqrt M₀ := mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le hYn) (mul_nonneg (norm_nonneg _) (zero_le_one.trans hL))
    _ ≤ C * Real.sqrt M₀ := mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.sqrt_nonneg _)
  let a := (innerSL ℝ u).comp (j.comp Lχ)
  let mass := fun t : Icc (0 : ℝ) T =>
    (vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t)).comp (j.comp Lχ)
  let core := fun X : compactlySupportedSmoothTangentSections (I := I) (M := V.val) =>
    smoothToTensorH1Compl qV 1 0 ⟨compactTangentTensorEquiv qV X⟩
  have hd : DenseRange core := denseRange_compactTangentTensorH1 qV
  have hm (t : Icc (0 : ℝ) T)
      (X : compactlySupportedSmoothTangentSections (I := I) (M := V.val)) :
      mass t (core X) = a (core X) + ∫ r in (0 : ℝ)..t, flux r (core X) := by
    let Xχ := compactTangentMul χV hχV X
    have hsX : tsupport Xχ.val ⊆ (Subtype.val : V.val → M) ⁻¹' tsupport χ :=
      (tsupport_smul_subset_left χV X.val).trans (cutoff_restrict_support V.val χ)
    have hnX (x : V.val) (hx : x ∈ tsupport Xχ.val) :
        ∀ᶠ y in 𝓝 x, ψ (y : M) = 1 := hnear x (hsX hx)
    have hEq := (hY.2.2 Xχ hnX t).2
    have hcore : Lχ (core X) = core Xχ :=
      vectorH1Mul_core qV χV hχV Aχ Bχ hAχ hBχ haχ hbχ X
    change vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t)
        (j (Lχ (core X))) = ⟪u, j (Lχ (core X))⟫_ℝ +
      ∫ r in (0 : ℝ)..t, vectorMetricFamilyFlux qV g F.metricBound F.connectionBound
        F.ricciBound (pr r) (Y r) (Lχ (core X))
    rw [hcore]
    exact hEq
  have hPath := dual_mass_path hT.le a flux mass Q hQf hQbound core hd hm
  let p := hPath.choose
  have hp := hPath.choose_spec.1
  have hu := hPath.choose_spec.2
  refine ⟨p, ⟨?_, hp.2.1, ?_, hp.2.2.2⟩, ?_⟩
  · intro z
    exact DFunLike.congr_fun hp.1 z
  · intro t z
    exact DFunLike.congr_fun (hp.2.2.1 t) z
  · intro p' hp'
    apply hu p'
    exact ⟨ContinuousLinearMap.ext hp'.1, hp'.2.1,
      fun t => ContinuousLinearMap.ext (hp'.2.2.1 t), hp'.2.2.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
