/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorTimeTesting
import RicciFlow.Analysis.Sobolev.VectorInverseMassTimeTest

/-! # Canonical vector reference pairings -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩


attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private lemma scalar_path_contract {T : ℝ} (z : timeH1 ℝ T) (a : ℝ)
    (P : Icc (0 : ℝ) T → ℝ) (R : ℝ → ℝ)
    (hi : z.initial = a) (hR : z.deriv =ᵐ[timeMeasure T] R)
    (hP : ∀ t : Icc (0 : ℝ) T, z.toFun t = P t) :
    ∃! w : timeH1 ℝ T,
      w.initial = a ∧ (w.deriv =ᵐ[timeMeasure T] R) ∧
      (∀ t : Icc (0 : ℝ) T, w.toFun t = P t) ∧
      (∀ a b : Icc (0 : ℝ) T,
        IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) := by
  refine ⟨z, ⟨hi, hR, hP, ?_⟩, ?_⟩
  · intro a b
    have he := ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc a.property b.property)) le_rfl) hR
    refine ⟨(z.intervalIntegrable_deriv a.property b.property).congr_ae he, ?_⟩
    rw [← hP b, ← hP a, z.toFun_sub_toFun a.property b.property]
    exact intervalIntegral.integral_congr_ae_restrict he
  · intro w hw
    exact timeH1.ext (hw.1.trans hi.symm) (Lp.ext (hw.2.1.trans hR.symm))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma compact_mul_fixed (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (U : compactlySupportedSmoothTangentSections (I := I) (M := M))
    {K : Set M} (hχK : ∀ x ∈ K, χ x = 1)
    (hU : ∀ x ∉ K, U.val x = 0) : compactTangentMul χ hχ U = U := by
  ext x
  change χ x • U.val x = U.val x
  by_cases hx : x ∈ K
  · rw [hχK x hx, one_smul]
  · rw [hU x hx, smul_zero]

private lemma reference_pairing (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {c T C : ℝ} (hT : 0 < T)
    (hb : ∀ r ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (hgc : g c = q) (hinv : vectorInverseMassTimeTestContract q g hT hb)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hbχ : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ B)
    (u : TensorL2 1 0 q) (J : Icc (0 : ℝ) T → TensorL2 1 0 q)
    (flux : ℝ → TensorH1Compl q 1 0 →L[ℝ] ℝ)
    (hTime : ∀ ζ : timeH1 (TensorH1Compl q 1 0) T,
      let pt := projIcc 0 T hT.le
      let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
        sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
      let L := vectorH1Mul q χ hχ A B hA hB ha hbχ
      let j := TensorH1ComplToTensorL2 q 1 0
      let P := fun t : Icc (0 : ℝ) T =>
        vectorL2FamilyMass q g hb (pr t) (J t) (j (L (ζ.toFun t)))
      let R := fun r : ℝ => flux r (L (ζ.toFun r)) +
        vectorL2FamilyMass q g hb (pr r) (J (pt r)) (j (L (ζ.deriv r)))
      ∃! z : timeH1 ℝ T,
        z.initial = ⟪u, j (L ζ.initial)⟫_ℝ ∧ (z.deriv =ᵐ[timeMeasure T] R) ∧
        (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
        (∀ a b : Icc (0 : ℝ) T,
          IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r))
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hχX : ∀ x ∈ tsupport (X.val : ∀ x, TangentSpace I x), χ x = 1) :
    let pt := projIcc 0 T hT.le
    let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
      sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
    ∃ W : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M),
    ∃ Wdot : Icc (0 : ℝ) T → compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ r x, (W r).val x = Pro.MovingMass.vecCoefficient (g (c - r)) q x (X.val x)) ∧
      (∀ r, tsupport ((W r).val : ∀ x, TangentSpace I x) =
        tsupport (X.val : ∀ x, TangentSpace I x)) ∧
      (∀ t x, (Wdot t).val x = deriv (fun r => (W r).val x) t) ∧
      let P := fun t : Icc (0 : ℝ) T => ⟪J t, compactVectorToL2 q X⟫_ℝ
      let R := fun r : ℝ => flux r (compactVectorToH1 q (W (pt r))) +
        vectorL2FamilyMass q g hb (pr r) (J (pt r)) (compactVectorToL2 q (Wdot (pt r)))
      ∃! z : timeH1 ℝ T,
        z.initial = ⟪u, compactVectorToL2 q X⟫_ℝ ∧ (z.deriv =ᵐ[timeMeasure T] R) ∧
        (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
        (∀ a b : Icc (0 : ℝ) T,
          IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) := by
  intro pt pr
  obtain ⟨W, hW, hWs, hTW, hMass⟩ := hinv X
  obtain ⟨Wdot, hWdot, ζ, ⟨hζi, hζt, hζd⟩, _⟩ := hTW
  refine ⟨W, Wdot, hW, hWs, hWdot, ?_⟩
  intro P R
  let L := vectorH1Mul q χ hχ A B hA hB ha hbχ
  let j := TensorH1ComplToTensorL2 q 1 0
  have hzero (r : ℝ) (x : M) (hx : x ∉ tsupport (X.val : ∀ x, TangentSpace I x)) :
      (W r).val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx ((hWs r).subset h))
  have hfix (r : ℝ) : compactTangentMul χ hχ (W r) = W r :=
    compact_mul_fixed χ hχ (W r) hχX (hzero r)
  have hfixD (t : Icc (0 : ℝ) T) : compactTangentMul χ hχ (Wdot t) = Wdot t := by
    apply compact_mul_fixed χ hχ (Wdot t) hχX
    intro x hx
    have he : (fun r => (W r).val x) = fun _ : ℝ => (0 : TangentSpace I x) :=
      funext (fun r => hzero r x hx)
    rw [hWdot t x, he]
    exact deriv_const _ _
  have hzeroTime : W 0 = X := by
    ext x
    rw [hW 0 x, sub_zero, hgc, Pro.MovingMass.vecCoefficient_self]
  have hLcore (r : ℝ) : L (compactVectorToH1 q (W r)) = compactVectorToH1 q (W r) := by
    exact (vectorH1Mul_core q χ hχ A B hA hB ha hbχ (W r)).trans
      (congrArg (compactVectorToH1 q) (hfix r))
  have hLi : L ζ.initial = compactVectorToH1 q X := by
    rw [hζi, hLcore 0, hzeroTime]
  have hLt (t : Icc (0 : ℝ) T) : L (ζ.toFun t) = compactVectorToH1 q (W t) := by
    rw [hζt t, hLcore t]
  have hLd : (fun r => L (ζ.deriv r)) =ᵐ[timeMeasure T]
      fun r => compactVectorToH1 q (Wdot (pt r)) := by
    filter_upwards [hζd] with r hr
    rw [hr]
    exact (vectorH1Mul_core q χ hχ A B hA hB ha hbχ (Wdot (pt r))).trans
      (congrArg (compactVectorToH1 q) (hfixD (pt r)))
  obtain ⟨z, hz, _⟩ := hTime ζ
  have hzR : z.deriv =ᵐ[timeMeasure T] R := by
    filter_upwards [hz.2.1, hLd, ae_restrict_mem measurableSet_Icc] with r hzr hdr hr
    change z.deriv r = flux r (compactVectorToH1 q (W (pt r))) +
      vectorL2FamilyMass q g hb (pr r) (J (pt r)) (compactVectorToL2 q (Wdot (pt r)))
    change z.deriv r = flux r (L (ζ.toFun r)) +
      vectorL2FamilyMass q g hb (pr r) (J (pt r)) (j (L (ζ.deriv r))) at hzr
    rw [hzr, hdr, hLt ⟨r, hr⟩]
    simp only [j, TensorH1ComplToTensorL2_compactVectorToH1, pt, projIcc_of_mem hT.le hr]
  have hzP (t : Icc (0 : ℝ) T) : z.toFun t = P t := by
    have hzt := hz.2.2.1 t
    change z.toFun t = vectorL2FamilyMass q g hb (pr t) (J t) (j (L (ζ.toFun t))) at hzt
    rw [hLt t, TensorH1ComplToTensorL2_compactVectorToH1] at hzt
    have hm : vectorL2FamilyMass q g hb (pr t) (J t) (compactVectorToL2 q (W t)) =
        P t := by
      simpa only [P, pr, pt, projIcc_of_mem hT.le t.property] using hMass t (J t)
    exact hzt.trans hm
  have hzi : z.initial = ⟪u, compactVectorToL2 q X⟫_ℝ := by
    have hi := hz.1
    change z.initial = ⟪u, j (L ζ.initial)⟫_ℝ at hi
    simpa only [hLi, j, TensorH1ComplToTensorL2_compactVectorToH1] using hi
  exact scalar_path_contract z _ P R hzi hzR hzP


set_option maxHeartbeats 1200000 in
-- Elaborate the retained canonical witnesses after the recorded default timeout.
/-- Fixed-reference pairings of the canonical row, with the actual inverse-mass test derivative. -/
def nativeCanonicalVectorReferenceTestingContract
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
    ∀ (χ : M → ℝ) (_hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
      (_hcomp : HasCompactSupport χ) (_hsupp : tsupport χ ⊆ (V.val : Set M)),
      ∃ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
        (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ (V.val : Set M)),
        (∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧
        let Hψ := (hw V).choose_spec.choose_spec.2 ψ hψ hcψ hsψ
        ∀ Z : Test,
          let u := (exists_unique_native_source_open_extension q V.val
            Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose b
          let Y := (Hψ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose
          ∀ (X : compactlySupportedSmoothTangentSections (I := I) (M := V.val))
            (_hχX : ∀ x ∈ tsupport (X.val : ∀ x, TangentSpace I x), χ x = 1),
            ∃ W : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
            ∃ Wdot : Icc (0 : ℝ) T →
                compactlySupportedSmoothTangentSections (I := I) (M := V.val),
              (∀ r x, (W r).val x =
                Pro.MovingMass.vecCoefficient (g (c - r)) qV x (X.val x)) ∧
              (∀ r, tsupport ((W r).val : ∀ x, TangentSpace I x) =
                tsupport (X.val : ∀ x, TangentSpace I x)) ∧
              (∀ t x, (Wdot t).val x = deriv (fun r => (W r).val x) t) ∧
              let P := fun t : Icc (0 : ℝ) T =>
                ⟪hc.choose V Z t, compactVectorToL2 qV X⟫_ℝ
              let R := fun r : ℝ =>
                vectorMetricFamilyFlux qV g F.metricBound F.connectionBound F.ricciBound
                  (pr r) (Y r) (compactVectorToH1 qV (W (pt r))) +
                vectorL2FamilyMass qV g F.metricBound (pr r) (hc.choose V Z (pt r))
                  (compactVectorToL2 qV (Wdot (pt r)))
              ∃! z : timeH1 ℝ T,
                z.initial = ⟪u, compactVectorToL2 qV X⟫_ℝ ∧
                (z.deriv =ᵐ[timeMeasure T] R) ∧
                (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
                (∀ a b : Icc (0 : ℝ) T,
                  IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r)

set_option maxHeartbeats 4800000 in
-- Normalize retained witnesses after recorded default and local1200000 timeouts.
/-- The original canonical row has actual fixed-reference weak scalar pairings. -/
theorem native_canonical_vector_reference_testing
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (htest : nativeCanonicalVectorTimeTestingContract S k hT ht hw) :
    nativeCanonicalVectorReferenceTestingContract S k hT ht hw := by
  unfold nativeCanonicalVectorReferenceTestingContract
  intro q O _σO Test hc pt pr V qV g F b χ hχ hcomp hsupp
  let χV := fun x : V.val => χ x
  let hχV : ContMDiff I 𝓘(ℝ) ∞ χV := hχ.comp contMDiff_subtype_val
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
                    IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) :=
    htest V χ hχ hcomp hsupp
  obtain ⟨Aχ, Bχ, hAχ, hBχ, haχ, hbχ, hCut⟩ := hData
  let Lχ := vectorH1Mul qV χV hχV Aχ Bχ hAχ hBχ haχ hbχ
  let j := TensorH1ComplToTensorL2 qV 1 0
  obtain ⟨ψ, hψ, hcψ, hsψ, hnear, hBound⟩ := hCut
  refine ⟨ψ, hψ, hcψ, hsψ, hnear, ?_⟩
  intro Hψ Z u Y X hχX
  obtain ⟨_C, _hC, hEach⟩ := hBound
  obtain ⟨p, hp, _⟩ := hEach Z
  have hKD : Icc (c - T) c ⊆ D.regular := by
    intro r hr
    have hh := hreg (c - r) (by constructor <;> linarith [hr.1, hr.2])
    simpa only [sub_sub_cancel] using hh
  have hinv := exists_vectorInverseMass_time_test qV g
    (isSolutionOn_restrictOpen S hS V.val).smoothMetric hT hKD F.metricBound
  let flux := fun r => vectorMetricFamilyFlux qV g F.metricBound F.connectionBound
    F.ricciBound (pr r) (Y r)
  exact reference_pairing qV g hT F.metricBound rfl hinv χV hχV
    Aχ Bχ hAχ hBχ haχ hbχ u (fun t => hc.choose V Z t) flux hp.2.2.2.2 X hχX

end DifferentialGeometry.PDE.RicciFlow
end
