/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorTimeTesting
import RicciFlow.Analysis.Sobolev.VectorInverseMassDerivative
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorReferenceTesting

/-! # Canonical vector geometric adjoint weak equation -/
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

private lemma mass_rate_cutoff (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C KR KS : ℝ}
    (hb : ∀ r ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (hR : ∀ r ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g r) x v v| ≤ KR * (g r).inner x v v)
    (hSc : ∀ r ∈ K, ∀ x : M, |metricScalarAt (g r) x| ≤ KS)
    (t : K) (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |ψ x| ≤ A)
    (W : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hψW : ∀ x ∈ tsupport (W.val : ∀ x, TangentSpace I x), ψ x = 1)
    (a : TensorL2 1 0 q) :
    vectorL2FamilyMassRate q g hb hR hSc t (vectorL2Mul q ψ hψ A hA ha a)
      (compactVectorToL2 q W) =
      vectorL2FamilyMassRate q g hb hR hSc t a (compactVectorToL2 q W) := by
  refine (denseRange_compactTangentTensorL2 q).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  change vectorL2FamilyMassRate q g hb hR hSc t
      (vectorL2Mul q ψ hψ A hA ha (compactVectorToL2 q U)) (compactVectorToL2 q W) =
    vectorL2FamilyMassRate q g hb hR hSc t (compactVectorToL2 q U) (compactVectorToL2 q W)
  have hmul : vectorL2Mul q ψ hψ A hA ha (compactVectorToL2 q U) =
      compactVectorToL2 q (compactTangentMul ψ hψ U) := vectorL2Mul_core q ψ hψ A hA ha U
  rw [hmul]
  have hleft := vectorL2FamilyMass_core q g hb hR hSc t (compactTangentMul ψ hψ U) W
  have hright := vectorL2FamilyMass_core q g hb hR hSc t U W
  refine hleft.2.2.2.trans ((integral_congr_ae ?_).trans hright.2.2.2.symm)
  filter_upwards [] with x
  change 2 * ricciTensor (g t) x (ψ x • U.val x) (W.val x) +
      metricScalarAt (g t) x * (g t).inner x (ψ x • U.val x) (W.val x) = _
  by_cases hx : x ∈ tsupport (W.val : ∀ x, TangentSpace I x)
  · rw [hψW x hx, one_smul]
  · have hz : W.val x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
    have hRic (v : TangentSpace I x) : ricciTensor (g t) x v (W.val x) = 0 :=
      (congrArg (ricciTensor (g t) x v) hz).trans (map_zero _)
    have hMet (v : TangentSpace I x) : (g t).inner x v (W.val x) = 0 :=
      (congrArg ((g t).inner x v) hz).trans (map_zero _)
    simp only [hRic, hMet, mul_zero, add_zero]

private lemma flux_rate_adjoint (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C B KR KS : ℝ}
    (hb : ∀ r ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (hA : ∀ r ∈ K, VectorConnectionBound q (g r) B)
    (hR : ∀ r ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g r) x v v| ≤ KR * (g r).inner x v v)
    (hSc : ∀ r ∈ K, ∀ x : M, |metricScalarAt (g r) x| ≤ KS)
    (t : K) (a b : TensorH1Compl q 1 0) :
    vectorMetricFamilyFlux q g hb hA hR t a b -
      vectorL2FamilyMassRate q g hb hR hSc t
        (TensorH1ComplToTensorL2 q 1 0 a) (TensorH1ComplToTensorL2 q 1 0 b) =
      -vectorMetricFamilyAdjoint q g hb hA hR hSc t a b := by
  let F := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
  let Ht := vectorL2MetricEquiv q (g t) (hb t t.property)
  let i := TensorH1ComplToTensorL2 q 1 0
  let j := TensorH1ComplToTensorL2 (g t) 1 0
  have he (z : TensorH1Compl q 1 0) : Ht (i z) = j (F z) :=
    (DFunLike.congr_fun (vectorH1MetricEquiv_toL2 q (g t)
      (hb t t.property) (hA t t.property)) z).symm
  have hr : vectorL2FamilyMassRate q g hb hR hSc t (i a) (i b) =
      2 * vectorL2RicciForm (g t) (hR t t.property) (Ht (i a)) (Ht (i b)) +
        vectorL2ScalarForm (g t) (hSc t t.property) (Ht (i a)) (Ht (i b)) := by
    simp [vectorL2FamilyMassRate, Ht, two_smul, two_mul]
  rw [hr, he a, he b]
  change vectorL2RicciForm (g t) (hR t t.property) (j (F a)) (j (F b)) -
      vectorH1Energy (g t) (F a) (F b) -
      (2 * vectorL2RicciForm (g t) (hR t t.property) (j (F a)) (j (F b)) +
        vectorL2ScalarForm (g t) (hSc t t.property) (j (F a)) (j (F b))) =
    -vectorH1AdjointForm (g t) (hR t t.property) (hSc t t.property) (F a) (F b)
  rw [vectorH1AdjointForm_apply]
  ring

private lemma reference_rate_adjoint (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C B KR KS T : ℝ}
    (hb : ∀ r ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g r) C)
    (hA : ∀ r ∈ K, VectorConnectionBound q (g r) B)
    (hR : ∀ r ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g r) x v v| ≤ KR * (g r).inner x v v)
    (hSc : ∀ r ∈ K, ∀ x : M, |metricScalarAt (g r) x| ≤ KS)
    (p : ℝ → K) (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (A : ℝ) (hA0 : 0 ≤ A) (ha : ∀ x, |ψ x| ≤ A)
    (J : ℝ → TensorL2 1 0 q) (Y : ℝ → TensorH1Compl q 1 0)
    (W Wdot : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hψW : ∀ r x, x ∈ tsupport ((W r).val : ∀ x, TangentSpace I x) → ψ x = 1)
    (hY : (fun r => TensorH1ComplToTensorL2 q 1 0 (Y r)) =ᵐ[timeMeasure T]
      fun r => vectorL2Mul q ψ hψ A hA0 ha (J r))
    (hm : ∀ r, vectorL2FamilyMass q g hb (p r) (J r) (compactVectorToL2 q (Wdot r)) =
      -vectorL2FamilyMassRate q g hb hR hSc (p r) (J r) (compactVectorToL2 q (W r)))
    (z : timeH1 ℝ T)
    (hz : z.deriv =ᵐ[timeMeasure T] fun r =>
      vectorMetricFamilyFlux q g hb hA hR (p r) (Y r) (compactVectorToH1 q (W r)) +
        vectorL2FamilyMass q g hb (p r) (J r) (compactVectorToL2 q (Wdot r))) :
    z.deriv =ᵐ[timeMeasure T] fun r =>
      -vectorMetricFamilyAdjoint q g hb hA hR hSc (p r) (Y r)
        (compactVectorToH1 q (W r)) := by
  filter_upwards [hz, hY] with r hzr hyr
  have hl : vectorL2FamilyMassRate q g hb hR hSc (p r)
      (TensorH1ComplToTensorL2 q 1 0 (Y r)) (compactVectorToL2 q (W r)) =
      vectorL2FamilyMassRate q g hb hR hSc (p r) (J r) (compactVectorToL2 q (W r)) := by
    rw [hyr]
    exact mass_rate_cutoff q g hb hR hSc (p r) ψ hψ A hA0 ha (W r) (hψW r) (J r)
  rw [hzr, hm, ← sub_eq_add_neg, ← hl]
  simpa only [TensorH1ComplToTensorL2_compactVectorToH1] using
    flux_rate_adjoint q g hb hA hR hSc (p r) (Y r) (compactVectorToH1 q (W r))

set_option maxHeartbeats 1200000 in
-- Elaborate retained canonical witnesses after the recorded default timeout.
/-- The same canonical row satisfies the actual physical adjoint weak equation. -/
def nativeCanonicalVectorAdjointTestingContract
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
              (∀ r x, (W r).val x =
                Pro.MovingMass.vecCoefficient (g (c - r)) qV x (X.val x)) ∧
              (∀ r, tsupport ((W r).val : ∀ x, TangentSpace I x) =
                tsupport (X.val : ∀ x, TangentSpace I x)) ∧
              let P := fun t : Icc (0 : ℝ) T =>
                ⟪hc.choose V Z t, compactVectorToL2 qV X⟫_ℝ
              let R := fun r : ℝ =>
                -vectorMetricFamilyAdjoint qV g F.metricBound F.connectionBound
                  F.ricciBound F.scalarBound (pr r) (Y r) (compactVectorToH1 qV (W (pt r)))
              ∃! z : timeH1 ℝ T,
                z.initial = ⟪u, compactVectorToL2 qV X⟫_ℝ ∧
                (z.deriv =ᵐ[timeMeasure T] R) ∧
                (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
                (∀ a b : Icc (0 : ℝ) T,
                  IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r)

set_option maxHeartbeats 4800000 in
-- Normalize canonical witnesses after the retained completed default prefix timeout.
/-- The original canonical row satisfies the physical geometric adjoint weak equation. -/
theorem native_canonical_vector_adjoint_testing
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (href : nativeCanonicalVectorReferenceTestingContract S k hT ht hw) :
    nativeCanonicalVectorAdjointTestingContract S k hT ht hw := by
  unfold nativeCanonicalVectorAdjointTestingContract
  intro q O _σO Test hc pt pr V qV g F b χ hχ hcomp hsupp
  have hcut :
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
                IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) :=
    href V χ hχ hcomp hsupp
  let ψ := hcut.choose
  let hψ := hcut.choose_spec.choose
  let hcψ := hcut.choose_spec.choose_spec.choose
  let hsψ := hcut.choose_spec.choose_spec.choose_spec.choose
  have hnear := hcut.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hEach := hcut.choose_spec.choose_spec.choose_spec.choose_spec.2
  refine ⟨ψ, hψ, hcψ, hsψ, hnear, ?_⟩
  intro Hψ Z u Y X hχX
  have htest :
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
          IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) :=
    hEach Z X hχX
  let W := htest.choose
  let Wdot := htest.choose_spec.choose
  have hW := htest.choose_spec.choose_spec.1
  have hWs := htest.choose_spec.choose_spec.2.1
  have hWdot := htest.choose_spec.choose_spec.2.2.1
  have hpath := htest.choose_spec.choose_spec.2.2.2
  refine ⟨W, hW, hWs, ?_⟩
  intro P R
  let z := hpath.choose
  have hz := hpath.choose_spec.1
  let ψV := fun x : V.val => ψ x
  let hψV : ContMDiff I 𝓘(ℝ) ∞ ψV := hψ.comp contMDiff_subtype_val
  let A := Hψ.choose
  let hA := Hψ.choose_spec.choose
  let ha := Hψ.choose_spec.choose_spec.choose
  let j := TensorH1ComplToTensorL2 qV 1 0
  have hY : (fun r => j (Y r)) =ᵐ[timeMeasure T] fun r =>
      vectorL2Mul qV ψV hψV A hA (fun x => ha x) (hc.choose V Z (pt r)) :=
    (Hψ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose_spec.1.1
  have hψW (r : ℝ) (x : V.val)
      (hx : x ∈ tsupport ((W r).val : ∀ x, TangentSpace I x)) : ψV x = 1 := by
    have hxX := (hWs r).subset hx
    have hχx : χ (x : M) ≠ 0 := by rw [hχX x hxX]; exact one_ne_zero
    exact (hnear x (subset_tsupport χ hχx)).self_of_nhds
  have hKD : Icc (c - T) c ⊆ D.regular := by
    intro r hr
    have hh := hreg (c - r) (by constructor <;> linarith only [hr.1, hr.2])
    simpa only [sub_sub_cancel] using hh
  have hrate := vector_inverse_mass_test_rate (solutionOnRestrictOpen S V.val)
    (isSolutionOn_restrictOpen S hS V.val) qV hKD F.metricBound F.ricciBound F.scalarBound
  have hm (r : ℝ) := hrate X W Wdot hW hWdot (pt r) (hc.choose V Z (pt r))
  have hzR : z.deriv =ᵐ[timeMeasure T] R :=
    reference_rate_adjoint qV g F.metricBound F.connectionBound F.ricciBound F.scalarBound
      pr ψV hψV A hA (fun x => ha x) (fun r => hc.choose V Z (pt r)) Y
      (fun r => W (pt r)) (fun r => Wdot (pt r)) (fun r => hψW (pt r)) hY hm z hz.2.1
  exact scalar_path_contract z _ P R hz.1 hzR hz.2.2.1

end DifferentialGeometry.PDE.RicciFlow
end
