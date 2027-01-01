/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorAdjointTesting
import RicciFlow.Analysis.Sobolev.VectorAdjointCompactGenerator

/-! # Actual geometric generator on the canonical vector row -/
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

set_option maxHeartbeats 1200000 in
-- Elaborate the original canonical witnesses after the retained completed default timeout.
/-- The original canonical row satisfies the literal geometric generator weak equation. -/
def nativeCanonicalVectorGeneratorTestingContract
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
      ∀ Z : Test,
        let u := (exists_unique_native_source_open_extension q V.val
          Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose b
        ∀ (X : compactlySupportedSmoothTangentSections (I := I) (M := V.val))
          (_hχX : ∀ x ∈ tsupport (X.val : ∀ x, TangentSpace I x), χ x = 1),
          ∃ W : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
            (∀ r x, (W r).val x =
              Pro.MovingMass.vecCoefficient (g (c - r)) qV x (X.val x)) ∧
            (∀ r, tsupport ((W r).val : ∀ x, TangentSpace I x) =
              tsupport (X.val : ∀ x, TangentSpace I x)) ∧
            ∃ G : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
              (∀ r x, (G r).val x =
                -TensorMetric.vectorReconstructionAt x
                  (Geometry.Connection.rawTensorConnLap (g (pr r)) 1 0
                    (fun y => (compactTangentTensorEquiv (g (pr r)) (W (pt r))).toSection y) x) +
                  ricciSharp (g (pr r)) x ((W (pt r)).val x) +
                  metricScalarAt (g (pr r)) x • (W (pt r)).val x) ∧
              (∀ r, tsupport ((G r).val : ∀ x, TangentSpace I x) ⊆
                tsupport (X.val : ∀ x, TangentSpace I x)) ∧
              let P := fun t : Icc (0 : ℝ) T =>
                ⟪hc.choose V Z t, compactVectorToL2 qV X⟫_ℝ
              let R := fun r : ℝ =>
                -vectorL2FamilyMass qV g F.metricBound (pr r) (hc.choose V Z (pt r))
                  (compactVectorToL2 qV (G r))
              ∃! z : timeH1 ℝ T,
                z.initial = ⟪u, compactVectorToL2 qV X⟫_ℝ ∧
                (z.deriv =ᵐ[timeMeasure T] R) ∧
                (∀ t : Icc (0 : ℝ) T, z.toFun t = P t) ∧
                (∀ a b : Icc (0 : ℝ) T,
                  IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r)

set_option maxHeartbeats 4800000 in
-- Normalize the retained canonical witnesses after the completed default whnf timeout.
/-- Preserve the canonical row and its trace while testing the literal geometric generator. -/
theorem native_canonical_vector_generator_testing
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hadj : nativeCanonicalVectorAdjointTestingContract S k hT ht hw) :
    nativeCanonicalVectorGeneratorTestingContract S k hT ht hw := by
  unfold nativeCanonicalVectorGeneratorTestingContract
  intro q O _σO Test hc pt pr V qV g F b χ hχ hcomp hsupp Z u X hχX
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
                IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) :=
    hadj V χ hχ hcomp hsupp
  let ψ := hcut.choose
  let hψ := hcut.choose_spec.choose
  let hcψ := hcut.choose_spec.choose_spec.choose
  let hsψ := hcut.choose_spec.choose_spec.choose_spec.choose
  have hnear := hcut.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hEach := hcut.choose_spec.choose_spec.choose_spec.choose_spec.2
  let Hψ := (hw V).choose_spec.choose_spec.2 ψ hψ hcψ hsψ
  let Y := (Hψ.choose_spec.choose_spec.choose_spec.choose_spec.2 Z).choose
  have htest :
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
          IntervalIntegrable R volume a b ∧ P b - P a = ∫ r in (a : ℝ)..b, R r) :=
    hEach Z X hχX
  let W := htest.choose
  have hW := htest.choose_spec.1
  have hWs := htest.choose_spec.2.1
  have hpath := htest.choose_spec.2.2
  refine ⟨W, hW, hWs, ?_⟩
  let hG := fun r : ℝ => vector_adjoint_compact_generator_family qV g
    F.metricBound F.connectionBound F.ricciBound F.scalarBound (pr r) (W (pt r))
  let G := fun r : ℝ => (hG r).choose
  refine ⟨G, (fun r x => (hG r).choose_spec.1.1 x), ?_, ?_⟩
  · intro r
    exact (hG r).choose_spec.1.2.1.trans (hWs (pt r)).subset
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
  have hzR : z.deriv =ᵐ[timeMeasure T] R := by
    filter_upwards [hz.2.1, hY] with r hzr hyr
    have he := (hG r).choose_spec.1.2.2.2 ψV hψV A hA (fun x => ha x)
      (hψW (pt r)) (Y r) (hc.choose V Z (pt r)) hyr
    exact hzr.trans (congrArg Neg.neg he)
  exact scalar_path_contract z _ P R hz.1 hzR hz.2.2.1

end DifferentialGeometry.PDE.RicciFlow
end
