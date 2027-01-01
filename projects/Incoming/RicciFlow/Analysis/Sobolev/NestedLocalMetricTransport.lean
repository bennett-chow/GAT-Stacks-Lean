/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NestedMovingDomination
import RicciFlow.Analysis.Sobolev.NestedVectorH1Transport
import RicciFlow.Analysis.Sobolev.NestedScalarH1Transport
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm

/-! # Native local metric transport across nested carriers -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

def nativeNestedLocalMetricTransportContract
    (q h : SmoothRiemannianMetric I M)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qV := q.restrictOpen V
    let qW := (q.restrictOpen U).restrictOpen W
    let hV := h.restrictOpen V
    let hW := (h.restrictOpen U).restrictOpen W
    let μqV := riemannianVolumeMeasure I V qV
    let μqW := riemannianVolumeMeasure I W qW
    let μhV := riemannianVolumeMeasure I V hV
    let μhW := riemannianVolumeMeasure I W hW
    let F := flatNestedDiffeo (I := I) hVU
    let Jq := (exists_unique_native_nested_vector_transport q hVU).choose
    let Jh := (exists_unique_native_nested_vector_transport h hVU).choose
    let Lq := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let Kqv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    let Khv := (exists_unique_native_nested_vector_H1_transport h hVU).choose
    let Kqs := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
    let Khs := (exists_unique_native_nested_scalar_H1_transport h hVU).choose
    let NV := (VectorPhysicalNorm.exists_unique_physical_vector_norm hV).choose
    let NW := (VectorPhysicalNorm.exists_unique_physical_vector_norm hW).choose
    ∀ {CV CW BV BW : ℝ}
      (hbV : MetricUniformEquivalentOn (univ : Set V) qV hV CV)
      (hbW : MetricUniformEquivalentOn (univ : Set W) qW hW CW)
      (hAV : VectorConnectionBound qV hV BV)
      (hAW : VectorConnectionBound qW hW BW),
    let TV := vectorL2MetricEquiv qV hV hbV
    let TW := vectorL2MetricEquiv qW hW hbW
    let HV := vectorH1MetricEquiv qV hV hbV hAV
    let HW := vectorH1MetricEquiv qW hW hbW hAW
    let SV := scalarH1MetricEquiv qV hV hbV
    let SW := scalarH1MetricEquiv qW hW hbW
    (∀ u : TensorL2 1 0 qW, TV (Jq u) = Jh (TW u)) ∧
    (∀ u : TensorH1Compl qW 1 0, HV (Kqv u) = Khv (HW u)) ∧
    (∀ u : TensorH1Compl qW 0 0, SV (Kqs u) = Khs (SW u)) ∧
    (∀ u : TensorL2 1 0 qW,
      ((fun x => NV (TV (Jq u)) x) =ᵐ[μhV] (fun x => NW (TW u) (F x))) ∧
      ((fun x => NV (TV (Jq u)) x) =ᵐ[μqV] (fun x => NW (TW u) (F x)))) ∧
    (∀ (u : TensorL2 1 0 qW) (k : Lp ℝ 2 μqW),
      ((∀ᵐ x ∂μqW, NW (TW u) x ≤ k x) ↔
        (∀ᵐ x ∂μqV, NV (TV (Jq u)) x ≤ Lq k x)) ∧
      ((∀ᵐ x ∂μhW, NW (TW u) x ≤ k x) ↔
        (∀ᵐ x ∂μhV, NV (TV (Jq u)) x ≤ Lq k x)))

private lemma comparison_composition {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} (F : B → A) (G : A → B)
    (hFG : ∀ x, F (G x) = x) (hF : MeasurePreserving F ν μ) (hG : MeasurePreserving G μ ν)
    (f k : A → ℝ) (l v : B → ℝ)
    (hl : l =ᵐ[ν] fun x => f (F x)) (hv : v =ᵐ[ν] fun x => k (F x)) :
    (∀ᵐ x ∂μ, f x ≤ k x) ↔ (∀ᵐ x ∂ν, l x ≤ v x) := by
  constructor
  · intro h
    have hp := hF.quasiMeasurePreserving.ae h
    filter_upwards [hl, hv, hp] with x hx hy hz
    rwa [hx, hy]
  · intro h
    have hp : ∀ᵐ x ∂ν, f (F x) ≤ k (F x) := by
      filter_upwards [hl, hv, h] with x hx hy hz
      rwa [hx, hy] at hz
    have hq := hG.quasiMeasurePreserving.ae hp
    filter_upwards [hq] with x hx
    simpa only [hFG] using hx

omit [I.Boundaryless] in
private lemma volume_ac (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) :
    (riemannianVolumeMeasure I M h).AbsolutelyContinuous (riemannianVolumeMeasure I M q) :=
  Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q h
    (zero_lt_one.trans_le hb.1) (fun x v => (hb.2 x (mem_univ x) v).2))

/-- Canonical nested metric transport requires only the two independent local bounds. -/
theorem native_nested_local_metric_transport
    (q h : SmoothRiemannianMetric I M)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedLocalMetricTransportContract q h hVU := by
  unfold nativeNestedLocalMetricTransportContract
  intro _σU _σV W _σW qV qW hV hW μqV μqW μhV μhW F Jq Jh Lq Kqv Khv Kqs Khs NV NW
    CV CW BV BW hbV hbW hAV hAW TV TW HV HW SV SW
  have hc (u : TensorL2 1 0 qW) : TV (Jq u) = Jh (TW u) := by
    refine (denseRange_compactTangentTensorL2 qW).induction_on u
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro X
    obtain ⟨Y, hY, heY⟩ :=
      (exists_unique_native_nested_vector_transport q hVU).choose_spec.1.1 X
    obtain ⟨Z, hZ, heZ⟩ :=
      (exists_unique_native_nested_vector_transport h hVU).choose_spec.1.1 X
    have hyz : Y = Z := by
      apply Subtype.ext
      apply ContMDiffSection.ext
      intro x
      exact (hY x).trans (hZ x).symm
    rw [heY, vectorL2MetricEquiv_tangent, vectorL2MetricEquiv_tangent, heZ, hyz]
  have hvc (u : TensorH1Compl qW 1 0) : HV (Kqv u) = Khv (HW u) := by
    apply vectorH1ToTensorL2_injective hV
    have htV (a : TensorH1Compl qV 1 0) :
        TensorH1ComplToTensorL2 hV 1 0 (HV a) =
          TV (TensorH1ComplToTensorL2 qV 1 0 a) :=
      congrArg (fun A => A a) (vectorH1MetricEquiv_toL2 qV hV hbV hAV)
    have htW (a : TensorH1Compl qW 1 0) :
        TensorH1ComplToTensorL2 hW 1 0 (HW a) =
          TW (TensorH1ComplToTensorL2 qW 1 0 a) :=
      congrArg (fun A => A a) (vectorH1MetricEquiv_toL2 qW hW hbW hAW)
    calc
      TensorH1ComplToTensorL2 hV 1 0 (HV (Kqv u)) =
          TV (TensorH1ComplToTensorL2 qV 1 0 (Kqv u)) := htV _
      _ = TV (Jq (TensorH1ComplToTensorL2 qW 1 0 u)) := congrArg TV
        ((exists_unique_native_nested_vector_H1_transport q hVU).choose_spec.1.1 u)
      _ = Jh (TW (TensorH1ComplToTensorL2 qW 1 0 u)) := hc _
      _ = Jh (TensorH1ComplToTensorL2 hW 1 0 (HW u)) := congrArg Jh (htW u).symm
      _ = TensorH1ComplToTensorL2 hV 1 0 (Khv (HW u)) :=
        ((exists_unique_native_nested_vector_H1_transport h hVU).choose_spec.1.1 (HW u)).symm
  have hsc (u : TensorH1Compl qW 0 0) : SV (Kqs u) = Khs (SW u) := by
    refine UniformSpace.Completion.induction_on u
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a
    change SV (Kqs (smoothToTensorH1Compl qW 0 0 a)) =
      Khs (SW (smoothToTensorH1Compl qW 0 0 a))
    let f := Tensor0SBundle.TensorRSField.scalar0 a.toCcTensor.toSection
    have hf := Tensor0SBundle.TensorRSField.scalar0_smooth a.toCcTensor.toSection
    have hfc := SmoothCcTensor.scalar0_hasCompactSupport qW a.toCcTensor
    rw [SmoothCcTensorH1.eq_ofScalar_scalar0 qW a]
    calc
      SV (Kqs (smoothToTensorH1Compl qW 0 0 ⟨SmoothCcTensor.ofScalar qW f hf hfc⟩)) =
          SV (smoothToTensorH1Compl qV 0 0
            ⟨SmoothCcTensor.ofScalar qV (f ∘ F) (hf.comp F.contMDiff)
              (hfc.comp_homeomorph F.toHomeomorph)⟩) := congrArg SV
        ((exists_unique_native_nested_scalar_H1_transport q hVU).choose_spec.1.2.2.1
          f hf hfc)
      _ = smoothToTensorH1Compl hV 0 0
          ⟨SmoothCcTensor.ofScalar hV (f ∘ F) (hf.comp F.contMDiff)
            (hfc.comp_homeomorph F.toHomeomorph)⟩ :=
        scalarH1MetricEquiv_ofScalar qV hV hbV (f ∘ F) _ _
      _ = Khs (smoothToTensorH1Compl hW 0 0 ⟨SmoothCcTensor.ofScalar hW f hf hfc⟩) :=
        ((exists_unique_native_nested_scalar_H1_transport h hVU).choose_spec.1.2.2.1
          f hf hfc).symm
      _ = Khs (SW (smoothToTensorH1Compl qW 0 0 ⟨SmoothCcTensor.ofScalar qW f hf hfc⟩)) :=
        congrArg Khs (scalarH1MetricEquiv_ofScalar qW hW hbW f hf hfc).symm
  let Lh := (exists_unique_native_nested_scalar_transport h hVU).2.2.2.choose
  have hn (u : TensorL2 1 0 qW) : NV (TV (Jq u)) = Lh (NW (TW u)) := by
    rw [hc]
    exact (native_nested_source_order h hVU).2.2.2.2.1 (TW u)
  have hnh (u : TensorL2 1 0 qW) :
      (fun x => NV (TV (Jq u)) x) =ᵐ[μhV] fun x => NW (TW u) (F x) := by
    rw [hn]
    exact (exists_unique_native_nested_scalar_transport h hVU).2.2.2.choose_spec.1.1
      (NW (TW u))
  have hnq (u : TensorL2 1 0 qW) :
      (fun x => NV (TV (Jq u)) x) =ᵐ[μqV] fun x => NW (TW u) (F x) :=
    (volume_ac hV qV (metricUniformEquivalentOn_symm hbV)).ae_eq (hnh u)
  have hlq (k : Lp ℝ 2 μqW) : Lq k =ᵐ[μqV] fun x => k (F x) :=
    (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose_spec.1.1 k
  have hlh (k : Lp ℝ 2 μqW) : Lq k =ᵐ[μhV] fun x => k (F x) :=
    (volume_ac qV hV hbV).ae_eq (hlq k)
  refine ⟨hc, hvc, hsc, fun u => ⟨hnh u, hnq u⟩, ?_⟩
  intro u k
  constructor
  · exact comparison_composition F F.symm F.apply_symm_apply
      (exists_unique_native_nested_scalar_transport q hVU).2.1
      (exists_unique_native_nested_scalar_transport q hVU).2.2.1
      (NW (TW u)) k (NV (TV (Jq u))) (Lq k) (hnq u) (hlq k)
  · exact comparison_composition F F.symm F.apply_symm_apply
      (exists_unique_native_nested_scalar_transport h hVU).2.1
      (exists_unique_native_nested_scalar_transport h hVU).2.2.1
      (NW (TW u)) k (NV (TV (Jq u))) (Lq k) (hnh u) (hlh k)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
