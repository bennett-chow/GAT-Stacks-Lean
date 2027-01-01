/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.NestedSourceOrder
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import RicciFlow.Analysis.Sobolev.VectorPhysicalNorm

/-! # Native moving-metric transport and domination across nested carriers -/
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

def nativeNestedMovingDominationContract
    (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (_hb : MetricUniformEquivalentOn (univ : Set M) q h C)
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
    let NV := (VectorPhysicalNorm.exists_unique_physical_vector_norm hV).choose
    let NW := (VectorPhysicalNorm.exists_unique_physical_vector_norm hW).choose
    ∃ (hbV : MetricUniformEquivalentOn (univ : Set V) qV hV C)
      (hbW : MetricUniformEquivalentOn (univ : Set W) qW hW C),
    let TV := vectorL2MetricEquiv qV hV hbV
    let TW := vectorL2MetricEquiv qW hW hbW
    (∀ u : TensorL2 1 0 qW, TV (Jq u) = Jh (TW u)) ∧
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

/-- Moving physical vector transport and domination respect the native nested carriers. -/
theorem exists_native_nested_moving_domination
    (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedMovingDominationContract q h hb hVU := by
  unfold nativeNestedMovingDominationContract
  intro _σU _σV W _σW qV qW hV hW μqV μqW μhV μhW F Jq Jh Lq NV NW
  have hbV : MetricUniformEquivalentOn (univ : Set V) qV hV C := by
    refine ⟨hb.1, ?_⟩
    intro x _ v
    simpa only [qV, hV, SmoothRiemannianMetric.restrictOpen_inner] using
      hb.2 x.val (mem_univ _) v
  have hbW : MetricUniformEquivalentOn (univ : Set W) qW hW C := by
    refine ⟨hb.1, ?_⟩
    intro x _ v
    change C⁻¹ * q.inner x.val.val v v ≤ h.inner x.val.val v v ∧
      h.inner x.val.val v v ≤ C * q.inner x.val.val v v
    exact hb.2 x.val.val (mem_univ _) v
  refine ⟨hbV, hbW, ?_⟩
  let TV := vectorL2MetricEquiv qV hV hbV
  let TW := vectorL2MetricEquiv qW hW hbW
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
  refine ⟨hc, fun u => ⟨hnh u, hnq u⟩, ?_⟩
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
