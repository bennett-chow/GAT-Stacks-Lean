/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorOpenRestriction
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily
import RicciFlow.Analysis.Sobolev.MovingVectorL2Excess

/-! # Fixed-observation local vector metric estimates -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- A fixed proper observation open controls native vector restrictions in every
larger carrier, with a constant independent of that carrier and its evolution choice. -/
def nativeLocalizedVectorMetricNormContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A] : Prop :=
  let q := S.family.metric c
  let NA := (VectorPhysicalNorm.exists_unique_physical_vector_norm (q.restrictOpen A)).choose
  ∃ B : ℝ, 1 ≤ B ∧ ∀ (U : TopologicalSpace.Opens M) (hAU : A ≤ U),
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let W := nestedOpen (U := U) (V := A)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let qU := q.restrictOpen U
    let Rv := (exists_unique_native_vector_open_L2_restriction qU W).choose
    let Rₛ := (exists_unique_scalar_open_L2_restriction qU W).choose
    let Jv := (exists_unique_native_nested_vector_transport q hAU).choose
    let Js := (exists_unique_native_nested_scalar_transport q hAU).2.2.2.choose
    ∀ (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
      (t : Icc (0 : ℝ) T),
    let gU := (S.family.metric (c - t)).restrictOpen U
    let hb := F.metricBound (c - t) ⟨sub_le_sub_left t.property.2 c,
      sub_le_self c t.property.1⟩
    let Ft := vectorL2MetricEquiv qU gU hb
    let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm gU).choose
    ∀ (v : TensorL2 1 0 qU) (f : Lp ℝ 2 (riemannianVolumeMeasure I U qU)),
      (∀ᵐ x ∂riemannianVolumeMeasure I U qU, N (Ft v) x ≤ f x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I A (q.restrictOpen A),
        NA (Jv (Rv v)) x ≤ Real.sqrt B * Js (Rₛ f) x) ∧
      ‖Jv (Rv v)‖ ≤ Real.sqrt B * ‖Js (Rₛ f)‖

open private nonpos_closed from RicciFlow.Analysis.Sobolev.VectorPhysicalNorm in
private lemma ae_le_closed {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) :
    IsClosed {p : Lp ℝ 2 μ × Lp ℝ 2 μ | ∀ᵐ x ∂μ, p.1 x ≤ p.2 x} := by
  have he : {p : Lp ℝ 2 μ × Lp ℝ 2 μ | ∀ᵐ x ∂μ, p.1 x ≤ p.2 x} =
      (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ => p.1 - p.2) ⁻¹'
        {f : Lp ℝ 2 μ | ∀ᵐ x ∂μ, f x ≤ 0} := by
    ext p
    constructor <;> intro h
    · filter_upwards [h, Lp.coeFn_sub p.1 p.2] with x hx hs
      rw [hs]
      exact sub_nonpos.mpr hx
    · filter_upwards [h, Lp.coeFn_sub p.1 p.2] with x hx hs
      rw [hs] at hx
      exact sub_nonpos.mp hx
  rw [he]
  exact (nonpos_closed μ).preimage (continuous_fst.sub continuous_snd)

open private scalarBack scalarBack_ae volume_le from
  RicciFlow.Analysis.Sobolev.MovingVectorL2Excess in
open private norm_core from RicciFlow.Analysis.Sobolev.VectorPhysicalNormMultiplier in
open private ae_open from RicciFlow.Analysis.Integration.L2.ScalarOpenRestriction in
private lemma localized_metric_domination
    (q h : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U] {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) (hB : 0 ≤ B)
    (hlocal : ∀ x ∈ U, ∀ z : TangentSpace I x, q.inner x z z ≤ B * h.inner x z z) :
    let Rv := (exists_unique_native_vector_open_L2_restriction q U).choose
    let Rₛ := (exists_unique_scalar_open_L2_restriction q U).choose
    let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm h).choose
    let NU := (VectorPhysicalNorm.exists_unique_physical_vector_norm (q.restrictOpen U)).choose
    ∀ (v : TensorL2 1 0 q) (f : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, N (vectorL2MetricEquiv q h hb v) x ≤ f x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I U (q.restrictOpen U),
        NU (Rv v) x ≤ Real.sqrt B * Rₛ f x) ∧
      ‖Rv v‖ ≤ Real.sqrt B * ‖Rₛ f‖ := by
  intro Rv Rₛ N NU v f hf
  let μU := riemannianVolumeMeasure I U (q.restrictOpen U)
  let Nq := (VectorPhysicalNorm.exists_unique_physical_vector_norm q).choose
  have hNq := (VectorPhysicalNorm.exists_unique_physical_vector_norm q).choose_spec.1
  have hN := (VectorPhysicalNorm.exists_unique_physical_vector_norm h).choose_spec.1
  have hNU :=
    (VectorPhysicalNorm.exists_unique_physical_vector_norm (q.restrictOpen U)).choose_spec.1
  have hR := (exists_unique_scalar_open_L2_restriction q U).choose_spec.1
  let H := fun u : TensorL2 1 0 q => scalarBack q h hb (N (vectorL2MetricEquiv q h hb u))
  have hNc : Continuous Nq := hNq.1.continuous
  have hHc : Continuous H :=
    (scalarBack q h hb).continuous.comp (hN.1.continuous.comp
      (vectorL2MetricEquiv q h hb).continuous)
  have hc (u : TensorL2 1 0 q) : ∀ᵐ x ∂μU,
      Rₛ (Nq u) x ≤ (Real.sqrt B • Rₛ (H u)) x := by
    refine (denseRange_compactTangentTensorL2 q).induction_on u
      ((ae_le_closed μU).preimage
        (f := fun u : TensorL2 1 0 q => (Rₛ (Nq u), Real.sqrt B • Rₛ (H u)))
        ((Rₛ.continuous.comp hNc).prodMk
        ((continuous_const (y := Real.sqrt B)).smul (Rₛ.continuous.comp hHc)))) ?_
    intro X
    have hq := norm_core q Nq hNq.2.1 X
    have hh : H (compactTangentTensorEquiv q X) =ᵐ[riemannianVolumeMeasure I M q]
        (fun x => Real.sqrt (h.inner x (X.val x) (X.val x))) := by
      change scalarBack q h hb (N (vectorL2MetricEquiv q h hb
        (compactTangentTensorEquiv q X))) =ᵐ[_] _
      rw [vectorL2MetricEquiv_tangent]
      exact (scalarBack_ae q h hb _).trans
        ((Measure.absolutelyContinuous_of_le_smul
          (volume_le h q (metricUniformEquivalentOn_symm hb))).ae_eq
            (norm_core h N hN.2.1 X))
    filter_upwards [hR.1 (Nq (compactTangentTensorEquiv q X)),
      hR.1 (H (compactTangentTensorEquiv q X)), ae_open q U _ hq, ae_open q U _ hh,
      Lp.coeFn_smul (Real.sqrt B) (Rₛ (H (compactTangentTensorEquiv q X)))]
      with x hrq hrh hxq hxh hs
    rw [hs, Pi.smul_apply, smul_eq_mul, hrq, hrh, hxq, hxh]
    exact (Real.sqrt_le_sqrt (hlocal x x.property (X.val x))).trans_eq
      (Real.sqrt_mul hB _)
  have hdom : ∀ᵐ x ∂μU, Rₛ (H v) x ≤ Rₛ f x := by
    have hg : ∀ᵐ x ∂riemannianVolumeMeasure I M q, H v x ≤ f x := by
      filter_upwards [scalarBack_ae q h hb (N (vectorL2MetricEquiv q h hb v)), hf]
        with x hx hy
      exact hx.trans_le hy
    filter_upwards [hR.1 (H v), hR.1 f, ae_open q U _ hg] with x hx hy hz
    rw [hx, hy]
    exact hz
  have he : NU (Rv v) = Rₛ (Nq v) :=
    (exists_unique_native_vector_open_L2_restriction q U).choose_spec.1.2.2.2.2.1 v
  have hout : ∀ᵐ x ∂μU, NU (Rv v) x ≤ Real.sqrt B * Rₛ f x := by
    rw [he]
    filter_upwards [hc v, hdom, Lp.coeFn_smul (Real.sqrt B) (Rₛ (H v))] with x hx hy hs
    rw [hs, Pi.smul_apply, smul_eq_mul] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg B))
  refine ⟨hout, ?_⟩
  calc
    ‖Rv v‖ = ‖NU (Rv v)‖ := (hNU.2.2.1 (Rv v)).1.symm
    _ ≤ ‖Real.sqrt B • Rₛ f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hout, (hNU.2.2.1 (Rv v)).2,
        Lp.coeFn_smul (Real.sqrt B) (Rₛ f)] with x hx hn hs
      rw [hs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hn]
      exact hx.trans (le_abs_self _)
    _ = Real.sqrt B * ‖Rₛ f‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg B)]

private lemma nested_domination (q : SmoothRiemannianMetric I M)
    {U A : TopologicalSpace.Opens M} (hAU : A ≤ U) (B : ℝ) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace A := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I A.isOpen)
    let W := nestedOpen (U := U) (V := A)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let NA := (VectorPhysicalNorm.exists_unique_physical_vector_norm (q.restrictOpen A)).choose
    let NW :=
      (VectorPhysicalNorm.exists_unique_physical_vector_norm
        ((q.restrictOpen U).restrictOpen W)).choose
    let Jv := (exists_unique_native_nested_vector_transport q hAU).choose
    let Js := (exists_unique_native_nested_scalar_transport q hAU).2.2.2.choose
    ∀ (u : TensorL2 1 0 ((q.restrictOpen U).restrictOpen W))
      (f : Lp ℝ 2 (riemannianVolumeMeasure I W ((q.restrictOpen U).restrictOpen W))),
      ((∀ᵐ x ∂riemannianVolumeMeasure I W ((q.restrictOpen U).restrictOpen W),
        NW u x ≤ Real.sqrt B * f x) ∧ ‖u‖ ≤ Real.sqrt B * ‖f‖) →
      (∀ᵐ x ∂riemannianVolumeMeasure I A (q.restrictOpen A),
        NA (Jv u) x ≤ Real.sqrt B * Js f x) ∧ ‖Jv u‖ ≤ Real.sqrt B * ‖Js f‖ := by
  intro _σU _σA W _σW NA NW Jv Js u f hh
  have hscalar : ∀ᵐ x ∂riemannianVolumeMeasure I W ((q.restrictOpen U).restrictOpen W),
      NW u x ≤ (Real.sqrt B • f) x := by
    filter_upwards [hh.1, Lp.coeFn_smul (Real.sqrt B) f] with x hx hs
    rw [hs, Pi.smul_apply, smul_eq_mul]
    exact hx
  have horder := native_nested_source_order q hAU
  have hj : ∀ᵐ x ∂riemannianVolumeMeasure I A (q.restrictOpen A),
      Js (NW u) x ≤ Js (Real.sqrt B • f) x :=
    (horder.2.2.1 (NW u) (Real.sqrt B • f)).mp hscalar
  have hn : NA (Jv u) = Js (NW u) := horder.2.2.2.2.1 u
  refine ⟨?_, ?_⟩
  · rw [hn]
    rw [map_smul] at hj
    filter_upwards [hj, Lp.coeFn_smul (Real.sqrt B) (Js f)] with x hx hs
    rwa [hs, Pi.smul_apply, smul_eq_mul] at hx
  · simpa only [Jv.norm_map, Js.norm_map] using hh.2

set_option maxHeartbeats 1200000 in
-- Elaborates the actual twice-restricted Hilbert spaces and their canonical norm maps.
/-- Derive one observation-open constant for all actual larger-carrier metric transports. -/
theorem exists_native_localized_vector_metric_norm
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (hA : IsCompact (closure (A : Set M))) :
    nativeLocalizedVectorMetricNormContract (c := c) S hT A := by
  classical
  unfold nativeLocalizedVectorMetricNormContract
  intro q NA
  obtain ⟨B, hB, hbound⟩ := hS.smoothMetric.exists_compact_metric_curvature_bounds
    isCompact_Icc hKD hA q
  refine ⟨B, hB, ?_⟩
  intro U hAU _σU W _σW qU Rv Rₛ Jv Js F t gU hb Ft N v f hf
  have ht : c - t ∈ Icc (c - T) c :=
    ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
  have hlocal (x : U) (hx : x ∈ W) (z : TangentSpace I x) :
      qU.inner x z z ≤ B * gU.inner x z z := by
    have hh := ((hbound (c - t) ht (x : M) (subset_closure hx)).1 z).1
    have he := (inv_mul_le_iff₀ (zero_lt_one.trans_le hB)).mp hh
    change (q.restrictOpen U).inner x z z ≤
      B * ((S.family.metric (c - t)).restrictOpen U).inner x z z
    simpa only [SmoothRiemannianMetric.restrictOpen_inner] using he
  have hloc := localized_metric_domination (I := I) (M := U) qU gU W
    (C := F.metricConstant) (B := B) hb (zero_le_one.trans hB) hlocal
  have hh := hloc v f hf
  have hn := nested_domination q hAU B (Rv v) (Rₛ f)
  exact hn ⟨hh.1, hh.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
