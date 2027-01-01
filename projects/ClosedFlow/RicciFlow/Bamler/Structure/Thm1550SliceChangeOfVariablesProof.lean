/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Change of variables through an almost isometric embedding of a compact set

Generic input for Bamler III, arXiv:2009.03243v2, Theorem 15.50, proof (TeX lines 5352–5383):
the transfer of slice integrals through the slice maps `ψ_j`.

`thm1550SCV_changeOfVariables`: let `ψ : N → M` be an injective local diffeomorphism on an
open `V ⊇ S`, `S` compact, with `h ≤ Q ψ^* g` and `ψ^* g ≤ Q h` on `S` (`Q ≥ 1`). Then there
is a measurable Jacobian `J`, vanishing off `S`, with `|J - 1| ≤ √(Q^n) - 1` on `S`, such that
`∫ F dg = ∫ F ∘ ψ · J dh` for every `F` vanishing off `ψ(S)`.

*Proof.* On the open subtype `V`, `ψ` is an injective local diffeomorphism; the pulled-back
metric `ψ^* g` has volume `map ψ = vol_g|_{range ψ}`
(`riemannianVolumeMeasure_map_of_injective_local_isometry`) and density `ρ` against `h|_V`
(`riemannianVolumeMeasure_eq_withDensity`); `ρ` is pinched by `chartDensity_le`. Then
`J = 1_S ρ` and `vol_{h|_V} = vol_h|_V` (`riemannianVolumeMeasure_map_restrictOpen`).
-/

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal Topology NNReal

namespace RicciFlow.Bamler.Structure

variable {E F H H' N M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
/-- The density pinching: if `h ≤ Q k` and `k ≤ Q h` at `x` (`Q ≥ 1`), the volume density of
`k` against `h` lies within `√(Q^n) - 1` of `1`. -/
theorem thm1550SCV_density_pinch {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]
    (h k : SmoothRiemannianMetric I X) {Q : ℝ} (hQ : 1 ≤ Q) (x : X)
    (hup : ∀ v : TangentSpace I x, k.inner x v v ≤ Q * h.inner x v v)
    (hlow : ∀ v : TangentSpace I x, h.inner x v v ≤ Q * k.inner x v v) :
    |riemannianVolumeDensity h k x - 1| ≤ Real.sqrt (Q ^ Module.finrank ℝ E) - 1 := by
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    show x ∈ (chartAt H x).source from mem_chart_source H x
  have h1 := chartDensity_le (I := I) h k hQ0 x hx hup
  have h2 := chartDensity_le (I := I) k h hQ0 x hx hlow
  have hpk := chartDensity_pos (I := I) k x (mem_chart_source H x)
  have hph := chartDensity_pos (I := I) h x (mem_chart_source H x)
  rw [riemannianVolumeDensity_apply_of_mem_chart_source (I := I) h k x (mem_chart_source H x)]
  set A := chartDensity (I := I) k x x
  set B := chartDensity (I := I) h x x
  set s := Real.sqrt (Q ^ Module.finrank ℝ E)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (one_le_pow₀ hQ)
  have hup' : A / B ≤ s := (div_le_iff₀ hph).2 h1
  have hlow' : A / B ≥ 1 / s := by
    rw [ge_iff_le, div_le_div_iff₀ (by positivity) hph]
    linarith
  have hinv : 1 - 1 / s ≤ s - 1 := by
    have : 1 / s ≤ 1 := by rw [div_le_one (by positivity)]; exact hs1
    have h3 : 0 ≤ (s - 1) * (s - 1) / s := by positivity
    have h4 : (s - 1) * (s - 1) / s = s - 2 + 1 / s := by field_simp; ring
    linarith
  rw [abs_le]
  constructor <;> linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless] [J.Boundaryless]
  [IsManifold I ∞ N] [IsManifold J ∞ M] [T2Space N] [SigmaCompactSpace N] [T2Space M]
  [SigmaCompactSpace M] in
/-- The derivative of the restriction of `ψ` to an open subtype. -/
theorem thm1550SCV_mfderiv_restrict (ψ : N → M) (U : Opens N) (x : U)
    (hψ : MDifferentiableAt I J ψ x) (v : TangentSpace I x) :
    mfderiv I J (fun y : U => ψ y) x v = mfderiv I J ψ x v := by
  have hval : MDifferentiableAt I I (Subtype.val : U → N) x :=
    (hasMFDerivAt_subtype_val (I := I) U x).mdifferentiableAt
  have hcomp : (fun y : U => ψ y) = ψ ∘ (Subtype.val : U → N) := rfl
  rw [hcomp, mfderiv_comp x hψ hval]
  change mfderiv I J ψ x (mfderiv I I (Subtype.val : U → N) x v) = _
  rw [mfderiv_subtype_val_apply]

/-- **Change of variables through an almost isometric embedding of a compact set** (see the
module docstring). -/
theorem thm1550SCV_changeOfVariables (h : SmoothRiemannianMetric I N)
    (g : SmoothRiemannianMetric J M) (ψ : N → M) {S V : Set N} (hS : IsCompact S)
    (hV : IsOpen V) (hSV : S ⊆ V) (hloc : ∀ q ∈ V, IsLocalDiffeomorphAt I J ∞ ψ q)
    (hinj : InjOn ψ V) {Q : ℝ} (hQ : 1 ≤ Q)
    (hup : ∀ q ∈ S, ∀ v : TangentSpace I q,
      g.inner (ψ q) (mfderiv I J ψ q v) (mfderiv I J ψ q v) ≤ Q * h.inner q v v)
    (hlow : ∀ q ∈ S, ∀ v : TangentSpace I q,
      h.inner q v v ≤ Q * g.inner (ψ q) (mfderiv I J ψ q v) (mfderiv I J ψ q v)) :
    ∃ Jac : N → ℝ, Measurable[borel N] Jac ∧ (∀ q ∉ S, Jac q = 0) ∧
      (∀ q ∈ S, 0 ≤ Jac q ∧ |Jac q - 1| ≤ Real.sqrt (Q ^ Module.finrank ℝ E) - 1) ∧
      ∀ G : M → ℝ, (∀ x ∉ ψ '' S, G x = 0) →
        ∫ x, G x ∂riemannianVolumeMeasure J M g =
          ∫ q, G (ψ q) * Jac q ∂riemannianVolumeMeasure I N h := by
  classical
  let _ : MeasurableSpace N := borel N
  have _ : BorelSpace N := ⟨rfl⟩
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  set U : Opens N := ⟨V, hV⟩ with hUdef
  let _ : MeasurableSpace U := borel U
  have _ : BorelSpace U := ⟨rfl⟩
  have _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  set f : U → M := fun y => ψ y with hfdef
  have hf : IsLocalDiffeomorph I J ∞ f :=
    isLocalDiffeomorph_restrict_open U (fun x => hloc x x.2)
  have hfi : Injective f := fun x y hxy => Subtype.ext (hinj x.2 y.2 hxy)
  set pull := pullbackMetricOfInjectiveLocalDiffeomorph g f hf hfi with hpull
  set hU := h.restrictOpen U with hhU
  set ρ := riemannianVolumeDensity hU pull with hρ
  have hρpos : ∀ x, 0 < ρ x := riemannianVolumeDensity_pos hU pull
  have hρc : Continuous ρ := (riemannianVolumeDensity_contMDiff hU pull).continuous
  -- the Jacobian
  set Jx : N → ℝ := fun q => if hq : q ∈ V then ρ ⟨q, hq⟩ else 0 with hJx
  set Jac : N → ℝ := S.indicator Jx with hJac
  have hJxc : ContinuousOn Jx V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : V.domRestrict Jx = fun x : V => ρ x := by
      funext x
      have hxV : (x : N) ∈ V := x.2
      simp only [Set.domRestrict_apply, hJx, hxV, ↓reduceDIte]
      rfl
    rw [e]
    exact hρc
  have hJxm : Measurable Jx := by
    have e : Jx = V.piecewise Jx 0 := by
      funext q
      by_cases hq : q ∈ V
      · rw [Set.piecewise_eq_of_mem _ _ _ hq]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hq]
        simp only [hJx, hq, ↓reduceDIte, Pi.zero_apply]
    rw [e]
    exact hJxc.measurable_piecewise continuousOn_const hV.measurableSet
  have hJm : Measurable Jac := hJxm.indicator hS.isClosed.measurableSet
  refine ⟨Jac, hJm, fun q hq => indicator_of_notMem hq _, fun q hq => ?_, fun G hG => ?_⟩
  · have hqV := hSV hq
    have hJq : Jac q = ρ ⟨q, hqV⟩ := by
      simp only [hJac, indicator_of_mem hq, hJx, hqV, ↓reduceDIte]
    rw [hJq]
    refine ⟨(hρpos _).le, thm1550SCV_density_pinch hU pull hQ _ (fun v => ?_) (fun v => ?_)⟩
    · have hd := (hloc q hqV).mdifferentiableAt (by simp)
      rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner,
        SmoothRiemannianMetric.restrictOpen_inner]
      change g.inner (ψ q) (mfderiv I J (fun y : U => ψ y) ⟨q, hqV⟩ v)
        (mfderiv I J (fun y : U => ψ y) ⟨q, hqV⟩ v) ≤ _
      rw [thm1550SCV_mfderiv_restrict ψ U ⟨q, hqV⟩ hd]
      exact hup q hq v
    · have hd := (hloc q hqV).mdifferentiableAt (by simp)
      rw [pullbackMetricOfInjectiveLocalDiffeomorph_inner,
        SmoothRiemannianMetric.restrictOpen_inner]
      change _ ≤ Q * g.inner (ψ q) (mfderiv I J (fun y : U => ψ y) ⟨q, hqV⟩ v)
        (mfderiv I J (fun y : U => ψ y) ⟨q, hqV⟩ v)
      rw [thm1550SCV_mfderiv_restrict ψ U ⟨q, hqV⟩ hd]
      exact hlow q hq v
  -- the row side as an integral over the subtype
  have hemb : MeasurableEmbedding f :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf.contMDiff.continuous hfi
      hf.isOpenMap).measurableEmbedding
  have hmap := riemannianVolumeMeasure_map_of_injective_local_isometry pull g f hf hfi
    (fun x v w => pullbackMetricOfInjectiveLocalDiffeomorph_inner g f hf hfi x v w)
  have hrange : ψ '' S ⊆ range f := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨q, hSV hq⟩, rfl⟩
  have step1 : ∫ x, G x ∂riemannianVolumeMeasure J M g =
      ∫ x, G (f x) ∂riemannianVolumeMeasure I U pull := by
    rw [← hemb.integral_map, hmap,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hG x fun h' => hx (hrange h')]
  -- the density
  have step2 : ∫ x, G (f x) ∂riemannianVolumeMeasure I U pull =
      ∫ x, ρ x * G (f x) ∂riemannianVolumeMeasure I U hU := by
    rw [riemannianVolumeMeasure_eq_withDensity hU pull]
    have hm : Measurable fun x => (ρ x).toNNReal := hρc.measurable.real_toNNReal
    rw [show (fun x => ENNReal.ofReal (ρ x)) = fun x => ((ρ x).toNNReal : ℝ≥0∞) from rfl,
      integral_withDensity_eq_integral_smul hm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hρpos x).le]
  -- back to `N`
  have hval : MeasurableEmbedding (Subtype.val : U → N) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have step3 : ∫ x, ρ x * G (f x) ∂riemannianVolumeMeasure I U hU =
      ∫ q, G (ψ q) * Jac q ∂riemannianVolumeMeasure I N h := by
    have hpt : ∀ x : U, ρ x * G (f x) = G (ψ x) * Jac x := by
      intro x
      by_cases hxS : (x : N) ∈ S
      · have hxV : (x : N) ∈ V := x.2
        have hJq : Jac x = ρ x := by
          simp only [hJac, indicator_of_mem hxS, hJx, hxV, ↓reduceDIte]
        rw [hJq, mul_comm]
      · have h0 : G (ψ x) = 0 := by
          refine hG _ ?_
          rintro ⟨q, hq, hqx⟩
          exact hxS ((hinj (hSV hq) x.2 hqx) ▸ hq)
        simp only [hfdef, h0, mul_zero, zero_mul]
    simp_rw [hpt]
    rw [← hval.integral_map (g := fun q => G (ψ q) * Jac q),
      riemannianVolumeMeasure_map_restrictOpen h U]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
    have : q ∉ S := fun h' => hq (hSV h')
    simp only [hJac, indicator_of_notMem this, mul_zero]
  rw [step1, step2, step3]

end RicciFlow.Bamler.Structure
