/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarPositivity
import RicciFlow.Geometry.Flow.RicciFlow.VectorH1Evolution

/-! # Actual positive vector-scalar pair and its physical evolution -/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.PDE.RicciFlow

private theorem combine_dual_curves
    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : ℝ}
    (pv : timeH1 (V →L[ℝ] ℝ) T) (ps : timeH1 (Z →L[ℝ] ℝ) T) :
    let iv := ContinuousLinearMap.fst ℝ V Z
    let is := ContinuousLinearMap.snd ℝ V Z
    ∃ p : timeH1 ((V × Z) →L[ℝ] ℝ) T,
      p.initial = pv.initial.comp iv + ps.initial.comp is ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        p.toFun t = (pv.toFun t).comp iv + (ps.toFun t).comp is) ∧
      p.deriv =ᵐ[timeMeasure T] (fun t => (pv.deriv t).comp iv + (ps.deriv t).comp is) := by
  intro iv is
  let Lv := (ContinuousLinearMap.compL ℝ (V × Z) V ℝ).flip iv
  let Ls := (ContinuousLinearMap.compL ℝ (V × Z) Z ℝ).flip is
  obtain ⟨pv', hv0, hvt, hvd⟩ := exists_timeH1_comp_clm Lv pv
  obtain ⟨ps', hs0, hst, hsd⟩ := exists_timeH1_comp_clm Ls ps
  refine ⟨pv' + ps', ?_, ?_, ?_⟩
  · rw [timeH1.initial_add, hv0, hs0]
    rfl
  · intro t ht
    rw [timeH1.toFun_add _ _ ht, hvt t ht, hst t ht]
    rfl
  · filter_upwards [Lp.coeFn_add pv'.deriv ps'.deriv, hvd, hsd] with t ht hv hs
    change (pv'.deriv + ps'.deriv) t = _
    rw [ht, Pi.add_apply, hv, hs]
    rfl

private lemma pair_memLp
    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : ℝ}
    (U : timeL2 V T) (W : timeL2 Z T) :
    MemLp (fun t => (U t, W t)) 2 (timeMeasure T) := by
  have hv := (ContinuousLinearMap.inl ℝ V Z).comp_memLp' (Lp.memLp U)
  have hs := (ContinuousLinearMap.inr ℝ V Z).comp_memLp' (Lp.memLp W)
  have hh := hv.add hs
  convert hh using 1
  funext t
  exact (show (U t, W t) = (U t, (0 : Z)) + (0, W t) by simp)

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private lemma scalar_evolution_positive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let J := scalarL2MetricFamilyMass q g hb
    ∀ (u : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ u x) →
      ∀ (U : timeL2 (TensorH1Compl q 0 0) T)
        (p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T)
        (v : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
        (p.toFun =ᵐ[ν] fun t => m (pt t) (U t)) →
        (p.deriv =ᵐ[ν] fun t => -e (pt t) (U t)) →
        p.initial = (innerSL ℝ u).comp j →
        (∀ t z, J t (v t) (j z) = p.toFun t z) →
        ∀ t, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ v t x := by
  intro q g ν pt m e j J u hu U p v hp hd hp0 hvp
  obtain ⟨U', p', v', hp', hd', hp0', _hva', hvp', _hv0', _hId', _hbound', N',
    _hN', _hNnorm', _hNj', _hEC', _hE0', _hEp', _hEa', _hcross', _hzero', _hNv',
    hpos', _hUpos'⟩ := exists_native_reversed_scalar_positive S hS hT hKS hreg hb hSc u hu
  have he := native_reversed_scalar_mass_trace_unique S hS hT hKS hreg hb hSc U U' p p'
    hp hp' hd hd' (hp0.trans hp0'.symm) v v' v.continuous v'.continuous hvp hvp'
  intro t
  rw [congrFun he t]
  exact hpos' t

/-- Actual positive coupled evolution with constructed dual and original physical trajectories. -/
theorem exists_native_positive_vector_scalar_pair
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let jv := TensorH1ComplToTensorL2 q 1 0
    let js := scalarH1ToL2 q
    let mv := vectorMetricFamilyMass q g hb hA
    let fv := vectorMetricFamilyFlux q g hb hA hR
    let ms := scalarMetricFamilyMass q g hb
    let ev := vectorMetricFamilyEnergy q g hb hA
    let es := scalarMetricFamilyEnergy q g hb
    let Jv := vectorL2FamilyMass q g hb
    let Js := scalarL2MetricFamilyMass q g hb
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hb t t.property)
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let F : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (u : TensorL2 1 0 q)
      (v : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ v x) →
      ∃ V : timeL2 (TensorH1Compl q 1 0) T,
      ∃ U : timeL2 (TensorH1Compl q 0 0) T,
      ∃ cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q),
      ∃ cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
        ‖V‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧ ‖U‖ ^ 2 ≤ A * ‖v‖ ^ 2 ∧
        (fun t => cv (pt t)) =ᵐ[ν] (fun t => jv (V t)) ∧
        (fun t => cs (pt t)) =ᵐ[ν] (fun t => js (U t)) ∧
        cv ⟨0, le_rfl, hT.le⟩ = u ∧ cs ⟨0, le_rfl, hT.le⟩ = v ∧
        (∀ t, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ cs t x) ∧
        (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (U t) x) ∧
        Integrable (fun t => ev (pt t) (V t) (V t)) ν ∧
        Integrable (fun t => es (pt t) (U t) (U t)) ν ∧
        (∀ t : Icc (0 : ℝ) T,
          ‖Ft t (cv t)‖ ^ 2 + 2 * (∫ r in (0 : ℝ)..(t : ℝ), ev (pt r) (V r) (V r)) ≤
            ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
        (∀ t : Icc (0 : ℝ) T,
          Js t (cs t) (cs t) + 2 * (∫ r in (0 : ℝ)..(t : ℝ), es (pt r) (U r) (U r)) ≤
            ‖v‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
        ∃ W : Lp X 2 (volume : Measure ℝ),
          W =ᵐ[volume] (Icc (0 : ℝ) T).indicator (fun t => (V t, U t)) ∧
          (∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (W t).2 x) ∧
          ∃ p : timeH1 (X →L[ℝ] ℝ) T,
            p.toFun =ᵐ[ν] (fun t => J (pt t) (W t)) ∧
            p.deriv =ᵐ[ν] (fun t => F (pt t) (W t)) ∧
            p.initial = ((innerSL ℝ u).comp jv).comp iv +
              ((innerSL ℝ v).comp js).comp is ∧
            (∀ (t : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) (b : TensorH1Compl q 0 0),
              p.toFun t (a, b) = Jv t (cv t) (jv a) + Js t (cs t) (js b)) := by
  intro q g ν pt X iv is jv js mv fv ms ev es Jv Js Ft J F
  obtain ⟨Pv, Qv, Av, hAv, hv⟩ := exists_native_vector_h1_evolution S hS hT hKR hKS
    hreg hb hA hR hSc
  obtain ⟨Ps, Qs, As, hAs, hs⟩ := exists_native_reversed_scalar_evolution S hS hT hKS
    hreg hb hSc
  refine ⟨max Av As, hAv.trans (le_max_left _ _), fun u v hnonneg => ?_⟩
  obtain ⟨hV, pv, hpv, hdv, hv0, hva, hvp, hvt, hIv, hVbound⟩ := hv u
  obtain ⟨hU, ps, hps, hds, hs0, hsa, hsp, hst, hIs, hUbound⟩ := hs v
  let V := Qv u
  let U := Qs v
  let cv := Pv u
  let cs := Ps v
  have hpos : ∀ t, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ cs t x :=
    scalar_evolution_positive S hS hT hKS hreg hb hSc v hnonneg U ps cs hps hds hs0 hsp
  have hUpos : ∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (U t) x := by
    filter_upwards [hsa] with t ht
    rw [← ht]
    exact hpos _
  have hpair := pair_memLp V U
  have hzero : MemLp ((Icc (0 : ℝ) T).indicator (fun t => (V t, U t))) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc).mpr hpair
  let W : Lp X 2 (volume : Measure ℝ) := hzero.toLp _
  have hW : W =ᵐ[volume] (Icc (0 : ℝ) T).indicator (fun t => (V t, U t)) :=
    MemLp.coeFn_toLp _
  have hWt : W =ᵐ[ν] (fun t => (V t, U t)) := by
    filter_upwards [ae_restrict_of_ae hW, ae_restrict_mem measurableSet_Icc] with t hw ht
    rw [hw, indicator_of_mem ht]
  have hWpos : ∀ᵐ t ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ js (W t).2 x := by
    filter_upwards [hWt, hUpos] with t ht hp
    rw [ht]
    exact hp
  obtain ⟨p, hp0, hpt, hpd⟩ := combine_dual_curves pv ps
  refine ⟨V, U, cv, cs,
    hV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    hU.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
    hva, hsa, hvt, hst, hpos, hUpos, hIv, hIs, hVbound, hUbound, W, hW, hWpos, p,
    ?_, ?_, ?_, ?_⟩
  · filter_upwards [hpv, hps, hWt, ae_restrict_mem measurableSet_Icc] with t hv hs hw ht
    rw [hpt t ht, hw, hv, hs]
    apply ContinuousLinearMap.ext
    intro b
    rfl
  · filter_upwards [hpd, hdv, hds, hWt] with t hp hv hs hw
    rw [hp, hv, hs, hw]
    apply ContinuousLinearMap.ext
    intro b
    change fv (pt t) (V t) b.1 + -(es (pt t) (U t) b.2) =
      fv (pt t) (V t) b.1 - es (pt t) (U t) b.2
    exact (sub_eq_add_neg _ _).symm
  · rw [hp0, hv0, hs0]
  · intro t a b
    rw [hpt t t.property]
    change pv.toFun t a + ps.toFun t b = _
    rw [← hvp t a, ← hsp t b]

end DifferentialGeometry.PDE.RicciFlow
