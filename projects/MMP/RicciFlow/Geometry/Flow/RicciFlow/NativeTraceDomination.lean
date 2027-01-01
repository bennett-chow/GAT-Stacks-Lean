/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEvolutionDomination
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassUniqueness
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarUniqueness
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport

/-! # Domination for the same native vector and scalar traces -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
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


private lemma project_mass_dual
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ}
    (mv fv : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (ms es : ℝ → Y →L[ℝ] Y →L[ℝ] ℝ)
    (V : ℝ → X) (U : ℝ → Y) (W : ℝ → X × Y)
    (hW : W =ᵐ[timeMeasure T] fun t => (V t, U t)) (iv₀ : X →L[ℝ] ℝ) (is₀ : Y →L[ℝ] ℝ)
    (p : timeH1 ((X × Y) →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T] fun t =>
      ((mv t).bilinearComp (ContinuousLinearMap.fst ℝ X Y) (ContinuousLinearMap.fst ℝ X Y) +
        (ms t).bilinearComp (ContinuousLinearMap.snd ℝ X Y) (ContinuousLinearMap.snd ℝ X Y))
          (W t))
    (hd : p.deriv =ᵐ[timeMeasure T] fun t =>
      ((fv t).bilinearComp (ContinuousLinearMap.fst ℝ X Y) (ContinuousLinearMap.fst ℝ X Y) -
        (es t).bilinearComp (ContinuousLinearMap.snd ℝ X Y) (ContinuousLinearMap.snd ℝ X Y))
          (W t))
    (h0 : p.initial = iv₀.comp (ContinuousLinearMap.fst ℝ X Y) +
      is₀.comp (ContinuousLinearMap.snd ℝ X Y)) :
    ∃ (pv : timeH1 (X →L[ℝ] ℝ) T) (ps : timeH1 (Y →L[ℝ] ℝ) T),
      (pv.toFun =ᵐ[timeMeasure T] fun t => mv t (V t)) ∧
      (pv.deriv =ᵐ[timeMeasure T] fun t => fv t (V t)) ∧ pv.initial = iv₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ a, pv.toFun t a = p.toFun t (a, 0)) ∧
      (ps.toFun =ᵐ[timeMeasure T] fun t => ms t (U t)) ∧
      (ps.deriv =ᵐ[timeMeasure T] fun t => -es t (U t)) ∧ ps.initial = is₀ ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ a, ps.toFun t a = p.toFun t (0, a)) := by
  let Lv := (ContinuousLinearMap.compL ℝ X (X × Y) ℝ).flip (ContinuousLinearMap.inl ℝ X Y)
  let Ls := (ContinuousLinearMap.compL ℝ Y (X × Y) ℝ).flip (ContinuousLinearMap.inr ℝ X Y)
  obtain ⟨pv, hv0, hvt, hvd⟩ := exists_timeH1_comp_clm Lv p
  obtain ⟨ps, hs0, hst, hsd⟩ := exists_timeH1_comp_clm Ls p
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T := ae_restrict_mem measurableSet_Icc
  refine ⟨pv, ps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hp, ht, hW] with t hpt htK hwt
    rw [hvt t htK, hpt, hwt]
    ext a
    simp [Lv]
  · filter_upwards [hd, hvd, hW] with t hdt hvdt hwt
    rw [hvdt, hdt, hwt]
    ext a
    simp [Lv]
  · rw [hv0, h0]
    ext a
    simp [Lv]
  · intro t htK a
    rw [hvt t htK]
    rfl
  · filter_upwards [hp, ht, hW] with t hpt htK hwt
    rw [hst t htK, hpt, hwt]
    ext a
    simp [Ls]
  · filter_upwards [hd, hsd, hW] with t hdt hsdt hwt
    rw [hsdt, hdt, hwt]
    ext a
    simp [Ls]
  · rw [hs0, h0]
    ext a
    simp [Ls]
  · intro t htK a
    rw [hst t htK]
    rfl

/-- Initial domination propagates to the same supplied native evolution traces and
actual physical H1 representatives, for every native physical norm family. -/
theorem native_vector_scalar_domination_of_traces
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c,
      VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR) :
    let q := S.family.metric c
    let K := Icc (c - T) c
    let gf := S.family.metric
    let g := fun t => S.family.metric (c - t)
    let hf := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) =>
      (show c - t ∈ K from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    let hbRev := fun t ht => hb (c - t) (hf t ht)
    let hARev := fun t ht => hA (c - t) (hf t ht)
    let hRRev := fun t ht => hR (c - t) (hf t ht)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let jv := TensorH1ComplToTensorL2 q 1 0
    let js := scalarH1ToL2 q
    let mv := vectorMetricFamilyMass q g hbRev hARev
    let fv := vectorMetricFamilyFlux q g hbRev hARev hRRev
    let ms := scalarMetricFamilyMass q g hbRev
    let es := scalarMetricFamilyEnergy q g hbRev
    let Jv := vectorL2FamilyMass q g hbRev
    let Js := scalarL2MetricFamilyMass q g hbRev
    let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv q (g t) (hbRev t t.property)
    let σ : Icc (0 : ℝ) T → K := fun t =>
      ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
    let tc : K := ⟨c, sub_le_self c hT.le, le_rfl⟩
    ∀ N : ∀ t : K, TensorL2 1 0 (gf t) → Lp ℝ 2 (riemannianVolumeMeasure I M (gf t)),
      (∀ t, LipschitzWith 1 (N t) ∧ ∀ a : SmoothCcTensor (gf t) 1 0,
        N t (a : TensorL2 1 0 (gf t)) =ᵐ[riemannianVolumeMeasure I M (gf t)]
          (fun x => Real.sqrt ((gf t).inner x (reconstructVectorField (gf t) a x)
            (reconstructVectorField (gf t) a x)))) →
    ∀ (u : TensorL2 1 0 q) (v : Lp ℝ 2 (riemannianVolumeMeasure I M q))
      (V : timeL2 (TensorH1Compl q 1 0) T) (U : timeL2 (TensorH1Compl q 0 0) T)
      (pv : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T)
      (ps : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T)
      (cv : C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (cs : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q))),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, N tc u x ≤ v x) →
      (pv.toFun =ᵐ[ν] fun t => mv (pt t) (V t)) →
      (pv.deriv =ᵐ[ν] fun t => fv (pt t) (V t)) →
      pv.initial = (innerSL ℝ u).comp jv →
      (ps.toFun =ᵐ[ν] fun t => ms (pt t) (U t)) →
      (ps.deriv =ᵐ[ν] fun t => -es (pt t) (U t)) →
      ps.initial = (innerSL ℝ v).comp js →
      ((fun t => cv (pt t)) =ᵐ[ν] fun t => jv (V t)) →
      ((fun t => cs (pt t)) =ᵐ[ν] fun t => js (U t)) →
      (∀ t z, Jv t (cv t) (jv z) = pv.toFun t z) →
      (∀ t z, Js t (cs t) (js z) = ps.toFun t z) →
      cv ⟨0, le_rfl, hT.le⟩ = u ∧ cs ⟨0, le_rfl, hT.le⟩ = v ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ cs t x ∧ N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        0 ≤ cs t x ∧ N (σ t) (Ft t (cv t)) x ≤ cs t x) ∧
      (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (pt r)),
        0 ≤ scalarH1ToL2 (g (pt r))
          (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (U r)) x ∧
        N (σ (pt r)) (TensorH1ComplToTensorL2 (g (pt r)) 1 0
          (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
            (hARev (pt r) (pt r).property) (V r))) x ≤
          scalarH1ToL2 (g (pt r))
            (scalarH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property) (U r)) x)
 := by
  intro q K gf g hf hbRev hARev hRRev ν pt jv js mv fv ms es Jv Js Ft σ tc
    N hN u v V U pv ps cv cs hu hpv hdv hpv0 hps hds hps0 hcva hcsa hmv hms
  obtain ⟨N₀, hN₀, _hNnorm, _A, _hA, hevol⟩ :=
    exists_native_dominated_vector_scalar_pair S hS hT hKR hKD hb hA hR hSc
  have hNN : N = N₀ := by
    funext t
    apply SmoothCcTensor.denseRange_toL2.equalizer (hN t).1.continuous (hN₀ t).1.continuous
    funext a
    apply Lp.ext
    exact ((hN t).2 a).trans ((hN₀ t).2 a).symm
  rw [← hNN] at hevol
  obtain ⟨V₀, U₀, cv₀, cs₀, _hVN, _hUN, _hcv₀a, _hcs₀a, hcv₀0, hcs₀0,
    hcs₀pos, _hU₀pos, _hIv, _hIs, _hEv, _hEs, W, hW, _hWpos, p, hp, hd, hp0,
    hpair, hdomq, hdomg⟩ := hevol u v hu
  have hWt : W =ᵐ[ν] fun t => (V₀ t, U₀ t) := by
    filter_upwards [ae_restrict_of_ae hW, ae_restrict_mem measurableSet_Icc] with t ht htK
    simpa only [indicator_of_mem htK] using ht
  obtain ⟨pv₀, ps₀, hpv₀, hdv₀, hpv₀0, hpv₀t, hps₀, hds₀, hps₀0, hps₀t⟩ :=
    project_mass_dual _ _ _ _ V₀ U₀ W hWt _ _ p hp hd hp0
  have hmv₀ (t : Icc (0 : ℝ) T) (z) : Jv t (cv₀ t) (jv z) = pv₀.toFun t z := by
    rw [hpv₀t t t.property z, hpair t z 0]
    simp only [map_zero, add_zero]
    rfl
  have hms₀ (t : Icc (0 : ℝ) T) (z) : Js t (cs₀ t) (js z) = ps₀.toFun t z := by
    rw [hps₀t t t.property z, hpair t 0 z]
    simp only [map_zero, zero_add]
    rfl
  have hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular := fun t ht => hKD (hf t ht)
  have hScRev : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (g t) x| ≤ KR := fun t ht => hSc (c - t) (hf t ht)
  have hev := native_vector_mass_trace_unique S hS hT hKR hKR hreg hbRev hARev hRRev hScRev
    V V₀ pv pv₀ hpv hpv₀ hdv hdv₀ (hpv0.trans hpv₀0.symm)
    cv cv₀ cv.continuous cv₀.continuous hmv hmv₀
  have hes := native_reversed_scalar_mass_trace_unique S hS hT hKR hreg hbRev hScRev
    U U₀ ps ps₀ hps hps₀ hds hds₀ (hps0.trans hps₀0.symm)
    cs cs₀ cs.continuous cs₀.continuous hms hms₀
  have hq (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂riemannianVolumeMeasure I M q,
      0 ≤ cs t x ∧ N (σ t) (Ft t (cv t)) x ≤ cs t x := by
    simpa only [congrFun hev t, congrFun hes t] using (hcs₀pos t).and (hdomq t)
  have hg (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
      0 ≤ cs t x ∧ N (σ t) (Ft t (cv t)) x ≤ cs t x := by
    have hac : riemannianVolumeMeasure I M (g t) ≪ riemannianVolumeMeasure I M q :=
      Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q (g t)
        (zero_lt_one.trans_le (hbRev t t.property).1)
        (fun x v => ((hbRev t t.property).2 x (mem_univ x) v).2))
    have hp : ∀ᵐ x ∂riemannianVolumeMeasure I M (g t), 0 ≤ cs₀ t x :=
      hac.ae_le (hcs₀pos t)
    simpa only [congrFun hev t, congrFun hes t] using hp.and (hdomg t)
  refine ⟨(congrFun hev _).trans hcv₀0, (congrFun hes _).trans hcs₀0, hq, hg, ?_⟩
  filter_upwards [hcva, hcsa] with r hvr hsr
  have hh := hg (pt r)
  rw [hvr, hsr] at hh
  have htrans : TensorH1ComplToTensorL2 (g (pt r)) 1 0
      (vectorH1MetricEquiv q (g (pt r)) (hbRev (pt r) (pt r).property)
        (hARev (pt r) (pt r).property) (V r)) = Ft (pt r) (jv (V r)) :=
    congrArg (fun F => F (V r))
      (vectorH1MetricEquiv_toL2 q (g (pt r)) (hbRev (pt r) (pt r).property)
        (hARev (pt r) (pt r).property))
  filter_upwards [hh,
    (scalarH1MetricEquiv_ae q (g (pt r)) (hbRev (pt r) (pt r).property) (U r)).2]
    with x hx hs
  simpa only [htrans, hs] using hx

end DifferentialGeometry.PDE.RicciFlow
