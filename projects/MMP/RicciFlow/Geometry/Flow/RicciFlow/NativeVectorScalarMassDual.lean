/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarMassTrace
import RicciFlow.Geometry.Flow.RicciFlow.VectorH1Evolution

/-! # Constructed native vector-scalar pair mass-dual evolution -/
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

/-- Construct the actual pair, whole-line zero extension, mass dual, flux and initial pairing. -/
theorem exists_native_vector_scalar_mass_dual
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
    let pt := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let mv := vectorMetricFamilyMass q g hb hA
    let fv := vectorMetricFamilyFlux q g hb hA hR
    let ms := scalarMetricFamilyMass q g hb
    let es := scalarMetricFamilyEnergy q g hb
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (mv t).bilinearComp iv iv + (ms t).bilinearComp is is
    let F : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (fv t).bilinearComp iv iv - (es t).bilinearComp is is
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (u : TensorL2 1 0 q)
      (v : Lp ℝ 2 (riemannianVolumeMeasure I M q)),
      ∃ V : timeL2 (TensorH1Compl q 1 0) T,
      ∃ U : timeL2 (TensorH1Compl q 0 0) T,
        ‖V‖ ^ 2 ≤ A * ‖u‖ ^ 2 ∧
        ‖U‖ ^ 2 ≤ (Real.sqrt (C ^ Module.finrank ℝ E) * C) * (T + 1 / 2) *
          (‖v‖ ^ 2 * Real.exp (KS * T)) ∧
        ∃ W : Lp X 2 (volume : Measure ℝ),
          W =ᵐ[volume] (Icc (0 : ℝ) T).indicator (fun t => (V t, U t)) ∧
          ∃ p : timeH1 (X →L[ℝ] ℝ) T,
            p.toFun =ᵐ[timeMeasure T] (fun t => J (pt t) (W t)) ∧
            p.deriv =ᵐ[timeMeasure T] (fun t => F (pt t) (W t)) ∧
            p.initial = ((innerSL ℝ u).comp (TensorH1ComplToTensorL2 q 1 0)).comp iv +
              ((innerSL ℝ v).comp (scalarH1ToL2 q)).comp is := by
  intro q g pt X iv is mv fv ms es J F
  obtain ⟨_P, Q, A, hA1, hQ⟩ := exists_native_vector_h1_evolution S hS hT hKR hKS
    hreg hb hA hR hSc
  refine ⟨A, hA1, fun u v => ?_⟩
  obtain ⟨hV, pv, hpv, hdv, hv0, _hphysical, _hpairs, _htrace, _henergy, _hbound⟩ := hQ u
  obtain ⟨U, hU, _hweak, ps, hps, hds, hs0⟩ :=
    exists_native_reversed_scalar_mass_trace S hS hT hKS hreg hb hSc v
  let V := Q u
  have hpair := pair_memLp V U
  have hzero : MemLp ((Icc (0 : ℝ) T).indicator (fun t => (V t, U t))) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc).mpr hpair
  let W : Lp X 2 (volume : Measure ℝ) := hzero.toLp _
  have hW : W =ᵐ[volume] (Icc (0 : ℝ) T).indicator (fun t => (V t, U t)) :=
    MemLp.coeFn_toLp _
  have hWt : W =ᵐ[timeMeasure T] (fun t => (V t, U t)) := by
    filter_upwards [ae_restrict_of_ae hW, ae_restrict_mem measurableSet_Icc] with t hw ht
    rw [hw, indicator_of_mem ht]
  obtain ⟨p, hp0, hpt, hpd⟩ := combine_dual_curves pv ps
  refine ⟨V, U, hV, hU, W, hW, p, ?_, ?_, ?_⟩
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

end DifferentialGeometry.PDE.RicciFlow
