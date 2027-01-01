/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatDuality
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorAdjointTesting
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Native finite-domain forward sharp pairing in the reversed clock -/
noncomputable section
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


/-- The forward covector, raised by the current metric and read at r = c − time.
The derivative acts on its moving mass. The spatial domain is the Dirichlet completion. -/
def nativeForwardSharpTrace (S : SolutionOn (I := I) (M := M) D)
    {c T : ℝ} (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT)
    {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T)
    (u : Icc (0 : ℝ) b → TensorL2 1 0 (S.family.metric c)) : Prop :=
  let q := S.family.metric c
  let g := fun r => S.family.metric (c - r)
  let hb := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.metricBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hA := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.connectionBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hR := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.ricciBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hSc := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.scalarBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let X := TensorH1Compl q 1 0
  let pt := projIcc 0 b hb0.le
  let J := vectorL2FamilyMass q g hb
  let j := TensorH1ComplToTensorL2 q 1 0
  let A := vectorMetricFamilyAdjoint q g hb hA hR hSc
  (∀ z, Continuous (fun r => ⟪u r, z⟫_ℝ)) ∧
  ∃ (V : timeL2 X b) (p : timeH1 (X →L[ℝ] ℝ) b),
    (fun r => u (pt r)) =ᵐ[timeMeasure b] (fun r => j (V r)) ∧
    p.toFun =ᵐ[timeMeasure b] (fun r => (J (pt r) (j (V r))).comp j) ∧
    p.deriv =ᵐ[timeMeasure b] (fun r => A (pt r) (V r))

/-- Conservation at every clock and endpoint identification for arbitrary Hilbert tests. -/
def nativeForwardSharpDualityContract (S : SolutionOn (I := I) (M := M) D)
    {c T : ℝ} (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT)
    (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] : Prop :=
  ∀ {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T),
  let q := S.family.metric c
  let g := fun r => S.family.metric (c - r)
  let hb := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.metricBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let J := vectorL2FamilyMass q g hb
  let ι := fun r : Icc (0 : ℝ) b => (⟨r, r.property.1, r.property.2.trans hbT⟩ : Icc (0 : ℝ) T)
  let z : Icc (0 : ℝ) b := ⟨0, le_rfl, hb0.le⟩
  let e : Icc (0 : ℝ) b := ⟨b, hb0.le, le_rfl⟩
  ∀ u, nativeForwardSharpTrace S hT F hb0 hbT u →
    (∀ (a : TensorL2 1 0 q) (r : Icc (0 : ℝ) b),
      J r (F.vectorL2 a (ι r)) (u r) = ⟪a, u z⟫_ℝ) ∧
    ∀ (P : TensorL2 1 0 q →L[ℝ] Y) (y : Y),
      (∀ a, J e a (u e) = ⟪P a, y⟫_ℝ) →
      u z = (P.comp ((ContinuousMap.evalCLM ℝ (ι e)).comp F.vectorL2)).adjoint y

private lemma shorten_L2 {Y : Type*} [NormedAddCommGroup Y]
    {b T : ℝ} (hbT : b ≤ T) (a : timeL2 Y T) :
    ∃ d : timeL2 Y b, d =ᵐ[timeMeasure b] (fun r => a r) := by
  have hle : timeMeasure b ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hbT) le_rfl
  have h := (Lp.memLp a).mono_measure hle
  exact ⟨h.toLp (fun r => a r), h.coeFn_toLp⟩

private lemma shorten_trace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b T : ℝ} (hbT : b ≤ T) (p : timeH1 Y T) :
    ∃ w : timeH1 Y b, (∀ r ∈ Icc (0 : ℝ) b, w.toFun r = p.toFun r) ∧
      w.deriv =ᵐ[timeMeasure b] (fun r => p.deriv r) := by
  obtain ⟨d, he⟩ := shorten_L2 hbT p.deriv
  refine ⟨timeH1.mk p.initial d, ?_, ?_⟩
  · intro r hr
    rw [timeH1.toFun_apply, timeH1.toFun_apply, timeH1.initial_mk, timeH1.deriv_mk]
    refine congrArg (p.initial + ·) (intervalIntegral.integral_congr_ae_restrict ?_)
    exact ae_mono (Measure.restrict_mono
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hr.1.trans hr.2⟩ hr)) le_rfl) he
  · rw [timeH1.deriv_mk]
    exact he

open private weak_strong_mass_continuous from
  RicciFlow.Geometry.Flow.RicciFlow.NativeHeatDuality

private lemma constant_mass_pair {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {b : ℝ} (hb0 : 0 < b) (j : X →L[ℝ] L)
    (J R : Icc (0 : ℝ) b → L →L[ℝ] L →L[ℝ] ℝ)
    (hJ : Continuous J) (hR : ∀ x y, Continuous (fun t => R t x y))
    {N : ℝ} (hN : 0 ≤ N) (hRb : ∀ t, ‖R t‖ ≤ N)
    (hs : ∀ t x y, J t x y = J t y x) (hrs : ∀ t x y, R t x y = R t y x)
    (hd : ∀ (x y : L) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b),
      HasDerivWithinAt (fun r => J (projIcc 0 b hb0.le r) x y)
        (R ⟨t, ht⟩ x y) (Icc 0 b) t)
    (v u : Icc (0 : ℝ) b → L) (hv : Continuous v)
    (hu : ∀ y, Continuous (fun t => ⟪u t, y⟫_ℝ))
    (U V : timeL2 X b) (w p : timeH1 (X →L[ℝ] ℝ) b)
    (hw : w.toFun =ᵐ[timeMeasure b] fun r => (J (projIcc 0 b hb0.le r) (j (U r))).comp j)
    (hp : p.toFun =ᵐ[timeMeasure b] fun r => (J (projIcc 0 b hb0.le r) (j (V r))).comp j)
    (hvU : (fun r => v (projIcc 0 b hb0.le r)) =ᵐ[timeMeasure b] fun r => j (U r))
    (huV : (fun r => u (projIcc 0 b hb0.le r)) =ᵐ[timeMeasure b] fun r => j (V r))
    (hc : ∀ᵐ r ∂timeMeasure b, w.deriv r (V r) + p.deriv r (U r) -
      R (projIcc 0 b hb0.le r) (j (U r)) (j (V r)) = 0)
    (r z : Icc (0 : ℝ) b) : J r (v r) (u r) = J z (v z) (u z) := by
  let pt := projIcc 0 b hb0.le
  obtain ⟨_, _, B, _, _, _, _, hFTC, _, huniq⟩ :=
    exists_weak_moving_mass_pairing hb0 j J R hJ hR hN hRb hs hrs hd U V w p hw hp
  have hC : Continuous (fun t => J (pt t) (v (pt t)) (u (pt t))) :=
    ((weak_strong_mass_continuous J hJ hs u hu v hv).congr
      (fun t => hs t (u t) (v t))).comp continuous_projIcc
  have he (t : Icc (0 : ℝ) b) : J t (v t) (u t) = B t := by
    have hae : (fun r => J (pt r) (v (pt r)) (u (pt r))) =ᵐ[timeMeasure b]
        fun r => J (pt r) (j (U r)) (j (V r)) := by
      filter_upwards [hvU, huV] with r ha hb
      exact congrArg₂ (fun x y => J (pt r) x y) ha hb
    have h := huniq _ hC.continuousOn hae t.property
    simpa only [pt, projIcc_of_mem hb0.le t.property] using h
  rw [he r, he z, ← sub_eq_zero, hFTC z z.property r r.property]
  rw [intervalIntegral.integral_congr_ae_restrict (ae_mono (Measure.restrict_mono
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc z.property r.property)) le_rfl)
      (show (fun t => w.deriv t (V t) + p.deriv t (U t) -
        R (pt t) (j (U t)) (j (V t))) =ᵐ[timeMeasure b] (fun _ => (0 : ℝ)) from hc))]
  exact intervalIntegral.integral_zero

private lemma shorten_reverse (S : SolutionOn (I := I) (M := M) D)
    {c T : ℝ} (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT)
    {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T) (a : TensorL2 1 0 (S.family.metric c)) :
  let q := S.family.metric c
  let g := fun r => S.family.metric (c - r)
  let hb := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.metricBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hA := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.connectionBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hR := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.ricciBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let X := TensorH1Compl q 1 0
  let pt := projIcc 0 b hb0.le
  let J := vectorL2FamilyMass q g hb
  let j := TensorH1ComplToTensorL2 q 1 0
  let f := vectorMetricFamilyFlux q g hb hA hR
  let ι := fun r : Icc (0 : ℝ) b => (⟨r, r.property.1, r.property.2.trans hbT⟩ : Icc (0 : ℝ) T)
  let v := fun r => F.vectorL2 a (ι r)
  let z : Icc (0 : ℝ) b := ⟨0, le_rfl, hb0.le⟩
  (∀ y, J z (v z) y = ⟪a, y⟫_ℝ) ∧
  ∃ (U : timeL2 X b) (w : timeH1 (X →L[ℝ] ℝ) b),
    (fun r => v (pt r)) =ᵐ[timeMeasure b] (fun r => j (U r)) ∧
    w.toFun =ᵐ[timeMeasure b] (fun r => (J (pt r) (j (U r))).comp j) ∧
    w.deriv =ᵐ[timeMeasure b] (fun r => f (pt r) (U r)) := by
  intro q g hb hA hR X pt J j f ι v z
  obtain ⟨p, hp, hd, h0, hv, hval⟩ := F.vectorWeak a
  have hle : timeMeasure b ≤ timeMeasure T :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hbT) le_rfl
  constructor
  · intro y
    refine (denseRange_vectorH1ToL2 q).induction_on y
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    have h := hval (ι z) x
    change J z (v z) (j x) = p.toFun 0 x at h
    rw [timeH1.toFun_zero, h0] at h
    exact h
  obtain ⟨U, hU⟩ := shorten_L2 hbT (F.vectorH1 a)
  obtain ⟨w, hw, hwd⟩ := shorten_trace hbT p
  refine ⟨U, w, ?_, ?_, ?_⟩
  · filter_upwards [ae_mono hle hv, hU, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with t hv' hu ht
    rw [projIcc_of_mem hT.le (Icc_subset_Icc le_rfl hbT ht)] at hv'
    dsimp only [pt]
    rw [hu, projIcc_of_mem hb0.le ht]
    exact hv'
  · filter_upwards [ae_mono hle hp, hU, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with t hp' hu ht
    rw [projIcc_of_mem hT.le (Icc_subset_Icc le_rfl hbT ht)] at hp'
    dsimp only [pt]
    rw [hw t ht, hp', hu, projIcc_of_mem hb0.le ht]
    ext x
    exact (vectorL2FamilyMass_h1 q g hb hA ⟨t, ht⟩ _ x).symm
  · filter_upwards [ae_mono hle hd, hU, hwd, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with t hd' hu hw' ht
    rw [projIcc_of_mem hT.le (Icc_subset_Icc le_rfl hbT ht)] at hd'
    dsimp only [pt]
    rw [hw', hu, projIcc_of_mem hb0.le ht]
    exact hd'

open private flux_rate_adjoint from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorAdjointTesting

/-- Forward sharp paths pair constantly with the reverse propagator, even at both traces. -/
theorem native_forward_sharp_duality (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (F : NativeSlabEvolution (c := c) S hT)
    (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] :
    nativeForwardSharpDualityContract S hT F Y := by
  intro b hb0 hbT q g hb J ι z e u hu
  let hA := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.connectionBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hR := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.ricciBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hSc := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.scalarBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let j := TensorH1ComplToTensorL2 q 1 0
  let pt := projIcc 0 b hb0.le
  let R := vectorL2FamilyMassRate q g hb hR hSc
  let A := vectorMetricFamilyAdjoint q g hb hA hR hSc
  have hsub (t) (ht : t ∈ Icc (0 : ℝ) b) := hreg t (Icc_subset_Icc le_rfl hbT ht)
  have hK := zero_le_one.trans F.curvatureConstant_ge_one
  have hv := reversed_vectorL2FamilyMass_variation S hS hb0 hK hK hsub hb hR hSc
  dsimp only at hv
  obtain ⟨L, hL, hbd⟩ := vectorL2FamilyMass_bounds q g hb hR hSc hK hK
  obtain ⟨LJ, hLJ, hLip⟩ := hv.2.2
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨LJ, zero_le_one.trans hLJ⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  let Drev : RealTimeInterval := {
    carrier := {t : ℝ | c - t ∈ D.carrier}
    regular := {t : ℝ | c - t ∈ D.regular}
    initial := c - D.initial
    initial_mem := by
      change c - (c - D.initial) ∈ D.carrier
      simpa only [sub_sub_cancel] using D.initial_mem
    regular_subset := fun _ ht => D.regular_subset ht
    regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
    regular_mem_nhds := by
      intro t ht
      exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht) (fun _ ht => ht)
  have hc := vectorL2FamilyMass_continuous q g hb hR hSc hg hsub hK hK
  have hRc (a y : TensorL2 1 0 q) : Continuous (fun t => R t a y) := by
    have hh := hc.2.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) b => t)).prodMk
      (continuous_const (y := (a, y))))
    exact hh
  have hRb (t : Icc (0 : ℝ) b) : ‖R t‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (zero_le_one.trans hL)
    intro a b
    exact (hbd t a b).2.1
  have hsym (t : Icc (0 : ℝ) b) (a b : TensorL2 1 0 q) : J t a b = J t b a :=
    (hbd t a b).2.2.2.1
  obtain ⟨huc, V, p, huV, hp, hpd⟩ := hu
  have hpair (a : TensorL2 1 0 q) (r : Icc (0 : ℝ) b) :
      J r (F.vectorL2 a (ι r)) (u r) = ⟪a, u z⟫_ℝ := by
    let v := fun r => F.vectorL2 a (ι r)
    have hvc : Continuous v :=
      (F.vectorL2 a).continuous.comp (continuous_subtype_val.subtype_mk _)
    obtain ⟨hinit, U, w, hvU, hw, hwd⟩ := shorten_reverse S hT F hb0 hbT a
    refine Eq.trans ?_ (hinit (u z))
    refine constant_mass_pair hb0 j J R hJ hRc (zero_le_one.trans hL) hRb hsym
      (fun t x y => (hbd t x y).2.2.2.2) hv.2.1 v u hvc huc U V w p hw hp hvU huV ?_ r z
    filter_upwards [hwd, hpd] with t hw' hp'
    rw [hw', hp']
    have ha : A (pt t) (V t) (U t) = A (pt t) (U t) (V t) :=
      vectorH1AdjointForm_symm (g (pt t)) (hR _ (pt t).property)
        (hSc _ (pt t).property) _ _
    have hf := flux_rate_adjoint q g hb hA hR hSc (pt t) (U t) (V t)
    rw [add_sub_right_comm]
    exact (congrArg (· + A (pt t) (V t) (U t)) hf).trans (by rw [ha]; exact neg_add_cancel _)
  refine ⟨hpair, ?_⟩
  intro P y hy
  apply ext_inner_left ℝ
  intro a
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (hpair a e).symm.trans (hy _)

end DifferentialGeometry.PDE.RicciFlow
end
