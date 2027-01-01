/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpVariational

/-! # Strong forward sharp paths and finite endpoint transposes -/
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


/-- Actual continuous forward energy solutions with the given earlier trace.
The test operator P specifies the earlier datum in its current metric. -/
def nativeForwardSharpPathContract (S : SolutionOn (I := I) (M := M) D)
    {c T : ℝ} (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT)
    (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] : Prop :=
  ∀ {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T),
  let q := S.family.metric c
  let g := fun r => S.family.metric (c - r)
  let hb := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.metricBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let J := vectorL2FamilyMass q g hb
  let L := TensorL2 1 0 q
  let z : Icc (0 : ℝ) b := ⟨0, le_rfl, hb0.le⟩
  let e : Icc (0 : ℝ) b := ⟨b, hb0.le, le_rfl⟩
  let t : Icc (0 : ℝ) T := ⟨b, hb0.le, hbT⟩
  (∀ f : L, ∃ u, Continuous u ∧ nativeForwardSharpTrace S hT F hb0 hbT u ∧ u e = f) ∧
  ∀ (P : L →L[ℝ] Y) (y : Y), ∃ u,
    Continuous u ∧ nativeForwardSharpTrace S hT F hb0 hbT u ∧
    (∀ w, J e w (u e) = ⟪P w, y⟫_ℝ) ∧
    u z = (P.comp ((ContinuousMap.evalCLM ℝ t).comp F.vectorL2)).adjoint y

open private continuous_le_of_ae dense_pair_continuous mass_unique from
  RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassStrongInitialTrace

-- Use the dense extension from moving_mass_strong_initial_trace before specifying
-- an endpoint vector. Here the dual endpoint is prescribed at the other end.
private lemma strong_path
    {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L) (hi : DenseRange i)
    (J : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ) (hJ : Continuous J)
    (hsym : ∀ t a b, J t a b = J t b a)
    {C : ℝ} (hC : 0 < C) (hco : ∀ t a, C * ‖a‖ ^ 2 ≤ J t a a)
    (U : timeL2 X T) (p : timeH1 (X →L[ℝ] ℝ) T)
    (hp : p.toFun =ᵐ[timeMeasure T]
      (fun t => (J (projIcc 0 T hT.le t) (i (U t))).comp i))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hLip : ∀ s t : Icc (0 : ℝ) T, ‖J t - J s‖ ≤ B * |(t : ℝ) - s|)
    (E : ℝ → ℝ) (hE : ContinuousOn E (Icc 0 T))
    (hEa : E =ᵐ[timeMeasure T]
      (fun t => J (projIcc 0 T hT.le t) (i (U t)) (i (U t)))) :
    ∃ v : Icc (0 : ℝ) T → L, Continuous v ∧
      (fun t => v (projIcc 0 T hT.le t)) =ᵐ[timeMeasure T] (fun t => i (U t)) ∧
      (∀ t z, J t (v t) (i z) = p.toFun t z) := by
  classical
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hE
  obtain ⟨N, hN⟩ := isCompact_univ.exists_bound_of_continuousOn hJ.continuousOn
  let M := Real.sqrt (max 0 B / C)
  have hnorm {t : Icc (0 : ℝ) T} {a : L} (ha : J t a a ≤ E t) : ‖a‖ ≤ M := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hC).mpr
    calc
      ‖a‖ ^ 2 * C = C * ‖a‖ ^ 2 := mul_comm _ _
      _ ≤ J t a a := hco t a
      _ ≤ E t := ha
      _ ≤ ‖E t‖ := le_abs_self _
      _ ≤ B := hB t t.property
      _ ≤ max 0 B := le_max_right _ _
  have hN' (t : Icc (0 : ℝ) T) : ‖J t‖ ≤ max 0 N := (hN t (mem_univ t)).trans
    (le_max_right _ _)
  let K := max 0 N * M
  have hK : 0 ≤ K := mul_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
  have hpbound (z : X) (t : Icc (0 : ℝ) T) : ‖p.toFun t z‖ ≤ K * ‖i z‖ := by
    apply continuous_le_of_ae hT
      (p.continuousOn_toFun.clm_apply continuousOn_const).norm continuousOn_const _ t t.property
    filter_upwards [hp, hEa, ae_restrict_mem measurableSet_Icc] with r hr he hrK
    rw [hr]
    have hv : ‖i (U r)‖ ≤ M := hnorm (t := ⟨r, hrK⟩) (by
      simpa only [pt, projIcc_of_mem hT.le hrK] using he.symm.le)
    calc
      _ ≤ ‖J (pt r) (i (U r))‖ * ‖i z‖ := (J (pt r) (i (U r))).le_opNorm _
      _ ≤ (‖J (pt r)‖ * ‖i (U r)‖) * ‖i z‖ := by
        gcongr
        exact (J (pt r)).le_opNorm _
      _ ≤ K * ‖i z‖ := by dsimp only [K]; gcongr; exact hN' _
  let ell := fun t : Icc (0 : ℝ) T => (p.toFun t).toLinearMap.extendOfNorm i.toLinearMap
  have hell (t : Icc (0 : ℝ) T) (z : X) : ell t (i z) = p.toFun t z :=
    LinearMap.extendOfNorm_eq hi ⟨K, fun a => hpbound a t⟩ z
  have hbound (t : Icc (0 : ℝ) T) : ‖ell t‖ ≤ K :=
    LinearMap.opNorm_extendOfNorm_le hi hK (fun z => hpbound z t)
  have hc (b : L) : Continuous (fun t => ell t b) := by
    apply dense_pair_continuous i hi ell hbound
    intro z
    simp only [hell]
    exact continuousOn_iff_continuous_domRestrict.mp
      (p.continuousOn_toFun.clm_apply continuousOn_const)
  have hco' (t : Icc (0 : ℝ) T) : IsCoercive (J t) :=
    ⟨C, hC, fun a => by simpa only [pow_two, mul_assoc] using hco t a⟩
  let A := fun t => (hco' t).continuousLinearEquivOfBilin
  let v := fun t => (A t).symm ((InnerProductSpace.toDual ℝ L).symm (ell t))
  have hv (t : Icc (0 : ℝ) T) (b : L) : J t (v t) b = ell t b := by
    have hh := (hco' t).continuousLinearEquivOfBilin_apply (v t) b
    have he : A t (v t) = (InnerProductSpace.toDual ℝ L).symm (ell t) :=
      (A t).apply_symm_apply _
    change ⟪A t (v t), b⟫_ℝ = J t (v t) b at hh
    rw [he, InnerProductSpace.toDual_symm_apply] at hh
    exact hh.symm
  have hpv (t : Icc (0 : ℝ) T) (z : X) : J t (v t) (i z) = p.toFun t z := by
    rw [hv, hell]
  have hae : (fun t => v (pt t)) =ᵐ[timeMeasure T] (fun t => i (U t)) := by
    filter_upwards [hp, ae_restrict_mem measurableSet_Icc] with t ht htK
    apply mass_unique i hi (J (pt t)) hC (hco (pt t))
    intro z
    rw [hpv]
    simp only [pt, projIcc_of_mem hT.le htK, ht, ContinuousLinearMap.comp_apply]
  have hvc (x : L) : Continuous (fun t => J t (v t) x) :=
    (hc x).congr (fun t => (hv t x).symm)
  have h := moving_mass_energy_eq_and_continuous hT i hi J hJ hsym hC hco hB0 hLip
    U p hp E hE hEa v hpv hvc
  exact ⟨v, h.2, hae, hpv⟩

private lemma recover_mass {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {b : ℝ} (hb : 0 < b) (m a : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (V : timeL2 X b) (E : X →L[ℝ] ℝ)
    (hm : MemLp (fun t => m t (V t)) 2 (timeMeasure b))
    (ha : MemLp (fun t => a t (V t)) 2 (timeMeasure b))
    (hV : ∀ η : ℝ → X, ContDiff ℝ 1 η → η 0 = 0 →
      (∫ t, a t (V t) (η t) + m t (V t) (deriv η t) ∂timeMeasure b) = E (η b)) :
    ∃ p : timeH1 (X →L[ℝ] ℝ) b,
      p.toFun =ᵐ[timeMeasure b] (fun t => m t (V t)) ∧
      p.deriv =ᵐ[timeMeasure b] (fun t => a t (V t)) ∧ p.toFun b = E := by
  have weak (z : X) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (h0 : φ 0 = 0) :
      (∫ t, deriv φ t * m t (V t) z ∂timeMeasure b) +
        (∫ t, φ t * a t (V t) z ∂timeMeasure b) = φ b * E z := by
    let ev : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
    have hi : Integrable (fun t => deriv φ t * m t (V t) z) (timeMeasure b) :=
      (memLp_of_continuousOn (hφ.continuous_deriv le_rfl).continuousOn).integrable_mul
        (ev.comp_memLp' hm)
    have hj : Integrable (fun t => φ t * a t (V t) z) (timeMeasure b) :=
      (memLp_of_continuousOn hφ.continuous.continuousOn).integrable_mul (ev.comp_memLp' ha)
    have hder (t : ℝ) : deriv (fun r => φ r • z) t = deriv φ t • z :=
      ((hφ.differentiable one_ne_zero t).hasDerivAt.smul_const z).deriv
    have h := hV (fun r => φ r • z) (hφ.smul contDiff_const) (by rw [h0, zero_smul])
    rw [add_comm, ← integral_add hj hi]
    simpa only [hder, map_smul, smul_eq_mul] using h
  obtain ⟨p, hp, hd⟩ := exists_timeH1_dual_of_weak_deriv hb hm ha (by
    intro z φ hφ _ hs
    have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => lt_irrefl (0 : ℝ) (hs ht).1)
    have he : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun ht => lt_irrefl b (hs ht).2)
    have h := weak z φ (hφ.of_le (by norm_cast)) h0
    rw [he, zero_mul] at h
    rw [setIntegral_congr_set Ioo_ae_eq_Icc, setIntegral_congr_set Ioo_ae_eq_Icc]
    exact eq_neg_of_add_eq_zero_left h)
  refine ⟨p, hp.symm, hd, ?_⟩
  ext z
  let ev : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
  obtain ⟨pz, _, hpz, hdz⟩ := exists_timeH1_comp_clm ev p
  let φ : ℝ → ℝ := fun t => t
  have hφ : ContDiff ℝ 1 φ := contDiff_id
  have hibp := pz.integral_mul_deriv_add_deriv_mul hb.le hφ.contDiffOn
  have h1 : (∫ t, pz.toFun t * deriv φ t ∂timeMeasure b) =
      ∫ t, deriv φ t * m t (V t) z ∂timeMeasure b := by
    apply integral_congr_ae
    filter_upwards [hp, ae_restrict_mem measurableSet_Icc] with t ht hti
    rw [hpz t hti]
    change p.toFun t z * deriv φ t = _
    rw [← ht, mul_comm]
  have h2 : (∫ t, φ t * pz.deriv t ∂timeMeasure b) =
      ∫ t, φ t * a t (V t) z ∂timeMeasure b := by
    apply integral_congr_ae
    filter_upwards [hdz, hd] with t ht htd
    rw [ht]
    change φ t * p.deriv t z = _
    rw [htd]
  rw [h1, h2, weak z φ hφ rfl, hpz b ⟨hb.le, le_rfl⟩] at hibp
  change p.toFun b z * b - pz.toFun 0 * 0 = b * E z at hibp
  exact mul_right_cancel₀ hb.ne' (by linarith only [hibp])

open private form_dual_memLp from RicciFlow.Geometry.Flow.RicciFlow.VectorMassTrace

private lemma sharp_mass (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T) :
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
  let e : Icc (0 : ℝ) b := ⟨b, hb0.le, le_rfl⟩
  ∀ f : TensorL2 1 0 q, ∃ (V : timeL2 X b) (p : timeH1 (X →L[ℝ] ℝ) b),
    p.toFun =ᵐ[timeMeasure b] (fun t => (J (pt t) (j (V t))).comp j) ∧
    p.deriv =ᵐ[timeMeasure b] (fun t => A (pt t) (V t)) ∧ p.toFun b = (J e f).comp j := by
  intro q g hb hA hR hSc X pt J j A e f
  have hsub (t) (ht : t ∈ Icc (0 : ℝ) b) := hreg t (Icc_subset_Icc le_rfl hbT ht)
  have hK := zero_le_one.trans F.curvatureConstant_ge_one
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
  have hc := vectorMetricFamilyForms_continuous q g hb hA hR hSc hg hsub hK hK
  obtain ⟨N, hN, hn⟩ := vectorMetricFamilyForms_bound q g hb hA hR hSc hK hK
  let m := vectorMetricFamilyMass q g hb hA
  obtain ⟨V, hV⟩ := native_forward_sharp_variational S hS hT hreg F hb0 hbT f
  have hm := form_dual_memLp m hc.1 (zero_le_one.trans hN)
    (fun t x y => (hn t x y).1) pt continuous_projIcc V
  have ha := form_dual_memLp A hc.2.2 (zero_le_one.trans hN)
    (fun t x y => (hn t x y).2.2) pt continuous_projIcc V
  have he (t : ℝ) (x y : X) : J (pt t) (j x) (j y) = m (pt t) x y :=
    vectorL2FamilyMass_h1 q g hb hA (pt t) x y
  obtain ⟨p, hp, hd, hpb⟩ := recover_mass hb0 (fun t => m (pt t)) (fun t => A (pt t))
    V ((J e f).comp j) hm ha (by
      intro η hη h0
      have h := (hV η hη h0).2
      exact Eq.trans (integral_congr_ae (Eventually.of_forall fun r =>
        congrArg (A (pt r) (V r) (η r) + ·) (he r (V r) (deriv η r)).symm)) h)
  refine ⟨V, p, ?_, hd, hpb⟩
  filter_upwards [hp] with r h
  rw [h]
  ext x
  exact (he r (V r) x).symm

private lemma continuous_solution (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T)
    (f : TensorL2 1 0 (S.family.metric c)) :
    ∃ u, Continuous u ∧ nativeForwardSharpTrace S hT F hb0 hbT u ∧
      u ⟨b, hb0.le, le_rfl⟩ = f := by
  let q := S.family.metric c
  let g := fun r => S.family.metric (c - r)
  let hb := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.metricBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let J := vectorL2FamilyMass q g hb
  let hR := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.ricciBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hSc := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.scalarBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let j := TensorH1ComplToTensorL2 q 1 0
  let pt := projIcc 0 b hb0.le
  let R := vectorL2FamilyMassRate q g hb hR hSc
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
  have hco (t : Icc (0 : ℝ) b) (x : TensorL2 1 0 q) : L⁻¹ * ‖x‖ ^ 2 ≤ J t x x :=
    (hbd t x x).2.2.1
  have hL' := inv_pos.mpr (zero_lt_one.trans_le hL)
  obtain ⟨V, p, hp, hd, hpb⟩ := sharp_mass S hS hT hreg F hb0 hbT f
  obtain ⟨_, _, E, _, hEc, hEa, _⟩ :=
    exists_weak_moving_mass_energy hb0 j J R hJ hRc (zero_le_one.trans hL)
      hRb hsym hv.2.1 V p hp
  obtain ⟨u, hu, hua, hup⟩ := strong_path hb0 j (denseRange_vectorH1ToL2 q)
    J hJ hsym hL' hco V p hp (zero_le_one.trans hLJ) hLip E hEc hEa
  refine ⟨u, hu, ⟨fun x => hu.inner continuous_const, V, p, hua, hp, hd⟩, ?_⟩
  let e : Icc (0 : ℝ) b := ⟨b, hb0.le, le_rfl⟩
  apply mass_unique j (denseRange_vectorH1ToL2 q) (J e) hL' (hco e)
  intro x
  exact (hup e x).trans (DFunLike.congr_fun hpb x)

/-- Recover the strong time path and identify its final value for every test operator. -/
theorem native_forward_sharp_path (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (F : NativeSlabEvolution (c := c) S hT)
    (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] :
    nativeForwardSharpPathContract S hT F Y := by
  intro b hb0 hbT q g hb J L z e t
  have hall := continuous_solution S hS hT hreg F hb0 hbT
  refine ⟨hall, ?_⟩
  intro P y
  let G := vectorL2MetricEquiv q (g e) (hb e e.property)
  let Q := P.comp G.symm.toContinuousLinearMap
  let f := G.symm (Q.adjoint y)
  obtain ⟨u, huc, hu, he⟩ := hall f
  have hi (w : L) : J e w (u e) = ⟪P w, y⟫_ℝ := by
    rw [he]
    change ⟪G w, G (G.symm (Q.adjoint y))⟫_ℝ = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪P (G.symm (G w)), y⟫_ℝ = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨u, huc, hu, hi, (native_forward_sharp_duality S hS hT hreg F Y hb0 hbT u hu).2 P y hi⟩

end DifferentialGeometry.PDE.RicciFlow
end
