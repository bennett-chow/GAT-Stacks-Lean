/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpPath

/-! # Forward sharp evolution and moving energy control -/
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


/-- The forward solution operator characterizes even the weakly continuous paths.
In the elapsed clock the mass times the integrating factor increases. -/
def nativeForwardSharpEvolutionContract (S : SolutionOn (I := I) (M := M) D)
    {c T : ℝ} (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT) : Prop :=
  let q := S.family.metric c
  let L := TensorL2 1 0 q
  ∃ P : ∀ (b : ℝ), 0 < b → b ≤ T → L →L[ℝ] C(Icc (0 : ℝ) b, L),
  ∀ (b : ℝ) (hb0 : 0 < b) (hbT : b ≤ T),
  let g := fun r => S.family.metric (c - r)
  let hb := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.metricBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let J := vectorL2FamilyMass q g hb
  let e : Icc (0 : ℝ) b := ⟨b, hb0.le, le_rfl⟩
  let w := fun t : Icc (0 : ℝ) b => Real.exp (F.curvatureConstant * (t : ℝ))
  let H := P b hb0 hbT
  (∀ f, nativeForwardSharpTrace S hT F hb0 hbT (H f) ∧ H f e = f) ∧
    (∀ u, nativeForwardSharpTrace S hT F hb0 hbT u →
      u = ⇑(H (u e)) ∧
      Monotone (fun t => w t * J t (u t) (u t))) ∧
    ∀ (a : ℝ) (ha : 0 < a) (hab : a ≤ b) (f : L) (r : Icc (0 : ℝ) a),
      P a ha (hab.trans hbT) (H f ⟨a, ha.le, hab⟩) r =
        H f ⟨r, r.property.1, r.property.2.trans hab⟩

private lemma weighted_mono {b K : ℝ} (hb : 0 < b) (E Q : ℝ → ℝ)
    (hac : AbsolutelyContinuousOnInterval E 0 b)
    (hd : ∀ᵐ r ∂timeMeasure b, HasDerivAt E (Q r) r)
    (hr : ∀ᵐ r ∂timeMeasure b, 0 ≤ K * E r + Q r) :
    Monotone (fun t : Icc (0 : ℝ) b => Real.exp (K * t.val) * E t) := by
  let w := fun r : ℝ => Real.exp (K * r)
  have hw : ContDiff ℝ 1 w := by dsimp [w]; fun_prop
  have hw' (t : ℝ) : HasDerivAt w (w t * K) t := by
    simpa only [w, id_eq, mul_one] using ((hasDerivAt_id t).const_mul K).exp
  have hpos : ∀ᵐ r ∂timeMeasure b, 0 ≤ deriv (fun t => w t * E t) r := by
    filter_upwards [hd, hr] with r h h'
    change 0 ≤ deriv (w * E) r
    rw [((hw' r).mul h).deriv, mul_assoc, ← mul_add]
    exact mul_nonneg (Real.exp_pos _).le h'
  intro s t hst
  have hst' : s.val ≤ t.val := hst
  have hsub : uIcc s.val t.val ⊆ uIcc (0 : ℝ) b := by
    rw [uIcc_of_le hb.le]
    exact uIcc_subset_Icc s.property t.property
  have hi := intervalIntegral.integral_nonneg_of_ae_restrict hst'
    (ae_mono (Measure.restrict_mono (Icc_subset_Icc s.property.1 t.property.2) le_rfl) hpos)
  rw [((hw.contDiffOn.absolutelyContinuousOnInterval.fun_mul hac).mono hsub).integral_deriv_eq_sub]
    at hi
  exact sub_nonneg.mp hi

private lemma weak_eq {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    {b : ℝ} (hb : 0 < b) (u v : Icc (0 : ℝ) b → L)
    (hu : ∀ z, Continuous (fun r => ⟪u r, z⟫_ℝ)) (hv : Continuous v)
    (he : (fun r => u (projIcc 0 b hb.le r)) =ᵐ[timeMeasure b]
      (fun r => v (projIcc 0 b hb.le r))) : u = v := by
  funext t
  apply ext_inner_right ℝ
  intro z
  let pt := projIcc 0 b hb.le
  have hh : (fun r => ⟪u (pt r), z⟫_ℝ) =ᵐ[timeMeasure b] (fun r => ⟪v (pt r), z⟫_ℝ) := by
    filter_upwards [he] with r h
    exact congrArg (fun a => ⟪a, z⟫_ℝ) h
  have hp : Continuous pt := continuous_projIcc
  have eq := Measure.eqOn_Icc_of_ae_eq volume hb.ne hh ((hu z).comp hp).continuousOn
    ((hv.comp hp).inner continuous_const).continuousOn t.property
  simpa only [pt, projIcc_of_mem hb.le t.property] using eq

private lemma path_bound {a b K L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (hK : 0 ≤ K)
    {p q : ℝ} (hc : L⁻¹ * a ^ 2 ≤ p) (hu : |q| ≤ L * b * b)
    {d : ℝ} (h : Real.exp (K * t) * p ≤ Real.exp (K * d) * q) (hb : 0 ≤ b) :
    a ≤ Real.sqrt (L * (Real.exp (K * d) * L)) * b := by
  have hp := (mul_nonneg (inv_pos.mpr hL).le (sq_nonneg _)).trans hc
  have h' : a ^ 2 ≤ L * (Real.exp (K * d) * L) * b ^ 2 := by
    calc
      _ = L * (L⁻¹ * a ^ 2) := (mul_inv_cancel_left₀ hL.ne' _).symm
      _ ≤ L * (Real.exp (K * t) * p) := mul_le_mul_of_nonneg_left
        (hc.trans (le_mul_of_one_le_left hp (Real.one_le_exp_iff.mpr (mul_nonneg hK ht)))) hL.le
      _ ≤ L * (Real.exp (K * d) * (L * b * b)) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans hu) (Real.exp_pos _).le)) hL.le
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact h'

private lemma sharp_mass_rate (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C B κ : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ κ * (g t).inner x v v)
    (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ κ) :
    let j := TensorH1ComplToTensorL2 q 1 0
    let A := vectorMetricFamilyAdjoint q g hb hA hR hSc
    let R := vectorL2FamilyMassRate q g hb hR hSc
    let J := vectorL2FamilyMass q g hb
    ∀ t x, 0 ≤ κ * J t (j x) (j x) + (2 * A t x x - R t (j x) (j x)) := by
  intro j A R J t x
  let F := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
  let L := vectorL2MetricEquiv q (g t) (hb t t.property)
  let v := TensorH1ComplToTensorL2 (g t) 1 0 (F x)
  have he : v = L (j x) := DFunLike.congr_fun
    (vectorH1MetricEquiv_toL2 q (g t) (hb t t.property) (hA t t.property)) x
  have hj : J t (j x) (j x) = ‖v‖ ^ 2 := by
    change ⟪L (j x), L (j x)⟫_ℝ = _
    rw [← he, real_inner_self_eq_norm_sq]
  have hr : R t (j x) (j x) = 2 * vectorL2RicciForm (g t) (hR t t.property) v v +
      vectorL2ScalarForm (g t) (hSc t t.property) v v := by
    rw [he]
    simp [R, vectorL2FamilyMassRate, L, two_smul, two_mul]
  have ha : A t x x = ‖F x‖ ^ 2 - ‖v‖ ^ 2 + vectorL2RicciForm (g t) (hR t t.property) v v +
      vectorL2ScalarForm (g t) (hSc t t.property) v v := by
    change vectorH1AdjointForm (g t) (hR t t.property) (hSc t t.property) (F x) (F x) = _
    rw [vectorH1AdjointForm_apply, (vectorH1Energy_self _ _).2]
  rw [hj, ha, hr]
  have he : 0 ≤ ‖F x‖ ^ 2 - ‖v‖ ^ 2 := by
    rw [← (vectorH1Energy_self (g t) (F x)).2]
    exact (vectorH1Energy_self (g t) (F x)).1
  have hl := (abs_le.mp (vectorL2ScalarForm_bound (g t) (hSc t t.property) v v)).1
  nlinarith only [he, hl]

open private strong_path from RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpPath

private lemma forward_control (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T) :
    let q := S.family.metric c
    let g := fun r => S.family.metric (c - r)
    let hb := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
      F.metricBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
    let J := vectorL2FamilyMass q g hb
    let e : Icc (0 : ℝ) b := ⟨b, hb0.le, le_rfl⟩
    let w := fun t : Icc (0 : ℝ) b => Real.exp (F.curvatureConstant * (t : ℝ))
    ∃ N : ℝ, 0 ≤ N ∧ ∀ u, nativeForwardSharpTrace S hT F hb0 hbT u →
      Continuous u ∧ Monotone (fun t => w t * J t (u t) (u t)) ∧
      ∀ t, ‖u t‖ ≤ N * ‖u e‖ := by
  intro q g hb J e w
  let hA := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.connectionBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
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
  let K := F.curvatureConstant
  refine ⟨Real.sqrt (L * (Real.exp (K * b) * L)), Real.sqrt_nonneg _, ?_⟩
  intro u hu
  obtain ⟨hwu, V, p, hua, hp, hd⟩ := hu
  obtain ⟨_, _, E, hAc, hEc, hEa, hEd, _, _, hUnique⟩ :=
    exists_weak_moving_mass_energy hb0 j J R hJ hRc (zero_le_one.trans hL)
      hRb hsym hv.2.1 V p hp
  obtain ⟨v, hv, hva, _⟩ := strong_path hb0 j (denseRange_vectorH1ToL2 q)
    J hJ hsym hL' hco V p hp (zero_le_one.trans hLJ) hLip E hEc hEa
  have huc : Continuous u := (weak_eq hb0 u v hwu hv (hua.trans hva.symm)).symm ▸ hv
  have hrate := sharp_mass_rate q g hb hA hR hSc
  have hm := weighted_mono (K := K) hb0 E _ hAc hEd (by
    filter_upwards [hd, hEa] with r h he
    rw [he, h]
    exact hrate (pt r) (V r))
  have hJc : Continuous (fun r => J (pt r) (u (pt r)) (u (pt r))) := by
    have hpt : Continuous pt := continuous_projIcc
    fun_prop
  have hE (t : Icc (0 : ℝ) b) : E t = J t (u t) (u t) := by
    have h := hUnique _ hJc.continuousOn (by
      filter_upwards [hua] with r hu
      rw [hu]) t.property
    simpa only [pt, projIcc_of_mem hb0.le t.property] using h.symm
  have hm' : Monotone (fun t => w t * J t (u t) (u t)) := by
    intro r t hrt
    simpa only [hE] using hm hrt
  refine ⟨huc, hm', ?_⟩
  intro t
  exact path_bound (zero_lt_one.trans_le hL) t.property.1 hK (hco t (u t))
    (hbd e (u e) (u e)).1 (hm' (show t ≤ e from t.property.2)) (norm_nonneg _)

private lemma sharp_linear (S : SolutionOn (I := I) (M := M) D)
    {c T : ℝ} (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT)
    {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T)
    (u v : Icc (0 : ℝ) b → TensorL2 1 0 (S.family.metric c))
    (hu : nativeForwardSharpTrace S hT F hb0 hbT u)
    (hv : nativeForwardSharpTrace S hT F hb0 hbT v) (d : ℝ) :
    nativeForwardSharpTrace S hT F hb0 hbT (u + d • v) := by
  obtain ⟨huc, U, p, hu, hp, hdp⟩ := hu
  obtain ⟨hvc, V, q, hv, hq, hdq⟩ := hv
  refine ⟨?_, U + d • V, p + d • q, ?_, ?_, ?_⟩
  · intro z
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
    exact (huc z).add (continuous_const.mul (hvc z))
  · filter_upwards [hu, hv, Lp.coeFn_add U (d • V), Lp.coeFn_smul d V]
      with r hur hvr hsum hsmul
    simp only [hsum, Pi.add_apply, hsmul, Pi.smul_apply, map_add, map_smul, hur, hvr]
  · filter_upwards [hp, hq, Lp.coeFn_add U (d • V), Lp.coeFn_smul d V,
      ae_restrict_mem measurableSet_Icc] with r hpr hqr hsum hsmul hr
    rw [timeH1.toFun_add _ _ hr, timeH1.toFun_smul _ _ hr, hpr, hqr, hsum,
      Pi.add_apply, hsmul, Pi.smul_apply]
    ext x
    simp only [ContinuousLinearMap.comp_apply, map_add, map_smul,
      add_apply, smul_apply]
  · rw [timeH1.deriv_add, timeH1.deriv_smul]
    filter_upwards [hdp, hdq, Lp.coeFn_add U (d • V), Lp.coeFn_smul d V,
      Lp.coeFn_add p.deriv (d • q.deriv), Lp.coeFn_smul d q.deriv]
      with r hpr hqr hsum hsmul hds hdm
    rw [hds, Pi.add_apply, hdm, Pi.smul_apply, hpr, hqr, hsum, Pi.add_apply,
      hsmul, Pi.smul_apply, map_add, map_smul]

open private shorten_L2 shorten_trace from
  RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpDuality

private lemma sharp_shorten (S : SolutionOn (I := I) (M := M) D)
    {c T : ℝ} (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT)
    {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T)
    (u : Icc (0 : ℝ) b → TensorL2 1 0 (S.family.metric c))
    (hu : nativeForwardSharpTrace S hT F hb0 hbT u) {a : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    nativeForwardSharpTrace S hT F ha (hab.trans hbT)
      (fun r => u ⟨r, r.property.1, r.property.2.trans hab⟩) := by
  obtain ⟨hc, V, p, he, hp, hd⟩ := hu
  have hle : timeMeasure a ≤ timeMeasure b :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hab) le_rfl
  obtain ⟨U, hU⟩ := shorten_L2 hab V
  obtain ⟨w, hw, hwd⟩ := shorten_trace hab p
  refine ⟨?_, U, w, ?_, ?_, ?_⟩
  · intro z
    exact (hc z).comp (continuous_subtype_val.subtype_mk
      (fun r => ⟨r.property.1, r.property.2.trans hab⟩))
  · filter_upwards [ae_mono hle he, hU, ae_restrict_mem measurableSet_Icc]
      with t he' hu ht
    rw [projIcc_of_mem hb0.le (Icc_subset_Icc le_rfl hab ht)] at he'
    rw [hu, projIcc_of_mem ha.le ht]
    exact he'
  · filter_upwards [ae_mono hle hp, hU, ae_restrict_mem measurableSet_Icc]
      with t hp' hu ht
    rw [projIcc_of_mem hb0.le (Icc_subset_Icc le_rfl hab ht)] at hp'
    rw [hw t ht, hu, projIcc_of_mem ha.le ht]
    exact hp'
  · filter_upwards [ae_mono hle hd, hU, hwd, ae_restrict_mem measurableSet_Icc]
      with t hd' hu hw' ht
    rw [projIcc_of_mem hb0.le (Icc_subset_Icc le_rfl hab ht)] at hd'
    rw [hw', hu, projIcc_of_mem ha.le ht]
    exact hd'

private lemma one_path_operator {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {b : ℝ} (e : Icc (0 : ℝ) b) (P : (Icc (0 : ℝ) b → L) → Prop)
    (hex : ∀ f, ∃ u, Continuous u ∧ P u ∧ u e = f)
    (hlin : ∀ u v, P u → P v → ∀ d : ℝ, P (u + d • v))
    {N : ℝ} (hN : 0 ≤ N) (hbd : ∀ u, P u → ∀ t, ‖u t‖ ≤ N * ‖u e‖) :
    ∃ H : L →L[ℝ] C(Icc (0 : ℝ) b, L), (∀ f, P (H f) ∧ H f e = f) ∧
      ∀ u, P u → u = ⇑(H (u e)) := by
  have hz (u) (hu : P u) (he : u e = 0) : u = 0 := by
    funext t
    have h := hbd u hu t
    rw [he, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have huniq (u v) (hu : P u) (hv : P v) (h : u e = v e) : u = v := by
    have hdiff : P (u - v) := by
      simpa only [neg_one_smul, sub_eq_add_neg] using hlin u v hu hv (-1)
    exact sub_eq_zero.mp (hz _ hdiff (sub_eq_zero.mpr h))
  choose U hU hp he using hex
  have h0 := hz _ (hp 0) (he 0)
  let A : L →ₗ[ℝ] C(Icc (0 : ℝ) b, L) := {
    toFun := fun f => ⟨U f, hU f⟩
    map_add' := by
      intro f g
      apply ContinuousMap.coe_injective
      change U (f + g) = U f + U g
      apply huniq _ _ (hp _)
      · simpa only [one_smul] using hlin _ _ (hp f) (hp g) 1
      · simp only [Pi.add_apply, he]
    map_smul' := by
      intro d f
      apply ContinuousMap.coe_injective
      change U (d • f) = d • U f
      apply huniq _ _ (hp _)
      · simpa only [h0, zero_add] using hlin _ _ (hp 0) (hp f) d
      · simp only [Pi.smul_apply, he] }
  have hA (f) : ‖A f‖ ≤ N * ‖f‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hN (norm_nonneg f))).mpr
    intro t
    change ‖U f t‖ ≤ N * ‖f‖
    simpa only [he] using hbd _ (hp f) t
  exact ⟨A.mkContinuous N hA, fun f => ⟨hp f, he f⟩,
    fun u hu => huniq _ _ hu (hp _) (he _).symm⟩

/-- Forward sharp evolution from any earlier datum, with weak uniqueness and restart. -/
theorem native_forward_sharp_evolution (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) : nativeForwardSharpEvolutionContract S hT F := by
  unfold nativeForwardSharpEvolutionContract
  intro q L
  have hsol (b : ℝ) (hb0 : 0 < b) (hbT : b ≤ T) :
      let e : Icc (0 : ℝ) b := ⟨b, hb0.le, le_rfl⟩
      let P := nativeForwardSharpTrace S hT F hb0 hbT
      ∃ H : L →L[ℝ] C(Icc (0 : ℝ) b, L), (∀ f, P (H f) ∧ H f e = f) ∧
        ∀ u, P u → u = ⇑(H (u e)) := by
    intro e P
    obtain ⟨N, hN, hbd⟩ := forward_control S hS hT hreg F hb0 hbT
    exact one_path_operator e P (native_forward_sharp_path S hS hT hreg F ℝ hb0 hbT).1
      (sharp_linear S hT F hb0 hbT) hN (fun u hu => (hbd u hu).2.2)
  choose P hP hu using hsol
  refine ⟨P, ?_⟩
  intro b hb0 hbT g hb J e w H
  refine ⟨hP b hb0 hbT, ?_, ?_⟩
  · intro u h
    obtain ⟨_, _, hbd⟩ := forward_control S hS hT hreg F hb0 hbT
    exact ⟨hu b hb0 hbT u h, (hbd u h).2.1⟩
  · intro a ha hab f r
    have h := sharp_shorten S hT F hb0 hbT (H f) (hP b hb0 hbT f).1 ha hab
    exact (congrFun (hu a ha (hab.trans hbT) _ h) r).symm

end DifferentialGeometry.PDE.RicciFlow
end
