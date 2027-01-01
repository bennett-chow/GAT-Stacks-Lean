/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarContinuousEnergy
import RicciFlow.Geometry.Flow.RicciFlow.NativeTimeAction

/-! # Chronological heat and its squared mass at every clock -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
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
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The forward mass-dual equation on the minimal scalar Sobolev space. -/
def nativeForwardHeatPath {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) : Prop :=
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let pt := projIcc 0 T hT.le
  let μ := fun t => riemannianVolumeMeasure I M (g (pt t))
  let e := scalarMetricFamilyEnergy q g hb
  let j := scalarH1ToL2 q
  (∀ b, Continuous (fun t => ⟪u t, b⟫_ℝ)) ∧
  (fun t => u (pt t)) =ᵐ[timeMeasure T] (fun t => j (V t)) ∧
  ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
    (∀ t ∈ Icc (0 : ℝ) T, ∀ b, p.toFun t b = ∫ x, u (pt t) x * j b x ∂μ t) ∧
    (∀ᵐ t ∂timeMeasure T, ∀ b, p.deriv t b = -e (pt t) (V t) b -
      ∫ x, metricScalarAt (g (pt t)) x * j (V t) x * j b x ∂μ t)

/-- Physical squared norm, Dirichlet energy and curvature in the forward clock. -/
def nativeForwardBalance {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) : Prop :=
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let pt := projIcc 0 T hT.le
  let μ := fun t => riemannianVolumeMeasure I M (g (pt t))
  let e := scalarMetricFamilyEnergy q g hb
  let Y := fun t => ∫ x, u (pt t) x ^ 2 ∂μ t
  let G := fun t => e (pt t) (V t) (V t)
  let U := fun t => ∫ x, metricScalarAt (g (pt t)) x * u (pt t) x ^ 2 ∂μ t
  let X := fun t => 2 * G t + U t
  Continuous u ∧ Continuous Y ∧ Continuous U ∧ Integrable G (timeMeasure T) ∧
    nativeInteriorDissipation 0 T Y X ∧
    ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, Y a - Y b = ∫ r in a..b, X r

/-- Every such weakly continuous forward solution satisfies the same energy identity. -/
def nativeForwardDissipationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (V u),
      nativeForwardHeatPath S hT F V u → nativeForwardBalance S hT F V u

private lemma physical_balance {T : ℝ} (Y G U Y₀ Q Y₁ : ℝ → ℝ)
    (hy : Continuous Y) (hu : Continuous U)
    (hi : Integrable Q (timeMeasure T))
    (ha : Y₀ =ᵐ[timeMeasure T] Y)
    (hq : Q =ᵐ[timeMeasure T] fun t => -(2 * G t + U t))
    (he : EqOn Y₁ Y (Icc 0 T))
    (hf : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, Y₁ b - Y₁ a = ∫ r in a..b, Q r)
    (htest : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
      (∫ t, deriv η t * Y₀ t + η t * Q t ∂timeMeasure T) = η T * Y₁ T - η 0 * Y₁ 0) :
    Integrable G (timeMeasure T) ∧ nativeInteriorDissipation 0 T Y (fun t => 2 * G t + U t) ∧
      ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, Y a - Y b = ∫ r in a..b, 2 * G r + U r := by
  let X := fun t => 2 * G t + U t
  have hx : Integrable X (timeMeasure T) := hi.neg.congr (by
    filter_upwards [hq] with t ht
    exact (congrArg Neg.neg ht).trans (neg_neg _))
  have hu' : Integrable U (timeMeasure T) := hu.integrableOn_Icc
  refine ⟨((hx.sub hu').div_const 2).congr ?_, ?_, ?_⟩
  · exact ae_of_all _ fun t => by simp only [Pi.sub_apply, X]; ring
  · intro η hη _ hs
    have h₁ : ContDiff ℝ 1 η := hη.of_le (by simp)
    have h0 : η 0 = 0 := by
      by_contra hn
      exact (lt_irrefl (0 : ℝ)) (hs (subset_tsupport η hn)).1
    have hT : η T = 0 := by
      by_contra hn
      exact (lt_irrefl T) (hs (subset_tsupport η hn)).2
    have h := htest η h₁
    have hq' : (fun t => deriv η t * Y₀ t + η t * Q t) =ᵐ[timeMeasure T]
        (fun t => deriv η t * Y t - η t * X t) := by
      filter_upwards [ha, hq] with t ht hqt
      rw [ht, hqt, mul_neg, sub_eq_add_neg]
    have hd : Integrable (fun t => deriv η t * Y t) (timeMeasure T) :=
      ((h₁.continuous_deriv le_rfl).mul hy).integrableOn_Icc
    have hm : Integrable (fun t => η t * X t) (timeMeasure T) := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hη.continuous.continuousOn (s := Icc (0 : ℝ) T))
      exact hx.bdd_mul hη.continuous.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono hB)
    rw [h0, hT, zero_mul, zero_mul, sub_zero, integral_congr_ae hq',
      integral_sub hd hm] at h
    rw [restrict_Ioo_eq_restrict_Icc]
    exact (sub_eq_zero.mp h).symm
  · intro a ha' b hb'
    have h := hf a ha' b hb'
    have hsub : uIoc a b ⊆ Icc 0 T := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha' hb')
    rw [he hb', he ha', intervalIntegral.integral_congr_ae_restrict
      (ae_mono (Measure.restrict_mono hsub le_rfl) hq), intervalIntegral.integral_neg] at h
    exact (neg_sub (Y b) (Y a)).symm.trans ((congrArg Neg.neg h).trans (neg_neg _))

open private weak_strong_mass_continuous from
  RicciFlow.Geometry.Flow.RicciFlow.NativeHeatDuality in
private lemma forward_energy {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {T : ℝ} (hT : 0 < T) (i : X →L[ℝ] L) (hi : DenseRange i)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (hR : Continuous (fun p : Icc (0 : ℝ) T × (L × L) => R p.1 p.2.1 p.2.2))
    {B C : ℝ} (hB : 0 ≤ B) (hRb : ∀ t, ‖R t‖ ≤ B)
    (hLip : ∀ s t : Icc (0 : ℝ) T, ‖J t - J s‖ ≤ B * |(t : ℝ) - s|)
    (hC : 0 < C) (hco : ∀ t z, C * ‖z‖ ^ 2 ≤ J t z z)
    (hsym : ∀ t x y, J t x y = J t y x)
    (hd : ∀ (x y : L) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      HasDerivWithinAt (fun r => J (projIcc 0 T hT.le r) x y)
        (R ⟨t, ht⟩ x y) (Icc 0 T) t)
    (V : timeL2 X T) (u : Icc (0 : ℝ) T → L) (p : timeH1 (X →L[ℝ] ℝ) T)
    (Y G U : ℝ → ℝ) (huc : ∀ b, Continuous (fun t => ⟪u t, b⟫_ℝ)) :
    let pt := projIcc 0 T hT.le
    (∀ t, Y t = J (pt t) (u (pt t)) (u (pt t))) →
    (∀ t, U t = -R (pt t) (u (pt t)) (u (pt t))) →
    (fun t => u (pt t)) =ᵐ[timeMeasure T] (fun t => i (V t)) →
    (∀ t z, J t (u t) (i z) = p.toFun t z) →
    (∀ᵐ t ∂timeMeasure T, p.deriv t (V t) = -G t - U t) →
    Continuous u ∧ Continuous Y ∧ Continuous U ∧ Integrable G (timeMeasure T) ∧
      nativeInteriorDissipation 0 T Y (fun t => 2 * G t + U t) ∧
      ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, Y a - Y b = ∫ t in a..b, 2 * G t + U t := by
  intro pt hy hu hua hp hpd
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨B, hB⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hr (a b : L) : Continuous (fun t => R t a b) :=
    hR.comp (continuous_id.prodMk (continuous_const (y := (a, b))))
  have hmass : p.toFun =ᵐ[timeMeasure T] fun t => (J (pt t) (i (V t))).comp i := by
    filter_upwards [hua, ae_restrict_mem (μ := volume) measurableSet_Icc] with t h ht
    ext z
    rw [← h, ContinuousLinearMap.comp_apply, hp]
    simp only [pt, projIcc_of_mem hT.le ht]
  obtain ⟨_, hIQ, E₁, _, hEC, hEA, _, hFTC, hTest, _⟩ :=
    exists_weak_moving_mass_energy hT i J R hJ hr hB hRb hsym hd V p hmass
  have hv (b : L) : Continuous (fun t => J t (u t) b) :=
    weak_strong_mass_continuous J hJ hsym u huc (fun _ => b) continuous_const
  obtain ⟨heq, hc⟩ := moving_mass_energy_eq_and_continuous hT i hi J hJ hsym hC hco hB
    hLip V p hmass E₁ hEC hEA u hp hv
  have hyc : Continuous Y :=
    (((hJ.clm_apply hc).clm_apply hc).comp continuous_projIcc).congr (fun t => (hy t).symm)
  have hur : Continuous U :=
    ((hR.comp (continuous_id.prodMk (hc.prodMk hc))).neg.comp continuous_projIcc).congr
      (fun t => (hu t).symm)
  refine ⟨hc, hyc, hur, physical_balance Y G U _ _ E₁ hyc hur hIQ ?_ ?_ ?_ hFTC
    (fun η hη => (hTest η hη).2)⟩
  · filter_upwards [hua] with t ht
    rw [hy, ht]
  · filter_upwards [hua, hpd] with t ht hpt
    rw [hpt, hu, ht]
    ring
  · intro t ht
    rw [hy]
    simpa only [pt, projIcc_of_mem hT.le ht] using heq ⟨t, ht⟩

private lemma chronological_variation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - T + t)
    let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
      F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
    let pt := projIcc 0 T hT.le
    let L := Lp ℝ 2 (riemannianVolumeMeasure I M q)
    let K := Icc (0 : ℝ) T
    let J := scalarL2MetricFamilyMass q g hb
    ∃ (R : K → L →L[ℝ] L →L[ℝ] ℝ) (B : ℝ), 0 ≤ B ∧
      (∀ t f b, R t f b = -(∫ x, metricScalarAt (g t) x * (f x * b x)
        ∂riemannianVolumeMeasure I M (g t))) ∧
      Continuous (fun p : K × (L × L) => R p.1 p.2.1 p.2.2) ∧
      (∀ t, ‖R t‖ ≤ B) ∧ (∀ s t : K, ‖J t - J s‖ ≤ B * |(t : ℝ) - s|) ∧
      ∀ (x y : L) (t : ℝ) (ht : t ∈ K),
        HasDerivWithinAt (fun r => J (pt r) x y) (R ⟨t, ht⟩ x y) K t := by
  intro q g hb pt L K J
  let gr := fun t => S.family.metric (c - t)
  let hbr := fun t (ht : t ∈ K) =>
    F.metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  let Jr := scalarL2MetricFamilyMass q gr hbr
  have hreg (t) (ht : t ∈ K) : c - t ∈ D.regular :=
    hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  have hSc (t) (ht : t ∈ K) :=
    F.scalarBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  obtain ⟨R, hRval, _, hRc, _, hderiv, B, hB, hbd, hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT
      (zero_le_one.trans F.curvatureConstant_ge_one) hreg hbr hSc
  have hr : MapsTo (fun t => T - t) K K :=
    fun t ht => ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  let ρ : K → K := fun t => ⟨T - t, hr t.property⟩
  have hρ : Continuous ρ := (continuous_const.sub continuous_subtype_val).subtype_mk _
  have he (t : K) : gr (ρ t) = g t := by
    change S.family.metric (c - (T - t)) = S.family.metric (c - T + t)
    congr 1
    ring
  have hj (t : K) : J t = Jr (ρ t) := by
    ext x y
    rw [(scalarL2MetricFamilyMass_pair q g hb t x y).2,
      (scalarL2MetricFamilyMass_pair q gr hbr (ρ t) x y).2, he]
  refine ⟨fun t => -R (ρ t), B, zero_le_one.trans hB, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x y
    rw [neg_apply, neg_apply, (hRval (ρ t) x y).2]
    change -(∫ z, metricScalarAt (gr (ρ t)) z * (x z * y z)
      ∂riemannianVolumeMeasure I M (gr (ρ t))) = _
    rw [he]
  · exact (hRc.comp ((hρ.comp continuous_fst).prodMk continuous_snd)).neg
  · intro t
    rw [norm_neg]
    exact ContinuousLinearMap.opNorm_le_bound₂ _ (zero_le_one.trans hB)
      (fun x y => (hbd (ρ t) x y).2.1)
  · intro s t
    rw [hj, hj s]
    have hh := hLip (ρ s) (ρ t)
    rwa [show (ρ t).val - (ρ s).val = -((t : ℝ) - s) by dsimp only [ρ]; ring, abs_neg] at hh
  · intro x y t ht
    have hd : HasDerivWithinAt (fun r => T - r) (-1) K t :=
      (hasDerivAt_id' t).const_sub T |>.hasDerivWithinAt
    have h := (hderiv x y (T - t) (hr ht)).comp t hd hr
    have eq (r : ℝ) (h : r ∈ K) : J (pt r) x y = Jr (pt (T - r)) x y := by
      rw [hj]
      simp only [pt, projIcc_of_mem hT.le h, projIcc_of_mem hT.le (hr h)]
      rfl
    rw [mul_neg_one] at h
    exact h.congr eq (eq t ht)

open private scalar_mass_coercivity from
  RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarContinuousEnergy in
/-- The original chronological heat trajectory has strong traces and satisfies
the physical squared mass formula on every subinterval of the closed slab. -/
theorem native_forward_dissipation {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardDissipationContract S := by
  intro hS c T hT hKD F V u h
  unfold nativeForwardBalance
  intro q g hb pt μ e Y G U X
  let j := scalarH1ToL2 q
  let J := scalarL2MetricFamilyMass q g hb
  obtain ⟨hu, hv, p, hp, hd⟩ := h
  obtain ⟨R, B, hB, hR, hRc, hRb, hLip, hder⟩ := chronological_variation S hS hT hKD F
  have hC : 0 < F.metricConstant := zero_lt_one.trans_le F.metricConstant_ge_one
  have hsym (t : Icc (0 : ℝ) T) (x y : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      J t x y = J t y x := by
    rw [(scalarL2MetricFamilyMass_pair q g hb t x y).2,
      (scalarL2MetricFamilyMass_pair q g hb t y x).2]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  refine forward_energy hT j (scalarH1ToL2_denseRange q) J R hRc hB hRb hLip
    (inv_pos.2 (Real.sqrt_pos.2 (pow_pos hC _))) (scalar_mass_coercivity q g hb)
    hsym hder V u p Y G U hu ?_ ?_ hv ?_ ?_
  · intro t
    rw [(scalarL2MetricFamilyMass_pair q g hb _ _ _).2]
    simp only [Y, μ, sq]
    rfl
  · intro t
    rw [hR, neg_neg]
    simp only [U, μ, sq]
    rfl
  · intro t b
    rw [(scalarL2MetricFamilyMass_pair q g hb _ _ _).2, hp t t.property]
    simp only [projIcc_of_mem hT.le t.property]
    rfl
  · filter_upwards [hv, hd] with t ht hpt
    rw [hpt]
    dsimp only [U]
    rw [ht]
    simp only [G, μ, sq, mul_assoc]
    rfl

end DifferentialGeometry.PDE.RicciFlow
end
