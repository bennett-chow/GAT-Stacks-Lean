/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardMassTrace
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual

/-! # Native chronological-forward and conjugate-backward heat duality -/
noncomputable section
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

/-- One actual forward heat family, with its full mass trace, pairs constantly
with every selected backward conjugate solution in the original moving volume. -/
def nativeHeatDualityContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT) : Prop :=
  let g₀ := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t)
      ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
  let X := TensorH1Compl g₀ 0 0
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let j := scalarH1ToL2 g₀
  let J := scalarL2MetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A : ℝ, 1 ≤ A ∧ ∀ f₀ : L,
    ∃ (V : timeL2 X T) (u : Icc (0 : ℝ) T → L) (p : timeH1 (X →L[ℝ] ℝ) T),
      (‖V‖ ^ 2 ≤ A * ‖f₀‖ ^ 2 ∧
      (∀ b : L, Continuous (fun t => ⟪u t, b⟫_ℝ)) ∧
      u ⟨0, le_rfl, hT.le⟩ = f₀ ∧
      (fun t => u (pt t)) =ᵐ[ν] (fun t => j (V t)) ∧
      Tendsto u (𝓝 ⟨0, le_rfl, hT.le⟩) (𝓝 f₀) ∧
      Tendsto (fun t => u (pt t)) (𝓝[Icc (0 : ℝ) T] 0) (𝓝 f₀) ∧
      p.initial = (J ⟨0, le_rfl, hT.le⟩ f₀).comp j ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ b : X,
        Integrable (fun x => u (pt t) x * j b x)
          (riemannianVolumeMeasure I M (g (pt t))) ∧
        p.toFun t b = ∫ x, u (pt t) x * j b x
          ∂riemannianVolumeMeasure I M (g (pt t))) ∧
      (∀ᵐ t ∂ν, ∀ b : X,
        Integrable (fun x => metricScalarAt (g (pt t)) x * j (V t) x * j b x)
          (riemannianVolumeMeasure I M (g (pt t))) ∧
        p.deriv t b = -e (pt t) (V t) b -
          ∫ x, metricScalarAt (g (pt t)) x * j (V t) x * j b x
            ∂riemannianVolumeMeasure I M (g (pt t)))) ∧
      ∀ h : L,
        (∀ r ∈ Icc (0 : ℝ) T,
          Integrable (fun x => u (pt (T - r)) x * F.scalarL2 h (pt r) x)
            (riemannianVolumeMeasure I M (S.family.metric (c - r))) ∧
          (∫ x, u (pt (T - r)) x * F.scalarL2 h (pt r) x
            ∂riemannianVolumeMeasure I M (S.family.metric (c - r))) =
          ∫ x, f₀ x * F.scalarL2 h ⟨T, hT.le, le_rfl⟩ x
            ∂riemannianVolumeMeasure I M (S.family.metric (c - T))) ∧
        (∫ x, u ⟨T, hT.le, le_rfl⟩ x * h x
          ∂riemannianVolumeMeasure I M (S.family.metric c)) =
          ∫ x, f₀ x * F.scalarL2 h ⟨T, hT.le, le_rfl⟩ x
            ∂riemannianVolumeMeasure I M (S.family.metric (c - T))

open private reverse_memLp from
  RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassContinuousEnergy in
private lemma reverse_dual_trace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} (hT : 0 < T) (p : timeH1 Y T) :
    ∃ q : timeH1 Y T,
      (∀ t ∈ Icc (0 : ℝ) T, q.toFun t = p.toFun (T - t)) ∧
      (fun t => q.deriv t) =ᵐ[timeMeasure T] (fun t => -p.deriv (T - t)) := by
  let hf := (reverse_memLp (le_rfl : T ≤ T) p.deriv).neg
  let f : timeL2 Y T := hf.toLp (fun t => -p.deriv (T - t))
  let q := timeH1.mk (p.toFun T) f
  refine ⟨q, ?_, hf.coeFn_toLp⟩
  intro t ht
  have he : (fun r => f r) =ᵐ[timeMeasure T] (fun r => -p.deriv (T - r)) := hf.coeFn_toLp
  have hsub : uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ ht)
  have hi : (∫ r in (0 : ℝ)..t, f r) = ∫ r in (0 : ℝ)..t, -p.deriv (T - r) :=
    intervalIntegral.integral_congr_ae_restrict (ae_mono (Measure.restrict_mono hsub le_rfl) he)
  change p.toFun T + (∫ r in (0 : ℝ)..t, f r) = _
  rw [hi, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left]
  simp only [sub_zero]
  have hst : T - t ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  rw [← p.toFun_sub_toFun hst ⟨hT.le, le_rfl⟩]
  abel

open private weak_pair_on_compact from
  RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual in
private lemma weak_strong_mass_continuous {P Y : Type*}
    [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (J : P → Y →L[ℝ] Y →L[ℝ] ℝ) (hJ : Continuous J)
    (hsym : ∀ t a b, J t a b = J t b a)
    (u : P → Y) (hu : ∀ b, Continuous (fun t => ⟪u t, b⟫_ℝ))
    (v : P → Y) (hv : Continuous v) : Continuous (fun t => J t (u t) (v t)) := by
  let w : P → Y := fun t => (InnerProductSpace.toDual ℝ Y).symm (J t (v t))
  have hw : Continuous w :=
    (InnerProductSpace.toDual ℝ Y).symm.continuous.comp (hJ.clm_apply hv)
  refine (weak_pair_on_compact u hu w hw).congr ?_
  intro t
  rw [real_inner_comm]
  exact (InnerProductSpace.toDual_symm_apply).trans (hsym t (v t) (u t))

private lemma energy_transport_congr (g₀ g₁ g₂ : SmoothRiemannianMetric I M)
    {C : ℝ} (hb₁ : MetricUniformEquivalentOn (univ : Set M) g₀ g₁ C)
    (hb₂ : MetricUniformEquivalentOn (univ : Set M) g₀ g₂ C) (he : g₁ = g₂) :
    (scalarMinimalEnergy g₁).bilinearComp
      (scalarH1MetricEquiv g₀ g₁ hb₁).toContinuousLinearMap
      (scalarH1MetricEquiv g₀ g₁ hb₁).toContinuousLinearMap =
    (scalarMinimalEnergy g₂).bilinearComp
      (scalarH1MetricEquiv g₀ g₂ hb₂).toContinuousLinearMap
      (scalarH1MetricEquiv g₀ g₂ hb₂).toContinuousLinearMap := by
  subst g₂
  rfl

open private reverse_memLp reverse_ae from
  RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassContinuousEnergy in
open private native_scalar_initial from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily in
/-- Actual forward heat and the selected backward conjugate heat satisfy the
physical adjoint pairing at all regular-slab clocks, including both endpoints. -/
theorem native_heat_duality
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) :
    nativeHeatDualityContract S hT F := by
  classical
  unfold nativeHeatDualityContract
  intro g₀ g hb L X ν pt j J e
  obtain ⟨A, hA, hf⟩ := native_forward_mass_trace S hS hT hKD F
  refine ⟨A, hA, ?_⟩
  intro f₀
  obtain ⟨V, u, p, hV, huc, hu0, hua, htrace, htrace', hpi, hpval, hpd⟩ := hf f₀
  refine ⟨V, u, p, ⟨hV, huc, hu0, hua, htrace, htrace', hpi, hpval, hpd⟩, ?_⟩
  intro h
  let K := Icc (0 : ℝ) T
  let gr := fun t => S.family.metric (c - t)
  let hbr := fun t (ht : t ∈ K) =>
    F.metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  let Jr := scalarL2MetricFamilyMass g₀ gr hbr
  let er := scalarMetricFamilyEnergy g₀ gr hbr
  let ρ : K → K := fun t => ⟨T - t, sub_nonneg.mpr t.property.2, sub_le_self T t.property.1⟩
  have hρc : Continuous ρ := (continuous_const.sub continuous_subtype_val).subtype_mk _
  have hr (t : ℝ) (ht : t ∈ K) : T - t ∈ K :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hρpt (t : ℝ) (ht : t ∈ K) : ρ (pt t) = pt (T - t) := by
    simp only [ρ, pt, projIcc_of_mem hT.le ht, projIcc_of_mem hT.le (hr t ht)]
  have hclock (t : ℝ) (ht : t ∈ K) : g (pt (T - t)) = gr (pt t) := by
    simp only [g, gr, pt, projIcc_of_mem hT.le ht, projIcc_of_mem hT.le (hr t ht)]
    congr 1
    ring
  have henergy (t : ℝ) (ht : t ∈ K) : e (pt (T - t)) = er (pt t) := by
    exact energy_transport_congr g₀ _ _ _ _ (hclock t ht)
  let hVR := reverse_memLp (le_rfl : T ≤ T) V
  let VR : timeL2 X T := hVR.toLp (fun t => V (T - t))
  obtain ⟨pR, hpRval, hpRd⟩ := reverse_dual_trace hT p
  let U := F.scalarH1 h
  let v := F.scalarL2 h
  obtain ⟨q, hq, hqd, _hqi, hva, _hqval⟩ := F.scalarWeak h
  have hreg (t) (ht : t ∈ Icc (0 : ℝ) T) : c - t ∈ D.regular :=
    hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  have hSc (t) (ht : t ∈ Icc (0 : ℝ) T) :=
    F.scalarBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  obtain ⟨R, hRval, hsame, hRc, _hftc, hderiv, B, hB, hbd, hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT
      (zero_le_one.trans F.curvatureConstant_ge_one) hreg hbr hSc
  have hJr : Continuous Jr := by
    have hl : LipschitzWith ⟨B, zero_le_one.trans hB⟩ Jr := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hRcont (a b : L) : Continuous (fun t => R t a b) :=
    hRc.comp ((continuous_id : Continuous (fun t : K => t)).prodMk
      (continuous_const (y := (a, b))))
  have hRb (t : K) : ‖R t‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (zero_le_one.trans hB)
    intro a b
    exact (hbd t a b).2.1
  have hsym (t : K) (a b : L) : Jr t a b = Jr t b a := by
    rw [(scalarL2MetricFamilyMass_pair g₀ gr hbr t a b).2,
      (scalarL2MetricFamilyMass_pair g₀ gr hbr t b a).2]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  have hpR : pR.toFun =ᵐ[ν] fun t => (Jr (pt t) (j (VR t))).comp j := by
    filter_upwards [reverse_ae (le_rfl : T ≤ T) hua, hVR.coeFn_toLp,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t hut hvt ht
    rw [hpRval t ht]
    ext b
    rw [(hpval (T - t) (hr t ht) b).2]
    change (∫ x, u (pt (T - t)) x * j b x
      ∂riemannianVolumeMeasure I M (g (pt (T - t)))) = Jr (pt t) (j (VR t)) (j b)
    rw [hut, hclock t ht, hvt, (scalarL2MetricFamilyMass_pair g₀ gr hbr (pt t)
      (j (V (T - t))) (j b)).2]
  have hq' : q.toFun =ᵐ[ν] fun t => (Jr (pt t) (j (U t))).comp j := by
    filter_upwards [hq] with t ht
    rw [ht]
    ext b
    exact (hsame (pt t) (U t) b).symm
  obtain ⟨_hiPair, _hiRate, Bp, _hAC, hBC, hBa, _hBD, hFTC, _hTest, hUnique⟩ :=
    exists_weak_moving_mass_pairing hT j Jr R hJr hRcont (zero_le_one.trans hB)
      hRb hsym (fun t a b => (hbd t a b).2.2) hderiv VR U pR q hpR hq'
  let Pair := fun t => Jr (pt t) (u (ρ (pt t))) (v (pt t))
  have hPc : Continuous Pair :=
    (weak_strong_mass_continuous Jr hJr hsym (fun t => u (ρ t))
      (fun b => (huc b).comp hρc) v v.continuous).comp continuous_projIcc
  have hPa : Pair =ᵐ[ν] fun t => Jr (pt t) (j (VR t)) (j (U t)) := by
    filter_upwards [reverse_ae (le_rfl : T ≤ T) hua, hVR.coeFn_toLp, hva,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t hut hvt hwt ht
    dsimp only [Pair]
    rw [hρpt t ht, hut, hvt, hwt]
  have hRate : (fun t => pR.deriv t (U t) + q.deriv t (VR t) -
      R (pt t) (j (VR t)) (j (U t))) =ᵐ[ν] (fun _ => (0 : ℝ)) := by
    filter_upwards [hpRd, reverse_ae (le_rfl : T ≤ T) hpd, hqd, hVR.coeFn_toLp,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t hprt hpdt hqdt hvrt ht
    rw [hprt, neg_apply, (hpdt (U t)).2, hqdt, hvrt]
    change -(-e (pt (T - t)) (V (T - t)) (U t) -
      ∫ x, metricScalarAt (g (pt (T - t))) x * j (V (T - t)) x * j (U t) x
        ∂riemannianVolumeMeasure I M (g (pt (T - t)))) +
      -er (pt t) (U t) (V (T - t)) - R (pt t) (j (V (T - t))) (j (U t)) = 0
    rw [henergy t ht, hclock t ht, (hRval (pt t) (j (V (T - t))) (j (U t))).2]
    have hmul : (∫ x, metricScalarAt (gr (pt t)) x * j (V (T - t)) x * j (U t) x
        ∂riemannianVolumeMeasure I M (gr (pt t))) =
        ∫ x, metricScalarAt (gr (pt t)) x * (j (V (T - t)) x * j (U t) x)
          ∂riemannianVolumeMeasure I M (gr (pt t)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => mul_assoc _ _ _
    rw [hmul, (scalarMetricFamilyForms_symm g₀ gr hbr (pt t) (U t) (V (T - t))).2]
    ring
  have heq : EqOn Pair Bp K := hUnique Pair hPc.continuousOn hPa
  have hconst (r : ℝ) (hrK : r ∈ K) : Pair r = Pair T := by
    have hz := hFTC T ⟨hT.le, le_rfl⟩ r hrK
    have hi : (∫ t in T..r, pR.deriv t (U t) + q.deriv t (VR t) -
        R (pt t) (j (VR t)) (j (U t))) = 0 := by
      rw [intervalIntegral.integral_congr_ae_restrict
        (ae_mono (Measure.restrict_mono
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨hT.le, le_rfl⟩ hrK)) le_rfl) hRate)]
      simp only [intervalIntegral.integral_zero]
    rw [hi] at hz
    rw [heq hrK, heq ⟨hT.le, le_rfl⟩]
    linarith
  have hPair (r : ℝ) (hrK : r ∈ K) : Pair r =
      ∫ x, u (pt (T - r)) x * v (pt r) x
        ∂riemannianVolumeMeasure I M (S.family.metric (c - r)) := by
    dsimp only [Pair]
    rw [hρpt r hrK, (scalarL2MetricFamilyMass_pair g₀ gr hbr (pt r)
      (u (pt (T - r))) (v (pt r))).2]
    simp only [gr, pt, projIcc_of_mem hT.le hrK]
  have hPairT : Pair T = ∫ x, f₀ x * v ⟨T, hT.le, le_rfl⟩ x
      ∂riemannianVolumeMeasure I M (S.family.metric (c - T)) := by
    rw [hPair T ⟨hT.le, le_rfl⟩]
    simp only [sub_self, pt, projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩,
      projIcc_of_mem hT.le ⟨hT.le, le_rfl⟩, hu0]
  have hPair0 : Pair 0 = ∫ x, u ⟨T, hT.le, le_rfl⟩ x * h x
      ∂riemannianVolumeMeasure I M (S.family.metric c) := by
    rw [hPair 0 ⟨le_rfl, hT.le⟩]
    simp only [sub_zero, pt, projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩,
      projIcc_of_mem hT.le ⟨hT.le, le_rfl⟩, v, native_scalar_initial S hT F h]
  refine ⟨?_, ?_⟩
  · intro r hrK
    refine ⟨?_, (hPair r hrK).symm.trans ((hconst r hrK).trans hPairT)⟩
    have hi := (scalarL2MetricFamilyMass_pair g₀ gr hbr (pt r)
      (u (pt (T - r))) (v (pt r))).1
    simpa only [gr, pt, projIcc_of_mem hT.le hrK] using hi
  · exact hPair0.symm.trans ((hconst 0 ⟨le_rfl, hT.le⟩).trans hPairT)

end DifferentialGeometry.PDE.RicciFlow
end
