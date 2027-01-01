/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardDissipation
import RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowComparison

/-! # Sharp maximum principle on each original open domain -/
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

/-- Constants serve as barriers even though they need not have zero boundary trace. -/
def nativeForwardMaximumContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (W : TopologicalSpace.Opens M), IsCompact (closure (W : Set M)) →
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let SW := solutionOnRestrictOpen S W
    let μ := fun t => riemannianVolumeMeasure I W (SW.family.metric t)
    ∀ (F : NativeSlabEvolution (c := c) SW hT) V u, nativeForwardHeatPath SW hT F V u →
      ∀ B : ℝ, 0 ≤ B →
      ((∀ᵐ x ∂μ c, u ⟨0, le_rfl, hT.le⟩ x ≤ B) → ∀ t : Icc (0 : ℝ) T,
        (∀ᵐ x ∂μ c, u t x ≤ B) ∧ (∀ᵐ x ∂μ (c - T + t), u t x ≤ B)) ∧
      ((∀ᵐ x ∂μ c, |u ⟨0, le_rfl, hT.le⟩ x| ≤ B) → ∀ t : Icc (0 : ℝ) T,
        (∀ᵐ x ∂μ c, |u t x| ≤ B) ∧ (∀ᵐ x ∂μ (c - T + t), |u t x| ≤ B))

variable {D : RealTimeInterval}

open private dual_integrable from
  RicciFlow.Analysis.Parabolic.TimeSobolev.WeakDualTranslation in
open private zero_excess_of_signed_identity time_diagonal_integrable from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowComparison in
open private chain_with_diagonal_correction from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowWeakExcess in
private theorem zero_from_secant {X L : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {T A K : ℝ} (hT : 0 < T) (hA : 1 ≤ A) (hK : 0 ≤ K) (j : X →L[ℝ] L)
    (J R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ)
    (hRc : Continuous (fun p : Icc (0 : ℝ) T × (L × L) => R p.1 p.2.1 p.2.2))
    (hB : ∀ t x y, |J t x y| ≤ A * ‖x‖ * ‖y‖ ∧
      |R t x y| ≤ A * ‖x‖ * ‖y‖ ∧ R t x y = R t y x)
    (hLip : ∀ s t, ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)|)
    (hFTC : ∀ x y s t, J t x y - J s x y =
      ∫ r in (s : ℝ)..(t : ℝ), R (projIcc 0 T hT.le r) x y)
    (z : timeH1 (X →L[ℝ] ℝ) T) (W : ℝ → X) (hW : MemLp W 2 volume)
    (Y : Icc (0 : ℝ) T → ℝ) (hY : Continuous Y)
    (h0 : Y ⟨0, le_rfl, hT.le⟩ = 0) (hn : ∀ t, 0 ≤ Y t) :
    let pt := projIcc 0 T hT.le
    let e := fun t => J (pt t) (j (W t)) (j (W t))
    let f := fun t => z.deriv t (W t)
    let r := fun t => R (pt t) (j (W t)) (j (W t))
    (fun t => Y (pt t)) =ᵐ[timeMeasure T] e →
    (fun t => z.toFun t (W t)) =ᵐ[timeMeasure T] e →
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc 0 T → ∀ t ∈ Icc 0 T,
      2 * z.toFun s (W t - W s) ≤ J (pt s) (j (W t)) (j (W t)) - e s) →
    (∀ᵐ t ∂timeMeasure T, 2 * f t - r t ≤ K * e t) → ∀ t, Y t = 0 := by
  intro pt e f r he hc hs hrate
  have hw : MemLp W 2 (timeMeasure T) := hW.restrict _
  have hi : Integrable (fun t => Y (pt t)) (timeMeasure T) :=
    (hY.comp continuous_projIcc).integrableOn_Icc
  have hr : Integrable r (timeMeasure T) :=
    time_diagonal_integrable hT (zero_le_one.trans hA) R hRc
      (fun t a b => by simpa only [Real.norm_eq_abs] using (hB t a b).2.1)
      (fun t => j (W t)) (j.comp_memLp' hw)
  refine zero_excess_of_signed_identity hT hK Y e f r hY h0 hn he (hi.congr he)
    (dual_integrable (Lp.memLp z.deriv) hw) hr hrate ?_
  intro η hη hηc hηs hηn
  exact (chain_with_diagonal_correction hT hA j J R hRc hB hLip hFTC z W hW hc hs
    η hη hηc hηs hηn).2.2.2

private lemma forward_fields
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
    ∃ (R : K → L →L[ℝ] L →L[ℝ] ℝ) (A : ℝ), 1 ≤ A ∧
      (∀ (t : K) (f b : L),
        Integrable (fun x => metricScalarAt (g t) x * (f x * b x))
          (riemannianVolumeMeasure I M (g t)) ∧
        R t f b = -(∫ x, metricScalarAt (g t) x * (f x * b x)
          ∂riemannianVolumeMeasure I M (g t))) ∧
      Continuous (fun p : K × (L × L) => R p.1 p.2.1 p.2.2) ∧
      (∀ t x y, |J t x y| ≤ A * ‖x‖ * ‖y‖ ∧
        |R t x y| ≤ A * ‖x‖ * ‖y‖ ∧ R t x y = R t y x) ∧
      (∀ s t : K, ‖J t - J s‖ ≤ A * |(t : ℝ) - s|) ∧
      ∀ x y s t, J t x y - J s x y = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) x y := by
  intro q g hb pt L K J
  let gr := fun t => S.family.metric (c - t)
  let hbr := fun t (ht : t ∈ K) =>
    F.metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  let Jr := scalarL2MetricFamilyMass q gr hbr
  have hreg (t) (ht : t ∈ K) : c - t ∈ D.regular :=
    hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  have hSc (t) (ht : t ∈ K) :=
    F.scalarBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  obtain ⟨R, hRval, _, hRc, hFTC, _, B, hB, hbd, hLip⟩ :=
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
  refine ⟨fun t => -R (ρ t), B, hB, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x y
    rw [neg_apply, neg_apply, ← he]
    exact ⟨(hRval (ρ t) x y).1, congrArg Neg.neg (hRval (ρ t) x y).2⟩
  · exact (hRc.comp ((hρ.comp continuous_fst).prodMk continuous_snd)).neg
  · intro t x y
    rw [hj]
    simp only [neg_apply, abs_neg, neg_inj]
    exact hbd (ρ t) x y
  · intro s t
    rw [hj, hj s]
    have hh := hLip (ρ s) (ρ t)
    rwa [show (ρ t).val - (ρ s).val = -((t : ℝ) - s) by dsimp only [ρ]; ring, abs_neg] at hh
  · intro x y s t
    have heq : (∫ r in (s : ℝ)..(t : ℝ), (-R (ρ (pt r))) x y) =
        ∫ r in (s : ℝ)..(t : ℝ), -R (pt (T - r)) x y := by
      apply intervalIntegral.integral_congr
      intro r h
      have hrk : r ∈ K := uIcc_subset_Icc s.property t.property h
      simp only [neg_apply, pt, projIcc_of_mem hT.le hrk, projIcc_of_mem hT.le (hr hrk)]
      rfl
    rw [hj, hj s, hFTC, heq, intervalIntegral.integral_neg]
    have hi := intervalIntegral.integral_comp_sub_left
      (fun r => R (pt r) x y) T (a := (s : ℝ)) (b := (t : ℝ))
    rw [hi, intervalIntegral.integral_symm]

open private moving_integral moving_integrable_iff from
  RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateRowMassTrace in
private lemma constant_trace
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (W : TopologicalSpace.Opens M) (hW : IsCompact (closure (W : Set M)))
    [SigmaCompactSpace W] (B : ℝ) :
    let q := (S.family.metric c).restrictOpen W
    let g := fun t => (S.family.metric (c - T + t)).restrictOpen W
    let μ := fun t => riemannianVolumeMeasure I W (g t)
    let j := scalarH1ToL2 q
    ∃ r : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
      (∀ t ∈ Icc 0 T, ∀ v : TensorH1Compl q 0 0,
        Integrable (fun x => B * j v x) (μ t) ∧ r.toFun t v = ∫ x, B * j v x ∂μ t) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ v : TensorH1Compl q 0 0,
        Integrable (fun x => metricScalarAt (g t) x * B * j v x) (μ t) ∧
        r.deriv t v = -(∫ x, metricScalarAt (g t) x * B * j v x ∂μ t)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro q g μ j
  let q₀ := S.family.metric c
  let a := c - T
  let J := {t : ℝ | a + t ∈ D.regular}
  have hJ : IsOpen J := D.regular_isOpen.preimage (continuous_const.add continuous_id)
  have hj : Icc (0 : ℝ) T ⊆ J :=
    fun _ ht => hKD ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let ρ := fun p : ℝ × M => riemannianVolumeDensity q₀ (S.family.metric (a + p.1)) p.2
  let χ := fun p => ρ p * B
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (a + p.1, p.2)) :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  have hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ ρ (J ×ˢ (univ : Set M)) :=
    (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
      (G := S.family) hS.smoothMetric q₀).comp hm.contMDiffOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  obtain ⟨r, hr, hd, _⟩ := exists_precompact_full_scalar_time_trace q₀ hJ χ
    (hρ.mul contMDiffOn_const) hW W subset_closure hT hj
  refine ⟨r, ?_, ?_⟩
  · intro t ht v
    have he (x : W) : χ (t, (x : M)) * j v x = ρ (t, (x : M)) * (B * j v x) :=
      mul_assoc _ _ _
    refine ⟨(moving_integrable_iff q₀ (S.family.metric (a + t)) W _).mpr
      ((hr t ht v).1.congr (Eventually.of_forall he)), ?_⟩
    rw [(hr t ht v).2]
    dsimp only [μ, g]
    rw [moving_integral q₀ (S.family.metric (c - T + t)) W]
    exact integral_congr_ae (Eventually.of_forall he)
  · filter_upwards [hd, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht htK
    intro v
    have he (x : W) : deriv (fun s => χ (s, (x : M))) t * j v x =
        ρ (t, (x : M)) * -(metricScalarAt (g t) x * B * j v x) := by
      have hv := (hasDerivAt_riemannianVolumeDensity_of_isSolutionOn S hS q₀
        (show a + t ∈ D.regular from hj htK) (x : M)).comp t ((hasDerivAt_id' t).const_add a)
      have hh := hv.mul_const B
      change HasDerivAt (fun s => χ (s, (x : M))) _ t at hh
      rw [hh.deriv]
      dsimp only [ρ, g, a, SolutionOn.scalar, SolutionFamily.scalar]
      rw [metricScalarAt_restrictOpen]
      simp only [SolutionOn.family_metric]
      ring
    have hi : Integrable (fun x => -(metricScalarAt (g t) x * B * j v x)) (μ t) :=
      (moving_integrable_iff q₀ (S.family.metric (a + t)) W _).mpr
        ((ht v).1.congr (Eventually.of_forall he))
    refine ⟨integrable_neg_iff.mp hi, ?_⟩
    rw [(ht v).2, ← integral_neg]
    dsimp only [μ, g]
    rw [moving_integral q₀ (S.family.metric (c - T + t)) W]
    exact integral_congr_ae (Eventually.of_forall he)

open private barrier_energy_transfer from
  RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateRowExcess in
private lemma constant_excess (q₀ : SmoothRiemannianMetric I M)
    (g₀ : ℝ → SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (hU : IsCompact (closure (U : Set M)))
    [SigmaCompactSpace U] {T C B : ℝ} (hT : 0 < T) (hB : 0 < B)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set U)
      (q₀.restrictOpen U) ((g₀ t).restrictOpen U) C) :
    let q := q₀.restrictOpen U
    let g := fun t => (g₀ t).restrictOpen U
    let pt := projIcc 0 T hT.le
    let j := scalarH1ToL2 q
    let e := scalarMetricFamilyEnergy q g hb
    ∀ V : timeL2 (TensorH1Compl q 0 0) T, ∃ W : ℝ → TensorH1Compl q 0 0,
      MemLp W 2 (timeMeasure T) ∧
      (∀ t, j (W t) =ᵐ[riemannianVolumeMeasure I U q] fun x => max (j (V t) x - B) 0) ∧
      ∀ t, 0 ≤ e (pt t) (V t) (W t) := by
  intro q g pt j e V
  obtain ⟨_, _, F, _, _, hF, htime⟩ := exists_precompact_positive_barrier_time_tests q₀
    isOpen_univ (fun _ => B) contMDiffOn_const (fun _ _ _ => hB) hU U subset_closure
    (subset_univ (Icc (0 : ℝ) T))
  let W := fun t => F (pt t, V t)
  refine ⟨W, htime _ pt continuous_projIcc.measurable _ (Lp.memLp V),
    fun t => (hF (pt t) (V t)).1, ?_⟩
  intro t
  let φ : C^∞⟮I, M; ℝ⟯ := ⟨fun _ => B, contMDiff_const⟩
  let ψ : C^∞⟮I, U; ℝ⟯ := ⟨fun _ => B, contMDiff_const⟩
  have he := barrier_energy_transfer q₀ (g₀ (pt t)) φ (fun _ => hB) hU U subset_closure
    (hb (pt t) (pt t).property) (V t) (W t) (hF (pt t) (V t)).1
  change e (pt t) (V t) (W t) + (∫ x, ΔG (g (pt t)) ψ x * j (W t) x
    ∂riemannianVolumeMeasure I U (g (pt t))) = e (pt t) (W t) (W t) at he
  have hz (x : U) : ΔG (g (pt t)) ψ x = 0 := Δ_g_const _ _ _
  simp only [hz, zero_mul, integral_zero, add_zero] at he
  rw [he]
  exact (scalarMetricFamilyForms_norm q g hb (pt t) (W t)).2.1

open private curvature_integral_lower_bound from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowComparison in
private lemma excess_curvature {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (φ a w : Y → ℝ) (B K : ℝ) (hφ : ∀ x, -K ≤ φ x)
    (hw : w =ᵐ[μ] fun x => max (a x - B) 0)
    (hi : Integrable (fun x => w x * w x) μ)
    (hu : Integrable (fun x => φ x * (a x * w x)) μ)
    (hb : Integrable (fun x => φ x * B * w x) μ)
    (hr : Integrable (fun x => φ x * (w x * w x)) μ) :
    (∫ x, φ x * a x * w x ∂μ) - (∫ x, φ x * B * w x ∂μ) =
      (∫ x, φ x * (w x * w x) ∂μ) ∧
    -(∫ x, φ x * (w x * w x) ∂μ) ≤ K * ∫ x, w x * w x ∂μ := by
  refine ⟨?_, ?_⟩
  · have hu' : Integrable (fun x => φ x * a x * w x) μ := by
      simpa only [mul_assoc] using hu
    rw [← integral_sub hu' hb]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx]
    rcases le_total B (a x) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h)]
      ring
  · have h := curvature_integral_lower_bound μ φ w K hi hr hφ
    linarith only [h]

open private scalar_mass_h1 mass_pair volume_ac native_barrier_secant from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowWeakExcess in
private lemma excess_secants (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T C : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc 0 T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (B : ℝ) (z r : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T)
    (V : timeL2 (TensorH1Compl q 0 0) T) (W : ℝ → TensorH1Compl q 0 0) :
    let j := scalarH1ToL2 q
    let J := scalarL2MetricFamilyMass q g hb
    let m := scalarMetricFamilyMass q g hb
    let pt := projIcc 0 T hT.le
    let W₀ := (Icc (0 : ℝ) T).indicator W
    let e := fun t => J (pt t) (j (W₀ t)) (j (W₀ t))
    (∀ t, j (W t) =ᵐ[riemannianVolumeMeasure I M q] fun x => max (j (V t) x - B) 0) →
    (∀ t ∈ Icc 0 T, ∀ v, Integrable (fun x => B * j v x) (riemannianVolumeMeasure I M (g t)) ∧
      r.toFun t v = ∫ x, B * j v x ∂riemannianVolumeMeasure I M (g t)) →
    (∀ᵐ t ∂timeMeasure T, z.toFun t = m (pt t) (V t) - r.toFun t) →
    (fun t => z.toFun t (W₀ t)) =ᵐ[timeMeasure T] e ∧
    ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc 0 T → ∀ t ∈ Icc 0 T,
      2 * z.toFun s (W₀ t - W₀ s) ≤ J (pt s) (j (W₀ t)) (j (W₀ t)) - e s := by
  intro j J m pt W₀ e hw hr hz
  have hrow (t : ℝ) (ht : t ∈ Icc 0 T) (b : TensorH1Compl q 0 0) :
      Integrable (fun x => B * j b x) (riemannianVolumeMeasure I M (g (pt t))) ∧
      r.toFun t b = ∫ x, B * j b x ∂riemannianVolumeMeasure I M (g (pt t)) := by
    simpa only [pt, projIcc_of_mem hT.le ht] using hr t ht b
  constructor
  · filter_upwards [hz, ae_restrict_mem (μ := volume) measurableSet_Icc] with t hzt ht
    rw [hzt, show W₀ t = W t from indicator_of_mem ht W]
    change m (pt t) (V t) (W t) - r.toFun t (W t) = e t
    dsimp only [e]
    rw [show W₀ t = W t from indicator_of_mem ht W, (mass_pair q g hb _ _ _).2,
      (hrow t ht _).2, (scalarL2MetricFamilyMass_pair q g hb _ _ _).2,
      ← integral_sub (mass_pair q g hb _ _ _).1 (hrow t ht _).1]
    apply integral_congr_ae
    filter_upwards [(volume_ac q (g (pt t)) (hb _ (pt t).property)).ae_eq (hw t)] with x hx
    change j (V t) x * j (W t) x - B * j (W t) x = j (W t) x * j (W t) x
    rw [hx, ← sub_mul]
    rcases le_total B (j (V t) x) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, mul_zero]
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hz] with s hs
    intro hsK t htK
    dsimp only [e]
    rw [hs hsK, show W₀ s = W s from indicator_of_mem hsK W,
      show W₀ t = W t from indicator_of_mem htK W, scalar_mass_h1, scalar_mass_h1]
    refine native_barrier_secant q g hb (pt s) (fun _ => B) (r.toFun s) (hrow s hsK)
      (V s) (W s) (W t) (hw s) ?_
    filter_upwards [hw t] with x hx
    rw [hx]
    exact le_max_right _ _

open private volume_ac from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowWeakExcess in
private lemma excess_rate (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T C K : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc 0 T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hsc : ∀ t ∈ Icc 0 T, ∀ x, -K ≤ metricScalarAt (g t) x)
    (B : ℝ) (p r : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T)
    (V : timeL2 (TensorH1Compl q 0 0) T) (W : ℝ → TensorH1Compl q 0 0) :
    let j := scalarH1ToL2 q
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let L := Lp ℝ 2 (riemannianVolumeMeasure I M q)
    let J := scalarL2MetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let pt := projIcc 0 T hT.le
    let W₀ := (Icc (0 : ℝ) T).indicator W
    let z := p + (-1 : ℝ) • r
    (∀ t, j (W t) =ᵐ[riemannianVolumeMeasure I M q] fun x => max (j (V t) x - B) 0) →
    (∀ t, 0 ≤ e (pt t) (V t) (W t)) →
    (∀ᵐ t ∂timeMeasure T, ∀ b, p.deriv t b = -e (pt t) (V t) b -
      ∫ x, metricScalarAt (g (pt t)) x * j (V t) x * j b x ∂μ (pt t)) →
    (∀ᵐ t ∂timeMeasure T, ∀ b, Integrable (fun x => metricScalarAt (g t) x * B * j b x) (μ t) ∧
      r.deriv t b = -(∫ x, metricScalarAt (g t) x * B * j b x ∂μ t)) →
    ∀ (R : Icc (0 : ℝ) T → L →L[ℝ] L →L[ℝ] ℝ),
    (∀ (t : Icc 0 T) (a b : L),
      Integrable (fun x => metricScalarAt (g t) x * (a x * b x)) (μ t) ∧
      R t a b = -(∫ x, metricScalarAt (g t) x * (a x * b x) ∂μ t)) →
    ∀ᵐ t ∂timeMeasure T, 2 * z.deriv t (W₀ t) - R (pt t) (j (W₀ t)) (j (W₀ t)) ≤
      K * J (pt t) (j (W₀ t)) (j (W₀ t)) := by
  intro j μ L J e pt W₀ z hW hG hp hr R hR
  filter_upwards [hp, hr, Lp.coeFn_add p.deriv ((-1 : ℝ) • r.deriv),
    Lp.coeFn_smul (-1 : ℝ) r.deriv, ae_restrict_mem (μ := volume) measurableSet_Icc]
    with t hpt hrt ha hs ht
  have hb' : Integrable (fun x => metricScalarAt (g (pt t)) x * B * j (W t) x) (μ (pt t)) ∧
      r.deriv t (W t) = -(∫ x, metricScalarAt (g (pt t)) x * B * j (W t) x ∂μ (pt t)) := by
    simpa only [pt, projIcc_of_mem hT.le ht] using hrt (W t)
  have hw := (volume_ac q (g (pt t)) (hb _ (pt t).property)).ae_eq (hW t)
  have hJ := scalarL2MetricFamilyMass_pair q g hb (pt t) (j (W t)) (j (W t))
  obtain ⟨he, hle⟩ := excess_curvature (μ (pt t)) (metricScalarAt (g (pt t)))
    (j (V t)) (j (W t)) B K (hsc _ (pt t).property) hw hJ.1
    (hR _ _ _).1 hb'.1 (hR _ _ _).1
  rw [show W₀ t = W t from indicator_of_mem ht W, (hR _ _ _).2, hJ.2,
    show z.deriv = p.deriv + (-1 : ℝ) • r.deriv from rfl, ha, Pi.add_apply, hs]
  simp only [Pi.smul_apply, neg_one_smul, add_apply, neg_apply]
  rw [hpt, hb'.2]
  dsimp only [μ] at he hle ⊢
  linarith only [he, hle, hG t]

open private continuous_excess_energy from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowComparison in
open private scalar_mass_h1 from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowWeakExcess in
private lemma maximum_of_tests
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (hu : nativeForwardHeatPath S hT F V u) (B : ℝ)
    (W : ℝ → TensorH1Compl (S.family.metric c) 0 0)
    (r : timeH1 (TensorH1Compl (S.family.metric c) 0 0 →L[ℝ] ℝ) T) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - T + t)
    let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
      F.metricBound (c - T + t) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
    let pt := projIcc 0 T hT.le
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let m := riemannianVolumeMeasure I M q
    IsFiniteMeasure m → (∀ᵐ x ∂m, u ⟨0, le_rfl, hT.le⟩ x ≤ B) →
    MemLp W 2 (timeMeasure T) →
    (∀ t, j (W t) =ᵐ[m] fun x => max (j (V t) x - B) 0) →
    (∀ t, 0 ≤ e (pt t) (V t) (W t)) →
    (∀ t ∈ Icc 0 T, ∀ v, Integrable (fun x => B * j v x) (μ t) ∧
      r.toFun t v = ∫ x, B * j v x ∂μ t) →
    (∀ᵐ t ∂timeMeasure T, ∀ b, Integrable (fun x => metricScalarAt (g t) x * B * j b x) (μ t) ∧
      r.deriv t b = -(∫ x, metricScalarAt (g t) x * B * j b x ∂μ t)) →
    ∀ t : Icc (0 : ℝ) T, (∀ᵐ x ∂m, u t x ≤ B) ∧ (∀ᵐ x ∂μ t, u t x ≤ B) := by
  intro q g hb pt μ e j m _hm h0 hW hw hG hr hrd
  have huc := (native_forward_dissipation S hS c T hT hKD F V u hu).1
  obtain ⟨_, ha, p, hp, hd⟩ := hu
  let J := scalarL2MetricFamilyMass q g hb
  obtain ⟨R, A, hA, hR, hRc, hB, hLip, hFTC⟩ := forward_fields S hS hT hKD F
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨A, zero_le_one.trans hA⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hjc : Continuous (fun y : Icc (0 : ℝ) T × (Lp ℝ 2 m × Lp ℝ 2 m) =>
      J y.1 y.2.1 y.2.2) :=
    ((hJ.comp continuous_fst).clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
  let β := (memLp_const (μ := m) (p := 2) B).toLp (fun _ => B)
  let W₀ := (Icc (0 : ℝ) T).indicator W
  have hW₀ : MemLp W₀ 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc).mpr hW
  have hWs : ∀ᵐ t ∂timeMeasure T, j (W₀ t) =ᵐ[m] fun x => max (u (pt t) x - B) 0 := by
    filter_upwards [ha, ae_restrict_mem (μ := volume) measurableSet_Icc] with t hat ht
    rw [show W₀ t = W t from indicator_of_mem ht W, hat]
    exact hw t
  obtain ⟨Y, hY, hY₀, hn, he, hdom⟩ := continuous_excess_energy q g hT hb hjc
    (fun _ _ => B) (fun _ => β) continuous_const
    (fun _ => (memLp_const (μ := m) (p := 2) B).coeFn_toLp) u huc W₀ hWs h0
  let z := p + (-1 : ℝ) • r
  have hz : ∀ᵐ t ∂timeMeasure T, z.toFun t =
      scalarMetricFamilyMass q g hb (pt t) (V t) - r.toFun t := by
    filter_upwards [ha, ae_restrict_mem (μ := volume) measurableSet_Icc] with t hat ht
    dsimp only [z]
    rw [timeH1.toFun_add _ _ ht, timeH1.toFun_smul _ _ ht, neg_one_smul, ← sub_eq_add_neg]
    apply congrArg (· - r.toFun t)
    ext b
    rw [hp t ht b, hat, ← scalar_mass_h1, (scalarL2MetricFamilyMass_pair q g hb _ _ _).2]
  obtain ⟨hc, hs⟩ := excess_secants q g hT hb B z r V W hw hr hz
  have hsc (t : ℝ) (ht : t ∈ Icc 0 T) (x : M) :
      -F.curvatureConstant ≤ metricScalarAt (g t) x :=
    (abs_le.mp (F.scalarBound (c - T + t)
      ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩ x)).1
  have hh := excess_rate q g hT hb hsc B p r V W hw hG hd hrd R hR
  have hzero := zero_from_secant hT hA (zero_le_one.trans F.curvatureConstant_ge_one)
    j J R hRc hB hLip hFTC z W₀ hW₀ Y hY hY₀ hn
    (he.trans (ae_of_all _ fun t => (scalar_mass_h1 q g hb (pt t) (W₀ t) (W₀ t)).symm))
    hc hs hh
  exact fun t => hdom t (hzero t)

open private volume_ac from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowWeakExcess in
private lemma path_neg
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (hu : nativeForwardHeatPath S hT F V u) :
    nativeForwardHeatPath S hT F (-V) (fun t => -u t) := by
  obtain ⟨huc, ha, p, hp, hd⟩ := hu
  unfold nativeForwardHeatPath
  intro q g hb pt μ e j
  have hac (t) : μ t ≪ riemannianVolumeMeasure I M q :=
    volume_ac q (g (pt t)) (hb _ (pt t).property)
  refine ⟨fun b => ?_, ?_, (-1 : ℝ) • p, ?_, ?_⟩
  · simp only [inner_neg_left]
    exact (huc b).neg
  · filter_upwards [ha, Lp.coeFn_neg V] with t ht hv
    rw [ht, hv, Pi.neg_apply, map_neg]
  · intro t ht b
    rw [timeH1.toFun_smul _ _ ht, neg_one_smul, neg_apply, hp t ht b, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [(hac t).ae_eq (Lp.coeFn_neg (u (pt t)))] with x hx
    rw [hx, Pi.neg_apply, neg_mul]
  · filter_upwards [hd, Lp.coeFn_neg V, Lp.coeFn_smul (-1 : ℝ) p.deriv] with t hdt hv hs
    intro b
    rw [show ((-1 : ℝ) • p).deriv = (-1 : ℝ) • p.deriv from rfl,
      hs, Pi.smul_apply, neg_one_smul, neg_apply, hdt b, hv, Pi.neg_apply, map_neg, map_neg,
      neg_apply]
    have hi : (∫ x, metricScalarAt (g (pt t)) x * (-j (V t)) x * j b x ∂μ t) =
        -(∫ x, metricScalarAt (g (pt t)) x * j (V t) x * j b x ∂μ t) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [(hac t).ae_eq (Lp.coeFn_neg (j (V t)))] with x hx
      rw [hx, Pi.neg_apply, mul_neg, neg_mul]
    rw [hi]
    change -(-e (pt t) (V t) b - ∫ x, metricScalarAt (g (pt t)) x * j (V t) x * j b x ∂μ t) =
      - -e (pt t) (V t) b - -(∫ x, metricScalarAt (g (pt t)) x * j (V t) x * j b x ∂μ t)
    ring

open private finite_open_volume from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowComparison in
private lemma forward_upper
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (W : TopologicalSpace.Opens M) (hW : IsCompact (closure (W : Set M)))
    [SigmaCompactSpace W] :
    let SW := solutionOnRestrictOpen S W
    let μ := fun t => riemannianVolumeMeasure I W (SW.family.metric t)
    ∀ (F : NativeSlabEvolution (c := c) SW hT) V u, nativeForwardHeatPath SW hT F V u →
      ∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂μ c, u ⟨0, le_rfl, hT.le⟩ x ≤ B) → ∀ t : Icc (0 : ℝ) T,
        (∀ᵐ x ∂μ c, u t x ≤ B) ∧ (∀ᵐ x ∂μ (c - T + t), u t x ≤ B) := by
  intro SW μ F V u hu B hB h0 t
  have hall (b : ℝ) (hb : B < b) :
      (∀ᵐ x ∂μ c, u t x ≤ b) ∧ (∀ᵐ x ∂μ (c - T + t), u t x ≤ b) := by
    obtain ⟨r, hr, hd⟩ := constant_trace S hS hT hKD W hW b
    obtain ⟨Y, hi, hy, hg⟩ := constant_excess (S.family.metric c)
      (fun s => S.family.metric (c - T + s)) W hW hT (hB.trans_lt hb)
      (fun s hs => F.metricBound (c - T + s) ⟨le_add_of_nonneg_right hs.1,
        by linarith [hs.2]⟩) V
    exact maximum_of_tests SW (isSolutionOn_restrictOpen S hS W) hT hKD F V u hu b Y r
      (finite_open_volume (S.family.metric c) hW W subset_closure)
      (h0.mono fun _ h => h.trans hb.le) hi hy hg hr hd t
  obtain ⟨b, _, hb, ht⟩ := exists_seq_strictAnti_tendsto B
  constructor
  · filter_upwards [ae_all_iff.mpr (fun n => (hall _ (hb n)).1)] with x hx
    exact ge_of_tendsto ht (Eventually.of_forall hx)
  · filter_upwards [ae_all_iff.mpr (fun n => (hall _ (hb n)).2)] with x hx
    exact ge_of_tendsto ht (Eventually.of_forall hx)

open private volume_ac from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowWeakExcess in
/-- At every clock the same sharp bounds hold for both physical measures. -/
theorem native_forward_maximum
    (S : SolutionOn (I := I) (M := M) D) : nativeForwardMaximumContract S := by
  intro hS c T hT hKD W hW _σW SW μ F V u hu B hB
  have hup := forward_upper S hS hT hKD W hW F V u hu B hB
  refine ⟨hup, ?_⟩
  intro h0 t
  have hplus := hup (h0.mono fun _ hx => (abs_le.mp hx).2) t
  have hminus := forward_upper S hS hT hKD W hW F (-V) (fun s => -u s)
    (path_neg SW hT F V u hu) B hB (by
      filter_upwards [h0, Lp.coeFn_neg (u ⟨0, le_rfl, hT.le⟩)] with x hx he
      rw [he, Pi.neg_apply]
      exact neg_le.mp (abs_le.mp hx).1) t
  have hac : μ (c - T + t) ≪ μ c :=
    volume_ac _ _ (F.metricBound (c - T + t)
      ⟨le_add_of_nonneg_right t.property.1, by linarith [t.property.2]⟩)
  have h : ∀ᵐ x ∂μ c, |u t x| ≤ B := by
    filter_upwards [hplus.1, hminus.1, Lp.coeFn_neg (u t)] with x hx hy he
    rw [he, Pi.neg_apply] at hy
    exact abs_le.mpr ⟨neg_le.mp hy, hx⟩
  exact ⟨h, h.filter_mono hac.ae_le⟩

end DifferentialGeometry.PDE.RicciFlow
end
