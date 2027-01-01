/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarL2MassVariation
import RicciFlow.Analysis.MeasureTheory.TranslatedBilinearQuotient

/-! # Original H1 vector and scalar mass variation -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
private abbrev nativeMassQuotient {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} (hT : 0 < T) (J R : Icc (0 : ℝ) T → Y →L[ℝ] Y →L[ℝ] ℝ) : Prop :=
  let pt := projIcc 0 T hT.le
  ∀ (η : ℝ → ℝ), Continuous η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
    ∀ (u v : Lp Y 2 (volume : Measure ℝ)),
    (∀ᶠ h : ℝ in 𝓝[≠] 0,
      Integrable (fun t => η t * ((J (pt (t + h)) - J (pt t)) (u t) (v (t + h)) / h)) volume) ∧
    Tendsto (fun h : ℝ => ∫ t,
      ‖η t * ((J (pt (t + h)) - J (pt t)) (u t) (v (t + h)) / h - R (pt t) (u t) (v t))‖)
      (𝓝[≠] 0) (𝓝 0)

private lemma native_mass_quotient {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T A : ℝ} (hT : 0 < T) (J R : Icc (0 : ℝ) T → Y →L[ℝ] Y →L[ℝ] ℝ)
    (hRc : Continuous (fun p : Icc (0 : ℝ) T × (Y × Y) => R p.1 p.2.1 p.2.2))
    (hA : 0 ≤ A) (hB : ∀ t f b, |R t f b| ≤ A * ‖f‖ * ‖b‖)
    (hLip : ∀ s t, ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)|)
    (hftc : ∀ f b s t, J t f b - J s f b =
      ∫ r in (s : ℝ)..(t : ℝ), R (projIcc 0 T hT.le r) f b) :
    nativeMassQuotient hT J R := by
  let pt := projIcc 0 T hT.le
  have hpt : Continuous pt := continuous_projIcc (h := hT.le)
  have hJL : LipschitzWith ⟨A, hA⟩ J := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
      NNReal.coe_mk] using! hLip t s
  have hJc : Continuous (fun p : Icc (0 : ℝ) T × (Y × Y) => J p.1 p.2.1 p.2.2) :=
    ((hJL.continuous.comp continuous_fst).clm_apply continuous_snd.fst).clm_apply
      continuous_snd.snd
  let : MeasurableSpace (ℝ × (Y × Y)) := borel _
  let : BorelSpace (ℝ × (Y × Y)) := ⟨rfl⟩
  have hJm : @Measurable _ _ (borel _) (borel _)
      (fun p : ℝ × (Y × Y) => J (pt p.1) p.2.1 p.2.2) :=
    (hJc.comp ((hpt.comp continuous_fst).prodMk continuous_snd)).measurable
  have hRm : @Measurable _ _ (borel _) (borel _)
      (fun p : ℝ × (Y × Y) => R (pt p.1) p.2.1 p.2.2) :=
    (hRc.comp ((hpt.comp continuous_fst).prodMk continuous_snd)).measurable
  intro η hη hηc hηs u v
  apply localized_translated_bilinear_quotient (fun t => J (pt t)) (fun t => R (pt t))
    hJm hRm hA hA (fun t => hB (pt t)) _ _ η hη hηc hηs u v
  · intro s hs t ht x y
    rw [show pt t = ⟨t, ht⟩ from projIcc_of_mem hT.le ht,
      show pt s = ⟨s, hs⟩ from projIcc_of_mem hT.le hs]
    calc
      _ ≤ ‖J ⟨t, ht⟩ - J ⟨s, hs⟩‖ * ‖x‖ * ‖y‖ :=
        (J ⟨t, ht⟩ - J ⟨s, hs⟩).le_opNorm₂ x y
      _ ≤ _ := by gcongr; exact hLip ⟨s, hs⟩ ⟨t, ht⟩
  · intro a ha b hb x y
    simpa only [pt, projIcc_of_mem hT.le ha, projIcc_of_mem hT.le hb] using
      hftc x y ⟨a, ha⟩ ⟨b, hb⟩

private lemma sum_pull_mass
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T Av As : ℝ} (hT : 0 < T) (hAv : 1 ≤ Av) (hAs : 1 ≤ As)
    (Jv Rv : Icc (0 : ℝ) T → Y →L[ℝ] Y →L[ℝ] ℝ)
    (Js Rs : Icc (0 : ℝ) T → Z →L[ℝ] Z →L[ℝ] ℝ)
    (iv : X →L[ℝ] Y) (is : X →L[ℝ] Z)
    (J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (hJe : ∀ t x y, J t x y = Jv t (iv x) (iv y) + Js t (is x) (is y))
    (hRvc : Continuous (fun p : Icc (0 : ℝ) T × (Y × Y) => Rv p.1 p.2.1 p.2.2))
    (hRsc : Continuous (fun p : Icc (0 : ℝ) T × (Z × Z) => Rs p.1 p.2.1 p.2.2))
    (hVftc : ∀ x y s t, Jv t x y - Jv s x y =
      ∫ r in (s : ℝ)..(t : ℝ), Rv (projIcc 0 T hT.le r) x y)
    (hSftc : ∀ x y s t, Js t x y - Js s x y =
      ∫ r in (s : ℝ)..(t : ℝ), Rs (projIcc 0 T hT.le r) x y)
    (hBv : ∀ t x y, |Jv t x y| ≤ Av * ‖x‖ * ‖y‖ ∧ |Rv t x y| ≤ Av * ‖x‖ * ‖y‖)
    (hBs : ∀ t x y, |Js t x y| ≤ As * ‖x‖ * ‖y‖ ∧ |Rs t x y| ≤ As * ‖x‖ * ‖y‖) :
    let R := fun t => (Rv t).bilinearComp iv iv + (Rs t).bilinearComp is is
    Continuous (fun p : Icc (0 : ℝ) T × (X × X) => R p.1 p.2.1 p.2.2) ∧
    (∀ x y s t, J t x y - J s x y =
      ∫ r in (s : ℝ)..(t : ℝ), R (projIcc 0 T hT.le r) x y) ∧
    (∃ A : ℝ, 1 ≤ A ∧
      (∀ t x y, |J t x y| ≤ A * ‖x‖ * ‖y‖ ∧ |R t x y| ≤ A * ‖x‖ * ‖y‖) ∧
      ∀ s t, ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)|) ∧
    nativeMassQuotient hT J R := by
  intro R
  let K := Icc (0 : ℝ) T
  let pt := projIcc 0 T hT.le
  have hRc : Continuous (fun p : K × (X × X) => R p.1 p.2.1 p.2.2) :=
    (hRvc.comp (continuous_fst.prodMk
      ((iv.continuous.comp continuous_snd.fst).prodMk
        (iv.continuous.comp continuous_snd.snd)))).add
    (hRsc.comp (continuous_fst.prodMk
      ((is.continuous.comp continuous_snd.fst).prodMk
        (is.continuous.comp continuous_snd.snd))))
  have hpt : Continuous pt := continuous_projIcc (h := hT.le)
  have hftc (x y : X) (s t : K) :
      J t x y - J s x y = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) x y := by
    have hv : Continuous (fun r => Rv (pt r) (iv x) (iv y)) :=
      hRvc.comp (hpt.prodMk (continuous_const (y := (iv x, iv y))))
    have hs : Continuous (fun r => Rs (pt r) (is x) (is y)) :=
      hRsc.comp (hpt.prodMk (continuous_const (y := (is x, is y))))
    rw [hJe, hJe]
    change _ = ∫ r in (s : ℝ)..(t : ℝ), Rv (pt r) (iv x) (iv y) + Rs (pt r) (is x) (is y)
    rw [intervalIntegral.integral_add (μ := volume) (hv.intervalIntegrable s t)
      (hs.intervalIntegrable s t)]
    have hv' := hVftc (iv x) (iv y) s t
    have hs' := hSftc (is x) (is y) s t
    rw [← hv', ← hs']
    ring
  let A := max 1 (Av * ‖iv‖ ^ 2 + As * ‖is‖ ^ 2)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hbound (t : K) (x y : X) :
      |J t x y| ≤ A * ‖x‖ * ‖y‖ ∧ |R t x y| ≤ A * ‖x‖ * ‖y‖ := by
    have hb (F G) (hv : |F| ≤ Av * ‖iv x‖ * ‖iv y‖)
        (hs : |G| ≤ As * ‖is x‖ * ‖is y‖) : |F + G| ≤ A * ‖x‖ * ‖y‖ := by
      calc
        _ ≤ |F| + |G| := abs_add_le _ _
        _ ≤ Av * ‖iv x‖ * ‖iv y‖ + As * ‖is x‖ * ‖is y‖ := add_le_add hv hs
        _ ≤ Av * (‖iv‖ * ‖x‖) * (‖iv‖ * ‖y‖) +
            As * (‖is‖ * ‖x‖) * (‖is‖ * ‖y‖) := by
          gcongr <;> first | exact zero_le_one.trans hAv | exact zero_le_one.trans hAs |
            exact iv.le_opNorm x | exact iv.le_opNorm y |
            exact is.le_opNorm x | exact is.le_opNorm y
        _ = (Av * ‖iv‖ ^ 2 + As * ‖is‖ ^ 2) * ‖x‖ * ‖y‖ := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    exact ⟨by rw [hJe]; exact hb _ _ (hBv t (iv x) (iv y)).1 (hBs t (is x) (is y)).1,
      hb _ _ (hBv t (iv x) (iv y)).2 (hBs t (is x) (is y)).2⟩
  have hLip (s t : K) : ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)| := by
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg hA0 (abs_nonneg _))
    intro x y
    change ‖J t x y - J s x y‖ ≤ _
    rw [hftc]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r => R (pt r) x y) (C := A * ‖x‖ * ‖y‖)
      (a := (s : ℝ)) (b := (t : ℝ))
      (fun r _ => by simpa only [Real.norm_eq_abs] using (hbound (pt r) x y).2)
    convert hh using 1; ring
  exact ⟨hRc, hftc, ⟨A, hA1, hbound, hLip⟩,
    native_mass_quotient hT J R hRc hA0 (fun t x y => (hbound t x y).2) hLip hftc⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩



private lemma reversed_vector_rate_continuous
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KR KS : ℝ} (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    Continuous (fun p : Icc (0 : ℝ) T × (TensorL2 1 0 (S.family.metric c) ×
      TensorL2 1 0 (S.family.metric c)) =>
      vectorL2FamilyMassRate (S.family.metric c) (fun t => S.family.metric (c - t))
        hb hR hSc p.1 p.2.1 p.2.2) := by
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - t)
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
  exact (vectorL2FamilyMass_continuous q g hb hR hSc hg hreg hKR hKS).2

/-- Native pair mass, its curvature rate, and translated-test calculus. -/
theorem reversed_h1_pair_mass_variation
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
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
    let K := Icc (0 : ℝ) T
    let pt := projIcc 0 T hT.le
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let J : K → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
      (vectorMetricFamilyMass q g hb hA t).bilinearComp
        (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) +
      (scalarMetricFamilyMass q g hb t).bilinearComp
        (ContinuousLinearMap.snd ℝ _ _) (ContinuousLinearMap.snd ℝ _ _)
    let V : ∀ t : K, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) := fun t a =>
      TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
    let scalar : ∀ t : K, TensorH1Compl q 0 0 → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)) :=
      fun t a => scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) a)
    ∃ R : K → X →L[ℝ] X →L[ℝ] ℝ,
      (∀ (t : K) (x y : X),
        Integrable (fun z => metricScalarAt (g t) z * (scalar t x.2 z * scalar t y.2 z))
          (riemannianVolumeMeasure I M (g t)) ∧
        R t x y = 2 * vectorL2RicciForm (g t) (hR t t.property) (V t x.1) (V t y.1) +
          vectorL2ScalarForm (g t) (hSc t t.property) (V t x.1) (V t y.1) +
          ∫ z, metricScalarAt (g t) z * (scalar t x.2 z * scalar t y.2 z)
            ∂riemannianVolumeMeasure I M (g t)) ∧
      Continuous (fun p : K × (X × X) => R p.1 p.2.1 p.2.2) ∧
      (∀ (x y : X) (s t : K),
        J t x y - J s x y = ∫ r in (s : ℝ)..(t : ℝ), R (pt r) x y) ∧
      (∃ A : ℝ, 1 ≤ A ∧
        (∀ (t : K) (x y : X), |J t x y| ≤ A * ‖x‖ * ‖y‖ ∧
          |R t x y| ≤ A * ‖x‖ * ‖y‖) ∧
        ∀ s t : K, ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)|) ∧
      ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        ∀ u v : Lp X 2 (volume : Measure ℝ),
        (∀ᶠ h : ℝ in 𝓝[≠] 0,
          Integrable (fun t => η t * ((J (pt (t + h)) - J (pt t))
            (u t) (v (t + h)) / h)) volume) ∧
        Tendsto (fun h : ℝ => ∫ t,
          ‖η t * ((J (pt (t + h)) - J (pt t)) (u t) (v (t + h)) / h -
            R (pt t) (u t) (v t))‖) (𝓝[≠] 0) (𝓝 0) := by
  intro q g K pt X J V scalar
  let iv : X →L[ℝ] TensorL2 1 0 q :=
    (TensorH1ComplToTensorL2 q 1 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let is : X →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M q) :=
    (scalarH1ToL2 q).comp (ContinuousLinearMap.snd ℝ _ _)
  let Jv := vectorL2FamilyMass q g hb
  let Rv := vectorL2FamilyMassRate q g hb hR hSc
  let Js := scalarL2MetricFamilyMass q g hb
  obtain ⟨Rs, hRs, hJs, hRsc, hSftc, _, As, hAs, hBs, _⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  let R : K → X →L[ℝ] X →L[ℝ] ℝ := fun t =>
    (Rv t).bilinearComp iv iv + (Rs t).bilinearComp is is
  have hJe (t : K) (x y : X) :
      J t x y = Jv t (iv x) (iv y) + Js t (is x) (is y) := by
    change vectorMetricFamilyMass q g hb hA t x.1 y.1 +
      scalarMetricFamilyMass q g hb t x.2 y.2 = _
    rw [← vectorL2FamilyMass_h1 q g hb hA, ← hJs]
    rfl
  have hRe (t : K) (x y : X) :
      R t x y = Rv t (iv x) (iv y) + Rs t (is x) (is y) := rfl
  have hRvc := reversed_vector_rate_continuous S hS hKR hKS hreg hb hR hSc
  have hVftc := (reversed_vectorL2FamilyMass_variation S hS hT hKR hKS hreg hb hR hSc).1
  obtain ⟨Av, hAv, hBv⟩ := vectorL2FamilyMass_bounds q g hb hR hSc hKR hKS
  obtain ⟨hRc, hftc, hbound, hquot⟩ := sum_pull_mass hT hAv hAs Jv Rv Js Rs iv is J
    hJe hRvc hRsc hVftc hSftc
    (fun t x y => ⟨(hBv t x y).1, (hBv t x y).2.1⟩)
    (fun t x y => ⟨(hBs t x y).1, (hBs t x y).2.1⟩)
  refine ⟨R, ?_, hRc, hftc, hbound, hquot⟩
  intro t x y
  have hae : (fun z => metricScalarAt (g t) z * (scalar t x.2 z * scalar t y.2 z))
      =ᵐ[riemannianVolumeMeasure I M (g t)]
      (fun z => metricScalarAt (g t) z * (is x z * is y z)) := by
    filter_upwards [(scalarH1MetricEquiv_ae q (g t) (hb t t.property) x.2).2,
      (scalarH1MetricEquiv_ae q (g t) (hb t t.property) y.2).2] with z hx hy
    rw [hx, hy]
    rfl
  refine ⟨(hRs t (is x) (is y)).1.congr hae.symm, ?_⟩
  rw [hRe, (hRs t (is x) (is y)).2, integral_congr_ae hae]
  have he (a : TensorH1Compl q 1 0) := congrArg (fun L => L a)
    (vectorH1MetricEquiv_toL2 q (g t) (hb t t.property) (hA t t.property))
  change ∀ a, V t a = vectorL2MetricEquiv q (g t) (hb t t.property)
    (TensorH1ComplToTensorL2 q 1 0 a) at he
  rw [he x.1, he y.1]
  simp [Rv, vectorL2FamilyMassRate, iv, two_smul, two_mul]
  rfl

end DifferentialGeometry.PDE.RicciFlow
