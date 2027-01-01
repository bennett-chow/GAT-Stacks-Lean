/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRelativeExcessProfiles
import RicciFlow.Analysis.Sobolev.SignedNativeMassRate
import RicciFlow.Analysis.MeasureTheory.TranslatedBilinearRepresentatives
import RicciFlow.Analysis.MeasureTheory.IntegratedExcessCorrection
import RicciFlow.Analysis.MeasureTheory.LocalizedSignedSecant
import RicciFlow.Analysis.MeasureTheory.ReflectedQuadraticQuotient
import RicciFlow.Analysis.Sobolev.MovingExcessSuperposition
import RicciFlow.Analysis.Sobolev.SameExcessTestAdmission
import RicciFlow.Analysis.Sobolev.VectorRelativeExcessTest
import RicciFlow.Analysis.Sobolev.OpenDomainCompletion

/-! # Integrated time inputs for the same relative excess tests -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
universe uΩ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {D : RealTimeInterval}

private local instance : CompleteSpace E := inferInstance
private local instance : IsManifold I 1 M := inferInstance
private local instance : IsManifold I 2 M := inferInstance
private local instance : BoundarylessManifold I M := inferInstance
private local instance (U : TopologicalSpace.Opens M) : IsManifold I ∞ U := inferInstance
private local instance (U : TopologicalSpace.Opens M) : IsManifold I 1 U := inferInstance
private local instance (U : TopologicalSpace.Opens M) : T2Space U := inferInstance

private lemma quadratic_energy_integrable {X K : Type*}
    [NormedAddCommGroup X] [PseudoMetricSpace K] (G : K × X → ℝ) (hG : Continuous G)
    {B : ℝ} (hb : ∀ t x, |G (t, x)| ≤ B * ‖x‖ ^ 2)
    (τ : ℝ → K) (hτ : Continuous τ) (u : ℝ → X) (hu : MemLp u 2 volume) :
    Integrable (fun t => G (τ t, u t)) volume := by
  have hm := hG.comp_aestronglyMeasurable (hτ.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  have hi : Integrable (fun t => B * ‖u t‖ ^ 2) volume := by
    simpa only [pow_two, Pi.mul_apply] using (hu.norm.integrable_mul hu.norm).const_mul B
  apply hi.mono' hm
  filter_upwards with t
  simpa only [Real.norm_eq_abs] using hb (τ t) (u t)

private lemma signed_pair_cross {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : U →L[ℝ] U →L[ℝ] ℝ) (s : V →L[ℝ] V →L[ℝ] ℝ)
    (a z : U) (k b : V) (hx : m a z - s k b = s b b) :
    (m.bilinearComp (ContinuousLinearMap.fst ℝ U V) (ContinuousLinearMap.fst ℝ U V) +
      s.bilinearComp (ContinuousLinearMap.snd ℝ U V) (ContinuousLinearMap.snd ℝ U V))
        (a, k) (z, -b) = s b b := by
  change m a z + s k (-b) = s b b
  simpa only [map_neg, sub_eq_add_neg] using hx

private lemma weighted_correction (η a b h : ℝ) :
    η * (a / h - 2 * (b / h)) = η * (a / h) - 2 * (η * (b / h)) := by ring

private lemma cutoff_integral {T : ℝ} {η : ℝ → ℝ}
    (hηs : tsupport η ⊆ Icc (0 : ℝ) T) (f : ℝ → ℝ) :
    (∫ t, η t * f t ∂timeMeasure T) = ∫ t, η t * f t := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hηs h)), zero_mul]

private def integratedData {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (J : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (G : ℝ × X → ℝ)
    (u W : ℝ → X) (F : ℝ → ℝ) : Prop :=
  ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → tsupport η ⊆ Ioo (0 : ℝ) T →
(∀ᶠ h : ℝ in 𝓝[≠] 0,
      Integrable (fun t => η t * ((G (t + h, u t) - G (t, u t)) / h) -
        2 * (η t * ((J (t + h) - J t) (u t) (W (t + h)) / h))) volume) ∧
      (Tendsto (fun h : ℝ => ∫ t,
      η t * ((G (t + h, u t) - G (t, u t)) / h) -
        2 * (η t * ((J (t + h) - J t) (u t) (W (t + h)) / h)))
      (𝓝[≠] 0) (𝓝 (-(∫ t, η t * F t))))

private def secantData {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (J : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (G : ℝ × X → ℝ)
    (u W : ℝ → X) : Prop :=
  ∀ η : ℝ → ℝ, HasCompactSupport η → tsupport η ⊆ Ioo (0 : ℝ) T →
(∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tsupport η →
      2 * J t (u t) ((Icc (0 : ℝ) T).indicator W (t + h) -
        (Icc (0 : ℝ) T).indicator W t) ≤ G (t + h, u (t + h)) - G (t, u t) +
          h * ((G (t + h, u t) - G (t, u t)) / h -
            2 * ((J (t + h) - J t) (u t) (W (t + h)) / h)))

private def correctionData {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (J : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (G : ℝ × X → ℝ)
    (u W : ℝ → X) (F : ℝ → ℝ) : Prop :=
  integratedData T J G u W F ∧ secantData T J G u W

private lemma integrated_data_of {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (J : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (G : ℝ × X → ℝ)
    (u W : ℝ → X) (F : ℝ → ℝ)
    (hc : ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      Integrable (fun t => η t * F t) volume ∧
(∀ᶠ h : ℝ in 𝓝[≠] 0,
      Integrable (fun t => η t * ((G (t + h, u t) - G (t, u t)) / h) -
        2 * (η t * ((J (t + h) - J t) (u t) (W (t + h)) / h))) volume) ∧
      (Tendsto (fun h : ℝ => ∫ t,
      η t * ((G (t + h, u t) - G (t, u t)) / h) -
        2 * (η t * ((J (t + h) - J t) (u t) (W (t + h)) / h)))
      (𝓝[≠] 0) (𝓝 (-(∫ t, η t * F t))))) : integratedData T J G u W F := by
  intro η hη hηc hηs
  exact (hc η hη.continuous hηc hηs).2

private def profileData {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (J : ℝ → X →L[ℝ] X →L[ℝ] ℝ) (G : ℝ × X → ℝ)
    (u W : ℝ → X) (F : ℝ → ℝ) : Prop :=
  MemLp W 2 volume ∧ Integrable (fun t => G (t, u t)) volume ∧
    ((fun t => J t (u t) (W t)) =ᵐ[volume] fun t => G (t, u t)) ∧
    correctionData T J G u W F


private lemma signed_pair_secant {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m₀ m₁ : U →L[ℝ] U →L[ℝ] ℝ) (s₀ s₁ : V →L[ℝ] V →L[ℝ] ℝ)
    (a z z' : U) (k b b' b₀ : V)
    (hs : 2 * (m₀ a (z' - z) - s₀ k (b' - b)) ≤
      (s₁ b' b' - s₀ b b) + (s₁ b₀ b₀ - s₀ b b) +
        2 * ((m₀ a z' - m₁ a z') - (s₀ k b' - s₁ k b'))) :
    let J₀ := m₀.bilinearComp (ContinuousLinearMap.fst ℝ U V) (ContinuousLinearMap.fst ℝ U V) +
      s₀.bilinearComp (ContinuousLinearMap.snd ℝ U V) (ContinuousLinearMap.snd ℝ U V)
    let J₁ := m₁.bilinearComp (ContinuousLinearMap.fst ℝ U V) (ContinuousLinearMap.fst ℝ U V) +
      s₁.bilinearComp (ContinuousLinearMap.snd ℝ U V) (ContinuousLinearMap.snd ℝ U V)
    2 * J₀ (a, k) ((z', -b') - (z, -b)) ≤
      (s₁ b' b' - s₀ b b) + (s₁ b₀ b₀ - s₀ b b) - 2 * (J₁ - J₀) (a, k) (z', -b') := by
  intro J₀ J₁
  change 2 * (m₀ a (z' - z) + s₀ k (-b' - -b)) ≤
    (s₁ b' b' - s₀ b b) + (s₁ b₀ b₀ - s₀ b b) -
      2 * ((m₁ a z' + s₁ k (-b')) - (m₀ a z' + s₀ k (-b')))
  simp only [map_sub, map_neg] at hs ⊢
  linarith

private lemma weighted_quotient_congr (η : ℝ → ℝ) (U V : ℝ → ℝ → ℝ)
    (f g : ℝ → ℝ)
    (he : ∀ h, (fun t => η t * U h t) =ᵐ[volume] fun t => η t * V h t)
    (hf : f =ᵐ[volume] g)
    (hi : ∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun t => η t * U h t) volume)
    (hl : Tendsto (fun h : ℝ => ∫ t, ‖η t * (U h t - f t)‖) (𝓝[≠] 0) (𝓝 0)) :
    (∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun t => η t * V h t) volume) ∧
    Tendsto (fun h : ℝ => ∫ t, ‖η t * (V h t - g t)‖) (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨hi.mono (fun h hh => hh.congr (he h)), ?_⟩
  apply hl.congr'
  filter_upwards with h
  apply integral_congr_ae
  filter_upwards [he h, hf] with t het hft
  rw [mul_sub, mul_sub, het, hft]

private lemma native_rate_integrable {Y K : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PseudoMetricSpace K]
    (R : K → Y →L[ℝ] Y →L[ℝ] ℝ)
    (hRc : Continuous (fun p : K × (Y × Y) => R p.1 p.2.1 p.2.2))
    {A : ℝ} (hR : ∀ t x y, |R t x y| ≤ A * ‖x‖ * ‖y‖)
    (τ : ℝ → K) (hτ : Continuous τ) (u v : ℝ → Y)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun t => R (τ t) (u t) (v t)) volume := by
  have hm := hRc.comp_aestronglyMeasurable
    (hτ.aestronglyMeasurable.prodMk (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
  have hi := (hu.norm.integrable_mul hv.norm).const_mul A
  apply hi.mono' hm
  filter_upwards with t
  simpa only [Real.norm_eq_abs, Pi.mul_apply, mul_assoc] using hR (τ t) (u t) (v t)

private lemma compact_weight_integrable {f η : ℝ → ℝ} (hf : Integrable f volume)
    (hη : Continuous η) (hηc : HasCompactSupport η) :
    Integrable (fun t => η t * f t) volume := by
  obtain ⟨B, hB⟩ := hηc.exists_bound_of_continuousOn hη.continuousOn
  apply hf.bdd_mul hη.aestronglyMeasurable (c := max 0 B)
  filter_upwards with t
  by_cases ht : t ∈ tsupport η
  · exact (hB t ht).trans (le_max_right _ _)
  · simp only [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_left _ _

private abbrev rawMassQuotient {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} (hT : 0 < T) (J R : Icc (0 : ℝ) T → Y →L[ℝ] Y →L[ℝ] ℝ) : Prop :=
  let pt := projIcc 0 T hT.le
  ∀ (η : ℝ → ℝ), Continuous η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
    ∀ (u v : ℝ → Y), MemLp u 2 volume → MemLp v 2 volume →
    (∀ᶠ h : ℝ in 𝓝[≠] 0,
      Integrable (fun t => η t * ((J (pt (t + h)) - J (pt t)) (u t) (v (t + h)) / h)) volume) ∧
    Tendsto (fun h : ℝ => ∫ t,
      ‖η t * ((J (pt (t + h)) - J (pt t)) (u t) (v (t + h)) / h - R (pt t) (u t) (v t))‖)
      (𝓝[≠] 0) (𝓝 0)

private lemma raw_mass_quotient {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T A : ℝ} (hT : 0 < T) (J R : Icc (0 : ℝ) T → Y →L[ℝ] Y →L[ℝ] ℝ)
    (hRc : Continuous (fun p : Icc (0 : ℝ) T × (Y × Y) => R p.1 p.2.1 p.2.2))
    (hA : 0 ≤ A) (hB : ∀ t f b, |R t f b| ≤ A * ‖f‖ * ‖b‖)
    (hLip : ∀ s t, ‖J t - J s‖ ≤ A * |(t : ℝ) - (s : ℝ)|)
    (hftc : ∀ f b s t, J t f b - J s f b =
      ∫ r in (s : ℝ)..(t : ℝ), R (projIcc 0 T hT.le r) f b) :
    rawMassQuotient hT J R := by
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
  intro η hη hηc hηs u v hu hv
  apply localized_translated_bilinear_quotient_memLp (fun t => J (pt t)) (fun t => R (pt t))
    hJm hRm hA hA (fun t => hB (pt t)) _ _ η hη hηc hηs u v hu hv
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


private lemma quadratic_profile_integrable {X : Type*} [NormedAddCommGroup X]
    {lo hi : ℝ} (hlt : lo < hi) (F : Icc lo hi × X → ℝ) (hc : Continuous F)
    {B : ℝ} (hb : ∀ t x, ‖F (t, x)‖ ≤ B * ‖x‖ ^ 2)
    (u : Lp X 2 (volume : Measure ℝ)) :
    Integrable (fun t => F (projIcc lo hi hlt.le t, u t)) volume := by
  have hm := hc.comp_aestronglyMeasurable
    ((continuous_projIcc (h := hlt.le)).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))
  have hi : Integrable (fun t => B * ‖u t‖ ^ 2) volume :=
    ((Lp.memLp u).integrable_norm_pow (by norm_num)).const_mul B
  exact hi.mono' hm (Eventually.of_forall (fun t => hb _ _))


private lemma scalar_mass_h1 (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a b : TensorH1Compl q 0 0) :
    scalarL2MetricFamilyMass q g hb t (scalarH1ToL2 q a) (scalarH1ToL2 q b) =
      scalarMetricFamilyMass q g hb t a b := by
  rw [(scalarL2MetricFamilyMass_pair q g hb t _ _).2]
  change _ = ⟪scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) a),
    scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) b)⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalarH1MetricEquiv_ae q (g t) (hb t t.property) a).2,
    (scalarH1MetricEquiv_ae q (g t) (hb t t.property) b).2] with x ha hb
  simp only [Real.inner_apply, ha, hb]

private lemma scalar_pos_l2 (q : SmoothRiemannianMetric I M) (a : TensorH1Compl q 0 0) :
    scalarH1ToL2 q (scalarH1PosPart q a) = Lp.posPart (scalarH1ToL2 q a) :=
  Lp.ext ((scalarH1PosPart_scalar q a).trans (Lp.coeFn_posPart _).symm)

private lemma same_energy_continuous (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} {K : Set ℝ} {C : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hLc : Continuous (fun p => scalarH1ToL2 q (L p))) :
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) =>
      let b := scalarH1PosPart q (L (p.1, p.2.1) - p.2.2)
      scalarMetricFamilyMass q g hb p.1 b b) := by
  let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
  let β (p : K × X) := Lp.posPart (scalarH1ToL2 q (L (p.1, p.2.1)) -
    scalarH1ToL2 q p.2.2)
  have hfirst : Continuous (fun p : K × X => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hsecond : Continuous (fun p : K × X => scalarH1ToL2 q p.2.2) :=
    (scalarH1ToL2 q).continuous.comp (continuous_snd.comp continuous_snd)
  have hβc : Continuous β := Lp.continuous_posPart.comp ((hLc.comp hfirst).sub hsecond)
  have hpack : Continuous (fun p : K × X => (p.1, (β p, β p))) :=
    continuous_fst.prodMk (hβc.prodMk hβc)
  have hh := (scalarL2MetricFamilyMass_continuous q g hb hg hKD).comp hpack
  apply hh.congr
  intro p
  dsimp only [Function.comp_def, β]
  rw [← map_sub, ← scalar_pos_l2, scalar_mass_h1]

private lemma same_energy_bound (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hB : ∀ t a k, ‖scalarH1PosPart q (L (t, a) - k)‖ ^ 2 ≤
      A * (‖a‖ ^ 2 + ‖k‖ ^ 2))
    (t : K) (x : TensorH1Compl q 1 0 × TensorH1Compl q 0 0) :
    let b := scalarH1PosPart q (L (t, x.1) - x.2)
    |scalarMetricFamilyMass q g hb t b b| ≤
      (Real.sqrt (C ^ Module.finrank ℝ E) * C * A * 2) * ‖x‖ ^ 2 := by
  intro b
  have hQ : 0 ≤ Real.sqrt (C ^ Module.finrank ℝ E) * C :=
    mul_nonneg (Real.sqrt_nonneg _) hC
  have hx : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    have h₁ : ‖x.1‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr; exact norm_fst_le x
    have h₂ : ‖x.2‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr; exact norm_snd_le x
    linarith only [h₁, h₂]
  calc
    _ ≤ Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖b‖ * ‖b‖ :=
      (scalarMetricFamilyForms_bound q g hb t b b).1
    _ = (Real.sqrt (C ^ Module.finrank ℝ E) * C) * ‖b‖ ^ 2 := by ring
    _ ≤ (Real.sqrt (C ^ Module.finrank ℝ E) * C) *
        (A * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)) := mul_le_mul_of_nonneg_left (hB t x.1 x.2) hQ
    _ ≤ (Real.sqrt (C ^ Module.finrank ℝ E) * C) * (A * (2 * ‖x‖ ^ 2)) := by gcongr
    _ = _ := by ring


private lemma same_energy_transport_data (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {lo hi C A : ℝ}
    (hlt : lo < hi) (hg : MetricFamilySmoothOn D g) (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (L : Icc lo hi × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hLc : Continuous (fun p => scalarH1ToL2 q (L p))) (hA : 0 ≤ A)
    (hbound : ∀ t a k, ‖scalarH1PosPart q (L (t, a) - k)‖ ^ 2 ≤
      A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) :
    let K := Icc lo hi
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
        let energy : K × X → ℝ := fun p =>
          let b := scalarH1PosPart q (L (p.1, p.2.1) - p.2.2)
          scalarMetricFamilyMass q g hb p.1 b b
        Continuous energy ∧ ∃ Bₑ : ℝ, 0 ≤ Bₑ ∧
          (∀ (t : K) (x : X), |energy (t, x)| ≤ Bₑ * ‖x‖ ^ 2) ∧
          ∀ u : Lp X 2 (volume : Measure ℝ),
            let e : ℝ → ℝ := fun t => energy (projIcc lo hi hlt.le t, u t)
            Integrable e volume ∧ ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → HasCompactSupport η →
              Integrable (fun t => deriv η t * e t) volume ∧
              (∀ h : ℝ, Integrable (fun t => η t * ((e (t + h) - e t) / h)) volume) ∧
              Tendsto (fun h : ℝ => ∫ t, η t * ((e (t + h) - e t) / h))
                (𝓝[≠] 0) (𝓝 (-(∫ t, deriv η t * e t))) := by
  intro K X F
  have hc : Continuous F := same_energy_continuous q g hg hKD hb L hLc
  have hC : 0 ≤ C := zero_le_one.trans (hb lo (left_mem_Icc.mpr hlt.le)).1
  let Bₑ := Real.sqrt (C ^ Module.finrank ℝ E) * C * A * 2
  have hBₑ : 0 ≤ Bₑ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) hA) (by norm_num)
  have hB (t : K) (x : X) : |F (t, x)| ≤ Bₑ * ‖x‖ ^ 2 :=
    same_energy_bound q g hC hA hb L hbound t x
  refine ⟨hc, Bₑ, hBₑ, hB, ?_⟩
  intro u e
  have hi : Integrable e volume := quadratic_profile_integrable hlt F hc
    (fun t x => by simpa only [Real.norm_eq_abs] using hB t x) u
  exact ⟨hi, fun η hη hηc => integrable_energy_time_transport e hi η hη hηc⟩


private def pairProperties
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR KS : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (R : Icc (0 : ℝ) T →
      (TensorH1Compl (S.family.metric c) 1 0 × TensorH1Compl (S.family.metric c) 0 0) →L[ℝ]
      (TensorH1Compl (S.family.metric c) 1 0 ×
        TensorH1Compl (S.family.metric c) 0 0) →L[ℝ] ℝ) : Prop :=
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
          R (pt t) (u t) (v t))‖) (𝓝[≠] 0) (𝓝 0)

private def forwardProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (q : SmoothRiemannianMetric I M) {lo hi C B KR KS : ℝ}
    (hlt : lo < hi)
    (hb : ∀ t ∈ Icc lo hi,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric t) C)
    (hA : ∀ t ∈ Icc lo hi, VectorConnectionBound q (S.family.metric t) B)
    (hR : ∀ t ∈ Icc lo hi, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc lo hi, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KS)
    (A : ℝ)
    (N : ∀ t : Icc lo hi, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc lo hi × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (Z : Icc lo hi × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0) : Prop :=
    let g := S.family.metric
    let K := Icc lo hi
    (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x)))) ∧
    Continuous (fun p => scalarH1ToL2 q (L p)) ∧
    @Measurable _ _ (borel _) (borel _) L ∧
    @Measurable _ _ (borel _) (borel _) Z ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0),
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      let b := scalarH1PosPart q (L (t, a) - k)
      ‖b‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let b := scalarH1PosPart q (L (t, a) - k)
      L (t, Z (t, (a, k))) = b ∧
      vectorMetricFamilyMass q g hb hA t a (Z (t, (a, k))) -
        scalarMetricFamilyMass q g hb t k b = scalarMetricFamilyMass q g hb t b b ∧
      scalarMetricFamilyEnergy q g hb t b b ≤
        vectorMetricFamilyEnergy q g hb hA t a (Z (t, (a, k))) -
          scalarMetricFamilyEnergy q g hb t k b ∧
      ∀ (a' : TensorH1Compl q 1 0) (k' : TensorH1Compl q 0 0),
        let b' := scalarH1PosPart q (L (t, a') - k')
        2 * (vectorMetricFamilyMass q g hb hA t (a' - a) (Z (t, (a, k))) -
          scalarMetricFamilyMass q g hb t (k' - k) b) ≤
            scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b) ∧
    (∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let β : K → TensorH1Compl q 0 0 := fun r =>
        scalarH1PosPart q (L (r, a) - k)
      let v : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
        TensorH1ComplToTensorL2 (g r) 1 0
          (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property) a)
      let w : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
        TensorH1ComplToTensorL2 (g r) 1 0
          (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property)
            (Z (r, (a, k))))
      let Q : K → ℝ := fun r =>
        -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
          vectorL2ScalarForm (g r) (hSc r r.property) (w r) (w r)
      (∀ (s t : K),
        IntervalIntegrable (fun r => Q (projIcc lo hi hlt.le r)) volume (s : ℝ) (t : ℝ) ∧
        scalarMetricFamilyMass q g hb t (β t) (β t) -
          scalarMetricFamilyMass q g hb s (β s) (β s) =
            ∫ r in (s : ℝ)..(t : ℝ), Q (projIcc lo hi hlt.le r)) ∧
      ∀ r : K,
        let κ := scalarH1ToL2 (g r) (scalarH1MetricEquiv q (g r) (hb r r.property) k)
        let b := scalarH1ToL2 (g r)
          (scalarH1MetricEquiv q (g r) (hb r r.property) (β r))
        Integrable (fun x => metricScalarAt (g r) x * (κ x * b x))
          (riemannianVolumeMeasure I M (g r)) ∧
        Q r = -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
          vectorL2ScalarForm (g r) (hSc r r.property) (v r) (w r) +
          ∫ x, metricScalarAt (g r) x * (κ x * b x)
            ∂riemannianVolumeMeasure I M (g r)) ∧
    (∀ (s t : K) (a a' : TensorH1Compl q 1 0) (k k' : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k' x) →
      let b := scalarH1PosPart q (L (s, a) - k)
      let b' := scalarH1PosPart q (L (t, a') - k')
      let b₀ := scalarH1PosPart q (L (t, a) - k)
      let z := Z (s, (a, k))
      let z' := Z (t, (a', k'))
      let mv := vectorMetricFamilyMass q g hb hA
      let ms := scalarMetricFamilyMass q g hb
      2 * (mv s a (z' - z) - ms s k (b' - b)) ≤
        (ms t b' b' - ms s b b) + (ms t b₀ b₀ - ms s b b) +
          2 * ((mv s a z' - mv t a z') - (ms s k b' - ms t k b'))) ∧
    let energy : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → ℝ := fun p =>
      let b := scalarH1PosPart q (L (p.1, p.2.1) - p.2.2)
      scalarMetricFamilyMass q g hb p.1 b b
    Continuous energy ∧ ∃ Bₑ : ℝ, 0 ≤ Bₑ ∧
      (∀ (t : K) (x : TensorH1Compl q 1 0 × TensorH1Compl q 0 0),
        |energy (t, x)| ≤ Bₑ * ‖x‖ ^ 2) ∧
      ∀ u : Lp (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) 2 (volume : Measure ℝ),
        let e : ℝ → ℝ := fun t => energy (projIcc lo hi hlt.le t, u t)
        Integrable e volume ∧ ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → HasCompactSupport η →
          Integrable (fun t => deriv η t * e t) volume ∧
          (∀ h : ℝ, Integrable (fun t => η t * ((e (t + h) - e t) / h)) volume) ∧
          Tendsto (fun h : ℝ => ∫ t, η t * ((e (t + h) - e t) / h))
            (𝓝[≠] 0) (𝓝 (-(∫ t, deriv η t * e t)))

private def shortForwardProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (q : SmoothRiemannianMetric I M) {lo hi C B KR KS : ℝ}
    (hlt : lo < hi)
    (hb : ∀ t ∈ Icc lo hi,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric t) C)
    (hA : ∀ t ∈ Icc lo hi, VectorConnectionBound q (S.family.metric t) B)
    (hR : ∀ t ∈ Icc lo hi, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc lo hi, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KS)
    (A : ℝ)
    (N : ∀ t : Icc lo hi, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc lo hi × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (Z : Icc lo hi × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0) : Prop :=
    let g := S.family.metric
    let K := Icc lo hi
    (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x)))) ∧
    Continuous (fun p => scalarH1ToL2 q (L p)) ∧
    @Measurable _ _ (borel _) (borel _) L ∧
    @Measurable _ _ (borel _) (borel _) Z ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0),
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      let b := scalarH1PosPart q (L (t, a) - k)
      ‖b‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let b := scalarH1PosPart q (L (t, a) - k)
      L (t, Z (t, (a, k))) = b ∧
      vectorMetricFamilyMass q g hb hA t a (Z (t, (a, k))) -
        scalarMetricFamilyMass q g hb t k b = scalarMetricFamilyMass q g hb t b b ∧
      scalarMetricFamilyEnergy q g hb t b b ≤
        vectorMetricFamilyEnergy q g hb hA t a (Z (t, (a, k))) -
          scalarMetricFamilyEnergy q g hb t k b ∧
      ∀ (a' : TensorH1Compl q 1 0) (k' : TensorH1Compl q 0 0),
        let b' := scalarH1PosPart q (L (t, a') - k')
        2 * (vectorMetricFamilyMass q g hb hA t (a' - a) (Z (t, (a, k))) -
          scalarMetricFamilyMass q g hb t (k' - k) b) ≤
            scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b) ∧
    (∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let β : K → TensorH1Compl q 0 0 := fun r =>
        scalarH1PosPart q (L (r, a) - k)
      let v : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
        TensorH1ComplToTensorL2 (g r) 1 0
          (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property) a)
      let w : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
        TensorH1ComplToTensorL2 (g r) 1 0
          (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property)
            (Z (r, (a, k))))
      let Q : K → ℝ := fun r =>
        -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
          vectorL2ScalarForm (g r) (hSc r r.property) (w r) (w r)
      (∀ (s t : K),
        IntervalIntegrable (fun r => Q (projIcc lo hi hlt.le r)) volume (s : ℝ) (t : ℝ) ∧
        scalarMetricFamilyMass q g hb t (β t) (β t) -
          scalarMetricFamilyMass q g hb s (β s) (β s) =
            ∫ r in (s : ℝ)..(t : ℝ), Q (projIcc lo hi hlt.le r)) ∧
      ∀ r : K,
        let κ := scalarH1ToL2 (g r) (scalarH1MetricEquiv q (g r) (hb r r.property) k)
        let b := scalarH1ToL2 (g r)
          (scalarH1MetricEquiv q (g r) (hb r r.property) (β r))
        Integrable (fun x => metricScalarAt (g r) x * (κ x * b x))
          (riemannianVolumeMeasure I M (g r)) ∧
        Q r = -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
          vectorL2ScalarForm (g r) (hSc r r.property) (v r) (w r) +
          ∫ x, metricScalarAt (g r) x * (κ x * b x)
            ∂riemannianVolumeMeasure I M (g r)) ∧
    (∀ (s t : K) (a a' : TensorH1Compl q 1 0) (k k' : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k' x) →
      let b := scalarH1PosPart q (L (s, a) - k)
      let b' := scalarH1PosPart q (L (t, a') - k')
      let b₀ := scalarH1PosPart q (L (t, a) - k)
      let z := Z (s, (a, k))
      let z' := Z (t, (a', k'))
      let mv := vectorMetricFamilyMass q g hb hA
      let ms := scalarMetricFamilyMass q g hb
      2 * (mv s a (z' - z) - ms s k (b' - b)) ≤
        (ms t b' b' - ms s b b) + (ms t b₀ b₀ - ms s b b) +
          2 * ((mv s a z' - mv t a z') - (ms s k b' - ms t k b')))

private lemma rev_mem {c T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    c - t ∈ Icc (c - T) c := by constructor <;> linarith [ht.1, ht.2]

private lemma reflected_projIcc {c T : ℝ} (hT : 0 < T) (r : ℝ) :
    projIcc (c - T) c (sub_lt_self c hT).le (c - r) =
      ⟨c - projIcc 0 T hT.le r, rev_mem (projIcc 0 T hT.le r).property⟩ := by
  apply Subtype.ext
  simp only [coe_projIcc, max_def, min_def]
  split_ifs <;> linarith

private def nativePairMass {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B : ℝ}
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (t : Icc (0 : ℝ) T) :
    (TensorH1Compl (S.family.metric c) 1 0 × TensorH1Compl (S.family.metric c) 0 0) →L[ℝ]
      (TensorH1Compl (S.family.metric c) 1 0 × TensorH1Compl (S.family.metric c) 0 0) →L[ℝ] ℝ :=
  (vectorMetricFamilyMass (S.family.metric c) (fun r => S.family.metric (c - r))
    (fun t ht => hb (c - t) (rev_mem ht))
    (fun t ht => hA (c - t) (rev_mem ht)) t).bilinearComp
      (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) +
  (scalarMetricFamilyMass (S.family.metric c) (fun r => S.family.metric (c - r))
    (fun t ht => hb (c - t) (rev_mem ht)) t).bilinearComp
      (ContinuousLinearMap.snd ℝ _ _) (ContinuousLinearMap.snd ℝ _ _)

private def quotientProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let pt := projIcc 0 T hT.le
    let τ : ℝ → Icc (c - T) c := fun t => ⟨c - pt t, rev_mem (pt t).property⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := nativePairMass S hb hA
    let V : ∀ t : Icc (c - T) c, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) :=
      fun t a => TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
    ∀ u : Lp X 2 (volume : Measure ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (u t).2 x) →
      let W : ℝ → X := fun t => (Z (τ t, u t),
        -scalarH1PosPart q (L (τ t, (u t).1) - (u t).2))
      let F : ℝ → ℝ := fun t =>
        -(-2 * vectorL2RicciForm (g (τ t)) (hR (τ t) (τ t).property)
            (V (τ t) (u t).1) (V (τ t) (Z (τ t, u t))) -
          vectorL2ScalarForm (g (τ t)) (hSc (τ t) (τ t).property)
            (V (τ t) (Z (τ t, u t))) (V (τ t) (Z (τ t, u t))))
      MemLp W 2 volume ∧ ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η →
        tsupport η ⊆ Ioo 0 T →
        (∀ᶠ h : ℝ in 𝓝[≠] 0,
          Integrable (fun t => η t * ((J (pt (t + h)) - J (pt t))
            (u t) (W (t + h)) / h)) volume) ∧
        Tendsto (fun h : ℝ => ∫ t,
          ‖η t * ((J (pt (t + h)) - J (pt t)) (u t) (W (t + h)) / h - F t)‖)
          (𝓝[≠] 0) (𝓝 0)

private def energyQuotientProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let pt := projIcc 0 T hT.le
    let τ : ℝ → Icc (c - T) c := fun t => ⟨c - pt t, rev_mem (pt t).property⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let V : ∀ t : Icc (c - T) c, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) :=
      fun t a => TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
    ∀ u : Lp X 2 (volume : Measure ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (u t).2 x) →
      let F : ℝ → ℝ := fun t =>
        -(-2 * vectorL2RicciForm (g (τ t)) (hR (τ t) (τ t).property)
            (V (τ t) (u t).1) (V (τ t) (Z (τ t, u t))) -
          vectorL2ScalarForm (g (τ t)) (hSc (τ t) (τ t).property)
            (V (τ t) (Z (τ t, u t))) (V (τ t) (Z (τ t, u t))))
      let G : ℝ × X → ℝ := fun p =>
        let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
        scalarMetricFamilyMass q g hb (τ p.1) b b
      ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
        (∀ᶠ h : ℝ in 𝓝[≠] 0,
          Integrable (fun t => η t * ((G (t + h, u t) - G (t, u t)) / h)) volume) ∧
        Tendsto (fun h : ℝ => ∫ t,
          ‖η t * ((G (t + h, u t) - G (t, u t)) / h - F t)‖)
          (𝓝[≠] 0) (𝓝 0)

private def correctionProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let pt := projIcc 0 T hT.le
    let τ : ℝ → Icc (c - T) c := fun t => ⟨c - pt t, rev_mem (pt t).property⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := nativePairMass S hb hA
    let V : ∀ t : Icc (c - T) c, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) :=
      fun t a => TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
    ∀ u : Lp X 2 (volume : Measure ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (u t).2 x) →
      let W : ℝ → X := fun t => (Z (τ t, u t),
        -scalarH1PosPart q (L (τ t, (u t).1) - (u t).2))
      let F : ℝ → ℝ := fun t =>
        -(-2 * vectorL2RicciForm (g (τ t)) (hR (τ t) (τ t).property)
            (V (τ t) (u t).1) (V (τ t) (Z (τ t, u t))) -
          vectorL2ScalarForm (g (τ t)) (hSc (τ t) (τ t).property)
            (V (τ t) (Z (τ t, u t))) (V (τ t) (Z (τ t, u t))))
      let G : ℝ × X → ℝ := fun p =>
        let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
        scalarMetricFamilyMass q g hb (τ p.1) b b
      Integrable F volume ∧ ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η →
        tsupport η ⊆ Ioo 0 T →
        Integrable (fun t => η t * F t) volume ∧
        (∀ᶠ h : ℝ in 𝓝[≠] 0,
          Integrable (fun t => η t * ((G (t + h, u t) - G (t, u t)) / h) -
            2 * (η t * ((J (pt (t + h)) - J (pt t)) (u t) (W (t + h)) / h))) volume) ∧
        Tendsto (fun h : ℝ => ∫ t,
          η t * ((G (t + h, u t) - G (t, u t)) / h) -
            2 * (η t * ((J (pt (t + h)) - J (pt t)) (u t) (W (t + h)) / h)))
          (𝓝[≠] 0) (𝓝 (-(∫ t, η t * F t)))

private def pointSecantProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let pt := projIcc 0 T hT.le
    let τ : ℝ → Icc (c - T) c := fun t => ⟨c - pt t, rev_mem (pt t).property⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := nativePairMass S hb hA
    let Zs : ℝ × X → X := fun p =>
      (Z (τ p.1, p.2), -scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2))
    let G : ℝ × X → ℝ := fun p =>
      let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
      scalarMetricFamilyMass q g hb (τ p.1) b b
    ∀ (s t : ℝ) (x y : X),
      (∀ᵐ z ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q x.2 z) →
      (∀ᵐ z ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q y.2 z) →
      2 * J (pt s) x (Zs (t, y) - Zs (s, x)) ≤
        (G (t, y) - G (s, x)) + (G (t, x) - G (s, x)) -
          2 * (J (pt t) - J (pt s)) x (Zs (t, y))

private def localizedSecantProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let pt := projIcc 0 T hT.le
    let τ : ℝ → Icc (c - T) c := fun t => ⟨c - pt t, rev_mem (pt t).property⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := nativePairMass S hb hA
    let Zs : ℝ × X → X := fun p =>
      (Z (τ p.1, p.2), -scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2))
    let G : ℝ × X → ℝ := fun p =>
      let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
      scalarMetricFamilyMass q g hb (τ p.1) b b
    ∀ u : Lp X 2 (volume : Measure ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (u t).2 x) →
      let W : ℝ → X := fun t => Zs (t, u t)
      let e : ℝ → ℝ := fun t => G (t, u t)
      let Cₑ : ℝ → ℝ → ℝ := fun h t =>
        (G (t + h, u t) - G (t, u t)) / h -
          2 * ((J (pt (t + h)) - J (pt t)) (u t) (W (t + h)) / h)
      ∀ η : ℝ → ℝ, HasCompactSupport η → tsupport η ⊆ Ioo (0 : ℝ) T →
        ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ tsupport η →
          2 * J (pt t) (u t) ((Icc (0 : ℝ) T).indicator W (t + h) -
            (Icc (0 : ℝ) T).indicator W t) ≤ e (t + h) - e t + h * Cₑ h t

private def energyCrossProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let pt := projIcc 0 T hT.le
    let τ : ℝ → Icc (c - T) c := fun t => ⟨c - pt t, rev_mem (pt t).property⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := nativePairMass S hb hA
    let Zs : ℝ × X → X := fun p =>
      (Z (τ p.1, p.2), -scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2))
    let G : ℝ × X → ℝ := fun p =>
      let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
      scalarMetricFamilyMass q g hb (τ p.1) b b
    (∀ (t : ℝ) (x : X),
      (∀ᵐ z ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q x.2 z) →
      J (pt t) x (Zs (t, x)) = G (t, x)) ∧
    ∀ u : Lp X 2 (volume : Measure ℝ), Integrable (fun t => G (t, u t)) volume


private def correctionInputProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let pt := projIcc 0 T hT.le
    let τ : ℝ → Icc (c - T) c := fun t => ⟨c - pt t, rev_mem (pt t).property⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := nativePairMass S hb hA
    let V : ∀ t : Icc (c - T) c, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) :=
      fun t a => TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
    ∀ u : Lp X 2 (volume : Measure ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (u t).2 x) →
      let W : ℝ → X := fun t => (Z (τ t, u t),
        -scalarH1PosPart q (L (τ t, (u t).1) - (u t).2))
      let F : ℝ → ℝ := fun t =>
        -(-2 * vectorL2RicciForm (g (τ t)) (hR (τ t) (τ t).property)
            (V (τ t) (u t).1) (V (τ t) (Z (τ t, u t))) -
          vectorL2ScalarForm (g (τ t)) (hSc (τ t) (τ t).property)
            (V (τ t) (Z (τ t, u t))) (V (τ t) (Z (τ t, u t))))
      let G : ℝ × X → ℝ := fun p =>
        let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
        scalarMetricFamilyMass q g hb (τ p.1) b b
      integratedData T (fun t => J (pt t)) G u W F

private def secantInputProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let pt := projIcc 0 T hT.le
    let τ : ℝ → Icc (c - T) c := fun t => ⟨c - pt t, rev_mem (pt t).property⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := nativePairMass S hb hA
    ∀ u : Lp X 2 (volume : Measure ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (u t).2 x) →
      let W : ℝ → X := fun t => (Z (τ t, u t),
        -scalarH1PosPart q (L (τ t, (u t).1) - (u t).2))
      let G : ℝ × X → ℝ := fun p =>
        let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
        scalarMetricFamilyMass q g hb (τ p.1) b b
      secantData T (fun t => J (pt t)) G u W

private def weakInputProperties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let pt := projIcc 0 T hT.le
    let τ : ℝ → Icc (c - T) c := fun t => ⟨c - pt t, rev_mem (pt t).property⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let J : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ := nativePairMass S hb hA
    let V : ∀ t : Icc (c - T) c, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) :=
      fun t a => TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
    ∀ u : Lp X 2 (volume : Measure ℝ),
      (∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (u t).2 x) →
      let W : ℝ → X := fun t => (Z (τ t, u t),
        -scalarH1PosPart q (L (τ t, (u t).1) - (u t).2))
      let F : ℝ → ℝ := fun t =>
        -(-2 * vectorL2RicciForm (g (τ t)) (hR (τ t) (τ t).property)
            (V (τ t) (u t).1) (V (τ t) (Z (τ t, u t))) -
          vectorL2ScalarForm (g (τ t)) (hSc (τ t) (τ t).property)
            (V (τ t) (Z (τ t, u t))) (V (τ t) (Z (τ t, u t))))
      let G : ℝ × X → ℝ := fun p =>
        let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
        scalarMetricFamilyMass q g hb (τ p.1) b b
      profileData T (fun t => J (pt t)) G u W F

private lemma get_pair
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
    ∃ R : Icc (0 : ℝ) T →
      (TensorH1Compl (S.family.metric c) 1 0 × TensorH1Compl (S.family.metric c) 0 0) →L[ℝ]
      (TensorH1Compl (S.family.metric c) 1 0 × TensorH1Compl (S.family.metric c) 0 0) →L[ℝ] ℝ,
      pairProperties S hT hb hA hR hSc R := by
  exact reversed_h1_pair_mass_variation S hS hT hKR hKS hreg hb hA hR hSc


private lemma signed_from_properties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (R : Icc (0 : ℝ) T →
      (TensorH1Compl (S.family.metric c) 1 0 × TensorH1Compl (S.family.metric c) 0 0) →L[ℝ]
      (TensorH1Compl (S.family.metric c) 1 0 ×
        TensorH1Compl (S.family.metric c) 0 0) →L[ℝ] ℝ)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hPair : pairProperties S hT (fun t ht => hb (c - t) (rev_mem ht))
      (fun t ht => hA (c - t) (rev_mem ht)) (fun t ht => hR (c - t) (rev_mem ht))
      (fun t ht => hSc (c - t) (rev_mem ht)) R)
    (hForward : forwardProperties S (S.family.metric c) (sub_lt_self c hT) hb hA hR hSc A N L Z) :
    let q := S.family.metric c
    let g := S.family.metric
    ∀ (r : Icc (0 : ℝ) T) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let t : Icc (c - T) c := ⟨c - r, rev_mem r.property⟩
      let b := scalarH1PosPart q (L (t, a) - k)
      let V := fun a => TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
      R r (a, k) (Z (t, (a, k)), -b) =
        -(-2 * vectorL2RicciForm (g t) (hR t t.property) (V a) (V (Z (t, (a, k)))) -
          vectorL2ScalarForm (g t) (hSc t t.property) (V (Z (t, (a, k)))) (V (Z (t, (a, k))))) := by
  intro q g
  unfold pairProperties at hPair
  unfold forwardProperties at hForward
  intro r a k hk t b V
  have hN := hForward.1
  have hL := hForward.2.2.2.2.1
  have ht := hForward.2.2.2.2.2.2.1 t a k hk
  have hh := signed_h1_pair_mass_rate q (g t) (hb t t.property) (hA t t.property)
    (hR t t.property) (hSc t t.property) (N t) (hN t).1 (hN t).2
    (fun a => L (t, a)) (hL t) (R r) (fun x y => (hPair.1 r x y).2)
    a (Z (t, (a, k))) k ht.1 ht.2.1
  convert hh.2 using 1
  ring

private lemma quotient_from_properties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (R : Icc (0 : ℝ) T →
      (TensorH1Compl (S.family.metric c) 1 0 × TensorH1Compl (S.family.metric c) 0 0) →L[ℝ]
      (TensorH1Compl (S.family.metric c) 1 0 ×
        TensorH1Compl (S.family.metric c) 0 0) →L[ℝ] ℝ)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hPair : pairProperties S hT (fun t ht => hb (c - t) (rev_mem ht))
      (fun t ht => hA (c - t) (rev_mem ht)) (fun t ht => hR (c - t) (rev_mem ht))
      (fun t ht => hSc (c - t) (rev_mem ht)) R)
    (hForward : forwardProperties S (S.family.metric c) (sub_lt_self c hT) hb hA hR hSc A N L Z) :
    quotientProperties S hT hb hA hR hSc L Z := by
  have hsg := signed_from_properties S hT hb hA hR hSc R A N L Z hPair hForward
  unfold pairProperties at hPair
  unfold forwardProperties at hForward
  unfold quotientProperties
  intro q g pt τ X J V u hpos W F
  have hτ : Continuous τ := by fun_prop
  have hu₁ : MemLp (fun t => (u t).1) 2 volume :=
    (ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)).comp_memLp u
  have hu₂ : MemLp (fun t => (u t).2) 2 volume :=
    (ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)).comp_memLp u
  have hW : MemLp W 2 volume := (moving_vector_excess_memLp q L Z
    hForward.2.2.1 hForward.2.2.2.1 hForward.2.2.2.2.2.1
    volume τ hτ.measurable (fun t => (u t).1) (fun t => (u t).2) hu₁ hu₂).2.2
  have hf : (fun t => R (pt t) (u t) (W t)) =ᵐ[volume] F := by
    filter_upwards [hpos] with t ht
    exact hsg (pt t) (u t).1 (u t).2 ht
  obtain ⟨B₀, hB₀, hbound, hLip⟩ := hPair.2.2.2.1
  have hraw := raw_mass_quotient hT J R hPair.2.1 (zero_le_one.trans hB₀)
    (fun t x y => (hbound t x y).2) hLip hPair.2.2.1
  refine ⟨hW, ?_⟩
  intro η hη hηc hηs
  obtain ⟨hi, ht⟩ := hraw η hη hηc hηs u W (Lp.memLp u) hW
  refine ⟨hi, ?_⟩
  apply ht.congr'
  filter_upwards with h
  apply integral_congr_ae
  filter_upwards [hf] with t ht
  rw [ht]

private def totalizedRateData {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let V : ∀ t : Icc (c - T) c, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) :=
      fun t a => TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
    let F₀ : ℝ × X → ℝ := fun p =>
      let t := projIcc (c - T) c (sub_lt_self c hT).le p.1
      let w := V t (Z (t, (p.2.1, scalarH1PosPart q p.2.2)));
      -2 * vectorL2RicciForm (g t) (hR t t.property) (V t p.2.1) w -
        vectorL2ScalarForm (g t) (hSc t t.property) w w
    let G₀ : ℝ × X → ℝ := fun p =>
      let t := projIcc (c - T) c (sub_lt_self c hT).le p.1
      let b := scalarH1PosPart q (L (t, p.2.1) - scalarH1PosPart q p.2.2)
      scalarMetricFamilyMass q g hb t b b
    (∀ k : TensorH1Compl q 0 0,
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
        scalarH1PosPart q k = k) ∧
    ∃ J₀ : ℝ, 0 ≤ J₀ ∧ @Measurable _ _ (borel _) (borel _) F₀ ∧
      (∀ t, F₀ (t, 0) = 0) ∧
      (∀ t x y, |F₀ (t, x) - F₀ (t, y)| ≤ J₀ * (‖x‖ + ‖y‖) * dist x y) ∧
      ∀ a b : ℝ, a ∈ Icc (c - T) c → b ∈ Icc (c - T) c → ∀ x : X,
        G₀ (b, x) - G₀ (a, x) = ∫ r in a..b, F₀ (r, x)

private lemma get_totalized_rate_data {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hForward : forwardProperties S (S.family.metric c) (sub_lt_self c hT) hb hA hR hSc A N L Z) :
    totalizedRateData S hT hb hA hR hSc L Z := by
  unfold totalizedRateData
  intro q g X V F₀ G₀
  unfold forwardProperties at hForward
  have hN := hForward.1
  have hL := hForward.2.2.2.2.1
  have htest := hForward.2.2.2.2.2.2.1
  have hFTC := hForward.2.2.2.2.2.2.2.1
  obtain ⟨J₀, hJ₀, hm, hzero, hinc, hpos, _hQ⟩ :=
    moving_vector_excess_curvature_superposition S hS (S.family.metric c)
      (sub_lt_self c hT) hKD hb hA hKR hKR hR hSc N hN L hL Z hForward.2.2.2.1
      (fun t a k hk => ⟨(htest t a k hk).1, (htest t a k hk).2.1⟩)
  have hFt (a b : ℝ) (ha : a ∈ Icc (c - T) c) (hb' : b ∈ Icc (c - T) c) (x : X) :
      G₀ (b, x) - G₀ (a, x) = ∫ r in a..b, F₀ (r, x) := by
    have hk : ∀ᵐ y ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (scalarH1PosPart q x.2) y := by
      filter_upwards [scalarH1PosPart_scalar q x.2] with y hy
      rw [hy]
      exact le_max_right _ _
    simpa only [G₀, F₀, V, projIcc_of_mem (sub_lt_self c hT).le ha,
      projIcc_of_mem (sub_lt_self c hT).le hb'] using
      ((hFTC x.1 (scalarH1PosPart q x.2) hk).1 ⟨a, ha⟩ ⟨b, hb'⟩).2
  exact ⟨hpos, J₀, hJ₀, hm, hzero, hinc, hFt⟩

private lemma energy_from_data {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hd : totalizedRateData S hT hb hA hR hSc L Z) :
    energyQuotientProperties S hT hb hA hR hSc L Z := by
  unfold energyQuotientProperties
  intro q g pt τ X V u hnonneg F G η hη hηc hηs
  let F₀ : ℝ × X → ℝ := fun p =>
    let t := projIcc (c - T) c (sub_lt_self c hT).le p.1
    let w := V t (Z (t, (p.2.1, scalarH1PosPart q p.2.2)));
    -2 * vectorL2RicciForm (g t) (hR t t.property) (V t p.2.1) w -
      vectorL2ScalarForm (g t) (hSc t t.property) w w
  let G₀ : ℝ × X → ℝ := fun p =>
    let t := projIcc (c - T) c (sub_lt_self c hT).le p.1
    let b := scalarH1PosPart q (L (t, p.2.1) - scalarH1PosPart q p.2.2)
    scalarMetricFamilyMass q g hb t b b
  obtain ⟨hpos, J₀, hJ₀, hm, hzero, hinc, hFt⟩ := hd
  let : MeasurableSpace X := borel _
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨_hFm, _hFzero, _hFbound, _hRftc, hRlim⟩ :=
    reflected_quadratic_time_quotient G₀ F₀
      (hm.mono OpensMeasurableSpace.borel_le le_rfl) hJ₀ hzero hinc c T hFt
  obtain ⟨hi, hl⟩ := hRlim η hη hηc hηs u
  have hclock (r : ℝ) : projIcc (c - T) c (sub_lt_self c hT).le (c - r) = τ r :=
    reflected_projIcc hT r
  have he (h : ℝ) :
      (fun t => η t * ((G₀ (c - (t + h), u t) - G₀ (c - t, u t)) / h)) =ᵐ[volume]
        fun t => η t * ((G (t + h, u t) - G (t, u t)) / h) := by
    filter_upwards [hnonneg] with t ht
    have hk : scalarH1PosPart q (u t).2 = (u t).2 := hpos (u t).2 ht
    dsimp only [G₀, G]
    rw [hclock (t + h), hclock t, hk]
  have hf : (fun t => -F₀ (c - t, u t)) =ᵐ[volume] F := by
    filter_upwards [hnonneg] with t ht
    have hk : scalarH1PosPart q (u t).2 = (u t).2 := hpos (u t).2 ht
    dsimp only [F₀, F]
    rw [hclock t, hk]
  exact weighted_quotient_congr η _ _ _ _ he hf hi hl

private lemma correction_from_properties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (R : Icc (0 : ℝ) T →
      (TensorH1Compl (S.family.metric c) 1 0 × TensorH1Compl (S.family.metric c) 0 0) →L[ℝ]
      (TensorH1Compl (S.family.metric c) 1 0 ×
        TensorH1Compl (S.family.metric c) 0 0) →L[ℝ] ℝ)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hPair : pairProperties S hT (fun t ht => hb (c - t) (rev_mem ht))
      (fun t ht => hA (c - t) (rev_mem ht)) (fun t ht => hR (c - t) (rev_mem ht))
      (fun t ht => hSc (c - t) (rev_mem ht)) R)
    (hForward : forwardProperties S (S.family.metric c) (sub_lt_self c hT) hb hA hR hSc A N L Z) :
    correctionProperties S hT hb hA hR hSc L Z := by
  have hsg := signed_from_properties S hT hb hA hR hSc R A N L Z hPair hForward
  have hmass := quotient_from_properties S hT hb hA hR hSc R A N L Z hPair hForward
  have hd := get_totalized_rate_data S hS hT hKR hKD hb hA hR hSc A N L Z hForward
  have henergy := energy_from_data S hT hb hA hR hSc L Z hd
  unfold pairProperties at hPair
  unfold correctionProperties
  intro q g pt τ X J V u hpos W F G
  obtain ⟨hW, hmassLim⟩ := hmass u hpos
  have hf : (fun t => R (pt t) (u t) (W t)) =ᵐ[volume] F := by
    filter_upwards [hpos] with t ht
    exact hsg (pt t) (u t).1 (u t).2 ht
  obtain ⟨B₀, _hB₀, hbound, _hLip⟩ := hPair.2.2.2.1
  have hFi : Integrable F volume := (native_rate_integrable R hPair.2.1
    (fun t x y => (hbound t x y).2) pt (continuous_projIcc (h := hT.le))
      u W (Lp.memLp u) hW).congr hf
  refine ⟨hFi, ?_⟩
  intro η hη hηc hηs
  have hweight := compact_weight_integrable hFi hη hηc
  obtain ⟨hUi, hUl⟩ := henergy u hpos η hη hηc hηs
  obtain ⟨hVi, hVl⟩ := hmassLim η hη hηc hηs
  refine ⟨hweight, ?_⟩
  apply integrated_two_quotient_correction volume _ _ (fun t => η t * F t) hweight hUi hVi
  · convert hUl using 1
    funext h
    apply integral_congr_ae
    filter_upwards with t
    congr 1
    ring
  · convert hVl using 1
    funext h
    apply integral_congr_ae
    filter_upwards with t
    congr 1
    ring

private lemma point_secant_from_properties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hForward : forwardProperties S (S.family.metric c) (sub_lt_self c hT) hb hA hR hSc A N L Z) :
    pointSecantProperties S hT hb hA L Z := by
  unfold forwardProperties at hForward
  have hsec := hForward.2.2.2.2.2.2.2.2.1
  unfold pointSecantProperties
  intro q g pt τ X J Zs G s t x y hx hy
  have hs := hsec (τ s) (τ t) x.1 y.1 x.2 y.2 hx hy
  exact signed_pair_secant
    (vectorMetricFamilyMass q g hb hA (τ s)) (vectorMetricFamilyMass q g hb hA (τ t))
    (scalarMetricFamilyMass q g hb (τ s)) (scalarMetricFamilyMass q g hb (τ t))
    x.1 (Z (τ s, x)) (Z (τ t, y)) x.2
    (scalarH1PosPart q (L (τ s, x.1) - x.2))
    (scalarH1PosPart q (L (τ t, y.1) - y.2))
    (scalarH1PosPart q (L (τ t, x.1) - x.2)) hs

private lemma localize_point_secant {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hpoint : pointSecantProperties S hT hb hA L Z) :
    localizedSecantProperties S hT hb hA L Z := by
  unfold localizedSecantProperties
  intro q g pt τ X J Zs G u hu W e Cₑ η hηc hηs
  exact localized_two_time_secant (fun t => J (pt t)) G Zs
    (fun x => ∀ᵐ z ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q x.2 z)
    (fun s _hs t _ht x y hx hy => hpoint s t x y hx hy) u hu η hηc hηs

private lemma energy_cross_from_properties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hForward : forwardProperties S (S.family.metric c) (sub_lt_self c hT) hb hA hR hSc A N L Z) :
    energyCrossProperties S hT hb hA L Z := by
  unfold forwardProperties at hForward
  have htest := hForward.2.2.2.2.2.2.1
  have hEnergy := hForward.2.2.2.2.2.2.2.2.2
  unfold energyCrossProperties
  intro q g pt τ X J Zs G
  refine ⟨?_, ?_⟩
  · intro t x hx
    exact signed_pair_cross (vectorMetricFamilyMass q g hb hA (τ t))
      (scalarMetricFamilyMass q g hb (τ t)) x.1 (Z (τ t, x)) x.2
      (scalarH1PosPart q (L (τ t, x.1) - x.2)) (htest (τ t) x.1 x.2 hx).2.1
  · intro u
    obtain ⟨Bₑ, _hBₑ, hbE, _hrest⟩ := hEnergy.2
    have hτ : Continuous τ := by fun_prop
    exact quadratic_energy_integrable _ hEnergy.1 hbE τ hτ u (Lp.memLp u)

private lemma correction_inputs_from_properties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hC : correctionProperties S hT hb hA hR hSc L Z) :
    correctionInputProperties S hT hb hA hR hSc L Z := by
  unfold correctionInputProperties
  intro q g pt τ X J V u hu W F G
  exact integrated_data_of T (fun t => J (pt t)) G u W F (hC u hu).2

private lemma secant_inputs_from_properties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hSec : localizedSecantProperties S hT hb hA L Z) :
    secantInputProperties S hT hb hA L Z := by
  unfold secantInputProperties
  intro q g pt τ X J u hu W G η hηc hηs
  filter_upwards [hSec u hu η hηc hηs] with h hh
  filter_upwards [hh] with t ht
  intro hts
  exact ht hts

private lemma weak_inputs_from_properties {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hQ : quotientProperties S hT hb hA hR hSc L Z)
    (hE : energyCrossProperties S hT hb hA L Z)
    (hCo : correctionInputProperties S hT hb hA hR hSc L Z)
    (hSi : secantInputProperties S hT hb hA L Z) :
    weakInputProperties S hT hb hA hR hSc L Z := by
  unfold weakInputProperties
  intro q g pt τ X J V u hu W F G
  refine ⟨(hQ u hu).1, hE.2 u, ?_, hCo u hu, hSi u hu⟩
  filter_upwards [hu] with t ht
  exact hE.1 t (u t) ht



private lemma get_integrated_inputs {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hForward : forwardProperties S (S.family.metric c) (sub_lt_self c hT) hb hA hR hSc A N L Z) :
    weakInputProperties S hT hb hA hR hSc L Z ∧
      correctionProperties S hT hb hA hR hSc L Z := by
  obtain ⟨Rmass, hPair⟩ := get_pair S hS hT hKR hKR
    (fun t ht => hKD (rev_mem ht))
    (fun t ht => hb (c - t) (rev_mem ht))
    (fun t ht => hA (c - t) (rev_mem ht))
    (fun t ht => hR (c - t) (rev_mem ht))
    (fun t ht => hSc (c - t) (rev_mem ht))
  have hQ := quotient_from_properties S hT hb hA hR hSc Rmass A N L Z hPair hForward
  have hCo := correction_from_properties S hS hT hKR hKD hb hA hR hSc
    Rmass A N L Z hPair hForward
  have hE := energy_cross_from_properties S hT hb hA hR hSc A N L Z hForward
  have hPoint := point_secant_from_properties S hT hb hA hR hSc A N L Z hForward
  have hSec := localize_point_secant S hT hb hA L Z hPoint
  have hCi := correction_inputs_from_properties S hT hb hA hR hSc L Z hCo
  have hSi := secant_inputs_from_properties S hT hb hA L Z hSec
  exact ⟨weak_inputs_from_properties S hT hb hA hR hSc L Z hQ hE hCi hSi, hCo⟩

private lemma core_integrated_inputs {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hA1 : 1 ≤ A)
    (hCore : shortForwardProperties S (S.family.metric c) (sub_lt_self c hT) hb hA hR hSc A N L Z) :
    weakInputProperties S hT hb hA hR hSc L Z ∧
      correctionProperties S hT hb hA hR hSc L Z := by
  obtain ⟨hN, hLc, hLm, hZm, hL, hbound, htest, hFTC, hsec⟩ := hCore
  have hEnergy := same_energy_transport_data (S.family.metric c) S.family.metric
    (sub_lt_self c hT) hS.smoothMetric hKD hb L hLc (zero_le_one.trans hA1)
    (fun t a k => (le_add_of_nonneg_right (sq_nonneg ‖Z (t, (a, k))‖)).trans (hbound t a k))
  have hForward : forwardProperties S (S.family.metric c) (sub_lt_self c hT)
      hb hA hR hSc A N L Z :=
    ⟨hN, hLc, hLm, hZm, hL, hbound, htest, hFTC, hsec, hEnergy⟩
  exact get_integrated_inputs S hS hT hKR hKD hb hA hR hSc A N L Z hForward

private def relativeTimeInputPacket {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
 : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let K := Icc (c - T) c
    let pt := projIcc 0 T hT.le
    let τ : ℝ → K := fun r =>
      ⟨c - pt r, sub_le_sub_left (pt r).property.2 c, sub_le_self c (pt r).property.1⟩
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
    let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
    let J : ℝ → X →L[ℝ] X →L[ℝ] ℝ := fun r =>
      (vectorMetricFamilyMass q g hb hA (τ r)).bilinearComp iv iv +
        (scalarMetricFamilyMass q g hb (τ r)).bilinearComp is is
    let V : ∀ t : K, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) := fun t a =>
      TensorH1ComplToTensorL2 (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
    ∀ u : Lp X 2 (volume : Measure ℝ),
      (∀ᵐ r ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
        0 ≤ scalarH1ToL2 q (u r).2 x) →
      let W : ℝ → X := fun r =>
        (Z (τ r, u r), -scalarH1PosPart q (L (τ r, (u r).1) - (u r).2))
      let G : ℝ × X → ℝ := fun p =>
        let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
        scalarMetricFamilyMass q g hb (τ p.1) b b
      let Eₑ : ℝ → ℝ := fun r => G (r, u r)
      let F : ℝ → ℝ := fun r =>
        -(-2 * vectorL2RicciForm (g (τ r)) (hR (τ r) (τ r).property)
            (V (τ r) (u r).1) (V (τ r) (Z (τ r, u r))) -
          vectorL2ScalarForm (g (τ r)) (hSc (τ r) (τ r).property)
            (V (τ r) (Z (τ r, u r))) (V (τ r) (Z (τ r, u r))))
      let Cₑ : ℝ → ℝ → ℝ := fun h r =>
        (G (r + h, u r) - G (r, u r)) / h -
          2 * ((J (r + h) - J r) (u r) (W (r + h)) / h)
      MemLp W 2 volume ∧ Integrable Eₑ volume ∧ Integrable F volume ∧
        ((fun r => J r (u r) (W r)) =ᵐ[volume] Eₑ) ∧
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
          tsupport η ⊆ Ioo (0 : ℝ) T →
          Integrable (fun r => η r * F r) volume ∧
          (∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun r => η r * Cₑ h r) volume) ∧
          Tendsto (fun h : ℝ => ∫ r, η r * Cₑ h r)
            (𝓝[≠] 0) (𝓝 (-(∫ r, η r * F r))) ∧
          (∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ r ∂(volume : Measure ℝ),
            r ∈ tsupport η →
              2 * J r (u r) ((Icc (0 : ℝ) T).indicator W (r + h) -
                (Icc (0 : ℝ) T).indicator W r) ≤
                  Eₑ (r + h) - Eₑ r + h * Cₑ h r)

private lemma expanded_time_inputs {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B KR : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hinputs : weakInputProperties S hT hb hA hR hSc L Z)
    (hcorrection : correctionProperties S hT hb hA hR hSc L Z) :
    relativeTimeInputPacket S hT hb hA hR hSc L Z := by
  unfold relativeTimeInputPacket
  intro q g K pt τ X iv is J V u hu W G Eₑ F Cₑ
  have hp := hinputs u hu
  change MemLp W 2 volume ∧ Integrable Eₑ volume ∧
    ((fun r => J r (u r) (W r)) =ᵐ[volume] Eₑ) ∧
    correctionData T J G u W F at hp
  have hc := hcorrection u hu
  have hFi : Integrable F volume := hc.1
  refine ⟨hp.1, hp.2.1, hFi, hp.2.2.1, ?_⟩
  intro η hη hηc hηs
  have hweight : Integrable (fun r => η r * F r) volume :=
    compact_weight_integrable hFi hη.continuous hηc
  obtain ⟨hi, hl⟩ := hp.2.2.2.1 η hη hηc hηs
  have he (h r : ℝ) : η r * Cₑ h r =
      η r * ((G (r + h, u r) - G (r, u r)) / h) -
        2 * (η r * ((J (r + h) - J r) (u r) (W (r + h)) / h)) := by
    dsimp only [Cₑ]
    ring
  refine ⟨hweight, ?_, ?_, hp.2.2.2.2 η hηc hηs⟩
  · filter_upwards [hi] with h hh
    exact hh.congr (Eventually.of_forall (fun r => (he h r).symm))
  · simpa only [he] using hl

private lemma core_expanded_time_inputs {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S)
    {c T C B KR : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M)
      (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KR)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hA1 : 1 ≤ A)
    (hCore : shortForwardProperties S (S.family.metric c) (sub_lt_self c hT) hb hA hR hSc A N L Z) :
    relativeTimeInputPacket S hT hb hA hR hSc L Z := by
  obtain ⟨hinputs, hcorrection⟩ := core_integrated_inputs S hS hT hKR hKD
    hb hA hR hSc A N L Z hA1 hCore
  exact expanded_time_inputs S hT hb hA hR hSc L Z hinputs hcorrection

private def baseProfilePacket
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B R : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ R * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ R)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
 : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let K := Icc (c - T) c
    (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x)))) ∧
    Continuous (fun p => scalarH1ToL2 q (L p)) ∧
    @Measurable _ _ (borel _) (borel _) L ∧
    @Measurable _ _ (borel _) (borel _) Z ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0),
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      let b := scalarH1PosPart q (L (t, a) - k)
      ‖b‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let b := scalarH1PosPart q (L (t, a) - k)
      L (t, Z (t, (a, k))) = b ∧
      vectorMetricFamilyMass q g hb hA t a (Z (t, (a, k))) -
        scalarMetricFamilyMass q g hb t k b = scalarMetricFamilyMass q g hb t b b ∧
      scalarMetricFamilyEnergy q g hb t b b ≤
        vectorMetricFamilyEnergy q g hb hA t a (Z (t, (a, k))) -
          scalarMetricFamilyEnergy q g hb t k b ∧
      ∀ (a' : TensorH1Compl q 1 0) (k' : TensorH1Compl q 0 0),
        let b' := scalarH1PosPart q (L (t, a') - k')
        2 * (vectorMetricFamilyMass q g hb hA t (a' - a) (Z (t, (a, k))) -
          scalarMetricFamilyMass q g hb t (k' - k) b) ≤
            scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b) ∧
    (∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let β : K → TensorH1Compl q 0 0 := fun r =>
        scalarH1PosPart q (L (r, a) - k)
      let v : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
        TensorH1ComplToTensorL2 (g r) 1 0
          (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property) a)
      let w : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
        TensorH1ComplToTensorL2 (g r) 1 0
          (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property)
            (Z (r, (a, k))))
      let Q : K → ℝ := fun r =>
        -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
          vectorL2ScalarForm (g r) (hSc r r.property) (w r) (w r)
      (∀ (s t : K),
        IntervalIntegrable (fun r => Q (projIcc (c - T) c (sub_lt_self c hT).le r))
          volume (s : ℝ) (t : ℝ) ∧
        scalarMetricFamilyMass q g hb t (β t) (β t) -
          scalarMetricFamilyMass q g hb s (β s) (β s) =
            ∫ r in (s : ℝ)..(t : ℝ), Q (projIcc (c - T) c (sub_lt_self c hT).le r)) ∧
      ∀ r : K,
        let κ := scalarH1ToL2 (g r) (scalarH1MetricEquiv q (g r) (hb r r.property) k)
        let b := scalarH1ToL2 (g r)
          (scalarH1MetricEquiv q (g r) (hb r r.property) (β r))
        Integrable (fun x => metricScalarAt (g r) x * (κ x * b x))
          (riemannianVolumeMeasure I M (g r)) ∧
        Q r = -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
          vectorL2ScalarForm (g r) (hSc r r.property) (v r) (w r) +
          ∫ x, metricScalarAt (g r) x * (κ x * b x)
            ∂riemannianVolumeMeasure I M (g r)) ∧
    (∀ (s t : K) (a a' : TensorH1Compl q 1 0) (k k' : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k' x) →
      let b := scalarH1PosPart q (L (s, a) - k)
      let b' := scalarH1PosPart q (L (t, a') - k')
      let b₀ := scalarH1PosPart q (L (t, a) - k)
      let z := Z (s, (a, k))
      let z' := Z (t, (a', k'))
      let mv := vectorMetricFamilyMass q g hb hA
      let ms := scalarMetricFamilyMass q g hb
      2 * (mv s a (z' - z) - ms s k (b' - b)) ≤
        (ms t b' b' - ms s b b) + (ms t b₀ b₀ - ms s b b) +
          2 * ((mv s a z' - mv t a z') - (ms s k b' - ms t k b'))) ∧
    (∀ (U : TopologicalSpace.Opens M) (t : K)
      (a d : TensorH1Compl q 1 0) (k h : TensorH1Compl q 0 0),
      d ∈ vectorRelativeFormDomain q (U : Set M) →
      h ∈ scalarRelativeFormDomain q (U : Set M) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        0 ≤ scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ∧
        scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ≤
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x ∧
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) x ≤
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x) →
      let b := scalarH1PosPart q (L (t, a - d) - (k - h))
      b ∈ scalarRelativeFormDomain q (U : Set M) ∧
        Z (t, (a - d, k - h)) ∈ vectorRelativeFormDomain q (U : Set M)) ∧
    (∀ {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K),
      Measurable τ → ∀ (U : TopologicalSpace.Opens M)
        (a d : Ω → TensorH1Compl q 1 0) (k h : Ω → TensorH1Compl q 0 0),
      MemLp a 2 μ → MemLp d 2 μ → MemLp k 2 μ → MemLp h 2 μ →
      (∀ᵐ r ∂μ, d r ∈ vectorRelativeFormDomain q (U : Set M) ∧
        h r ∈ scalarRelativeFormDomain q (U : Set M)) →
      (∀ᵐ r ∂μ, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (τ r)),
        0 ≤ scalarH1ToL2 (g (τ r))
          (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ∧
        scalarH1ToL2 (g (τ r))
          (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ≤
          scalarH1ToL2 (g (τ r))
            (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x ∧
        N (τ r) (TensorH1ComplToTensorL2 (g (τ r)) 1 0
          (vectorH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property)
            (hA (τ r) (τ r).property) (a r))) x ≤
          scalarH1ToL2 (g (τ r))
            (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x) →
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      let β := fun r => scalarH1PosPart q (L (τ r, a r - d r) - (k r - h r))
      let W := fun r => (Z (τ r, (a r - d r, k r - h r)), -β r)
      MemLp W 2 μ ∧
        ∀ᵐ r ∂μ, ∃ v s,
          (vectorOpenH1Isometry q U v, scalarOpenH1Isometry q U s) = W r)

private def enrichedTimePacket
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B R : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ R * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ R)
    (A : ℝ)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
 : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let K := Icc (c - T) c
    (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x)))) ∧
    Continuous (fun p => scalarH1ToL2 q (L p)) ∧
    @Measurable _ _ (borel _) (borel _) L ∧
    @Measurable _ _ (borel _) (borel _) Z ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0),
      scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      let b := scalarH1PosPart q (L (t, a) - k)
      ‖b‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) ∧
    (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let b := scalarH1PosPart q (L (t, a) - k)
      L (t, Z (t, (a, k))) = b ∧
      vectorMetricFamilyMass q g hb hA t a (Z (t, (a, k))) -
        scalarMetricFamilyMass q g hb t k b = scalarMetricFamilyMass q g hb t b b ∧
      scalarMetricFamilyEnergy q g hb t b b ≤
        vectorMetricFamilyEnergy q g hb hA t a (Z (t, (a, k))) -
          scalarMetricFamilyEnergy q g hb t k b ∧
      ∀ (a' : TensorH1Compl q 1 0) (k' : TensorH1Compl q 0 0),
        let b' := scalarH1PosPart q (L (t, a') - k')
        2 * (vectorMetricFamilyMass q g hb hA t (a' - a) (Z (t, (a, k))) -
          scalarMetricFamilyMass q g hb t (k' - k) b) ≤
            scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b) ∧
    (∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      let β : K → TensorH1Compl q 0 0 := fun r =>
        scalarH1PosPart q (L (r, a) - k)
      let v : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
        TensorH1ComplToTensorL2 (g r) 1 0
          (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property) a)
      let w : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
        TensorH1ComplToTensorL2 (g r) 1 0
          (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property)
            (Z (r, (a, k))))
      let Q : K → ℝ := fun r =>
        -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
          vectorL2ScalarForm (g r) (hSc r r.property) (w r) (w r)
      (∀ (s t : K),
        IntervalIntegrable (fun r => Q (projIcc (c - T) c (sub_lt_self c hT).le r))
          volume (s : ℝ) (t : ℝ) ∧
        scalarMetricFamilyMass q g hb t (β t) (β t) -
          scalarMetricFamilyMass q g hb s (β s) (β s) =
            ∫ r in (s : ℝ)..(t : ℝ), Q (projIcc (c - T) c (sub_lt_self c hT).le r)) ∧
      ∀ r : K,
        let κ := scalarH1ToL2 (g r) (scalarH1MetricEquiv q (g r) (hb r r.property) k)
        let b := scalarH1ToL2 (g r)
          (scalarH1MetricEquiv q (g r) (hb r r.property) (β r))
        Integrable (fun x => metricScalarAt (g r) x * (κ x * b x))
          (riemannianVolumeMeasure I M (g r)) ∧
        Q r = -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
          vectorL2ScalarForm (g r) (hSc r r.property) (v r) (w r) +
          ∫ x, metricScalarAt (g r) x * (κ x * b x)
            ∂riemannianVolumeMeasure I M (g r)) ∧
    (∀ (s t : K) (a a' : TensorH1Compl q 1 0) (k k' : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k' x) →
      let b := scalarH1PosPart q (L (s, a) - k)
      let b' := scalarH1PosPart q (L (t, a') - k')
      let b₀ := scalarH1PosPart q (L (t, a) - k)
      let z := Z (s, (a, k))
      let z' := Z (t, (a', k'))
      let mv := vectorMetricFamilyMass q g hb hA
      let ms := scalarMetricFamilyMass q g hb
      2 * (mv s a (z' - z) - ms s k (b' - b)) ≤
        (ms t b' b' - ms s b b) + (ms t b₀ b₀ - ms s b b) +
          2 * ((mv s a z' - mv t a z') - (ms s k b' - ms t k b'))) ∧
    (∀ (U : TopologicalSpace.Opens M) (t : K)
      (a d : TensorH1Compl q 1 0) (k h : TensorH1Compl q 0 0),
      d ∈ vectorRelativeFormDomain q (U : Set M) →
      h ∈ scalarRelativeFormDomain q (U : Set M) →
      (∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
        0 ≤ scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ∧
        scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ≤
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x ∧
        N t (TensorH1ComplToTensorL2 (g t) 1 0
          (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) x ≤
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x) →
      let b := scalarH1PosPart q (L (t, a - d) - (k - h))
      b ∈ scalarRelativeFormDomain q (U : Set M) ∧
        Z (t, (a - d, k - h)) ∈ vectorRelativeFormDomain q (U : Set M)) ∧
    (∀ {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K),
      Measurable τ → ∀ (U : TopologicalSpace.Opens M)
        (a d : Ω → TensorH1Compl q 1 0) (k h : Ω → TensorH1Compl q 0 0),
      MemLp a 2 μ → MemLp d 2 μ → MemLp k 2 μ → MemLp h 2 μ →
      (∀ᵐ r ∂μ, d r ∈ vectorRelativeFormDomain q (U : Set M) ∧
        h r ∈ scalarRelativeFormDomain q (U : Set M)) →
      (∀ᵐ r ∂μ, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (τ r)),
        0 ≤ scalarH1ToL2 (g (τ r))
          (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ∧
        scalarH1ToL2 (g (τ r))
          (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ≤
          scalarH1ToL2 (g (τ r))
            (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x ∧
        N (τ r) (TensorH1ComplToTensorL2 (g (τ r)) 1 0
          (vectorH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property)
            (hA (τ r) (τ r).property) (a r))) x ≤
          scalarH1ToL2 (g (τ r))
            (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x) →
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      let β := fun r => scalarH1PosPart q (L (τ r, a r - d r) - (k r - h r))
      let W := fun r => (Z (τ r, (a r - d r, k r - h r)), -β r)
      MemLp W 2 μ ∧
        ∀ᵐ r ∂μ, ∃ v s,
          (vectorOpenH1Isometry q U v, scalarOpenH1Isometry q U s) = W r) ∧
    relativeTimeInputPacket S hT hb hA hR hSc L Z

private def nativeTimeConclusion
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B R : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ R * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ R) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let K := Icc (c - T) c
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
        (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
        (Z : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0),
        enrichedTimePacket.{uΩ, _, _, _} S hT hb hA hR hSc A N L Z

private lemma enrich_profile_packet {p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ p₁₁ q : Prop}
    (h : p₁ ∧ p₂ ∧ p₃ ∧ p₄ ∧ p₅ ∧ p₆ ∧ p₇ ∧ p₈ ∧ p₉ ∧ p₁₀ ∧ p₁₁)
    (hq : (p₁ ∧ p₂ ∧ p₃ ∧ p₄ ∧ p₅ ∧ p₆ ∧ p₇ ∧ p₈ ∧ p₉) → q) :
    p₁ ∧ p₂ ∧ p₃ ∧ p₄ ∧ p₅ ∧ p₆ ∧ p₇ ∧ p₈ ∧ p₉ ∧ p₁₀ ∧ p₁₁ ∧ q := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁,
    hq ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩⟩

private def nativeBaseConclusion
    (S : SolutionOn (I := I) (M := M) D)
    {c T C B R : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ R * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ R) : Prop :=
    let q := S.family.metric c
    let g := S.family.metric
    let K := Icc (c - T) c
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
        (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
        (Z : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0),
        baseProfilePacket.{uΩ, _, _, _} S hT hb hA hR hSc A N L Z

private lemma get_native_base_conclusion
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B R : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR0 : 0 ≤ R)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ R * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ R) :
    nativeBaseConclusion.{uΩ, _, _, _} S hT hb hA hR hSc := by
  exact exists_native_relative_excess_profiles (E := E) (I := I) (M := M) S hS
    (S.family.metric c) (sub_lt_self c hT) hKD hb hA hR0 hR0 hR hSc

private lemma enrich_native_time_packet
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B R : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR0 : 0 ≤ R)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ R * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ R)
    (A : ℝ) (hA1 : 1 ≤ A)
    (N : ∀ t : Icc (c - T) c, TensorL2 1 0 (S.family.metric t) →
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric t)))
    (L : Icc (c - T) c × TensorH1Compl (S.family.metric c) 1 0 →
      TensorH1Compl (S.family.metric c) 0 0)
    (Z : Icc (c - T) c × (TensorH1Compl (S.family.metric c) 1 0 ×
      TensorH1Compl (S.family.metric c) 0 0) → TensorH1Compl (S.family.metric c) 1 0)
    (hpacket : baseProfilePacket.{uΩ, _, _, _} S hT hb hA hR hSc A N L Z) :
    enrichedTimePacket.{uΩ, _, _, _} S hT hb hA hR hSc A N L Z := by
  unfold enrichedTimePacket
  intro q g K
  apply enrich_profile_packet hpacket
  intro hCore
  have htime := core_expanded_time_inputs S hS hT hR0 hKD hb hA hR hSc A N L Z hA1 hCore
  exact htime

private lemma upgrade_native_time_conclusion
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B R : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR0 : 0 ≤ R)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ R * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ R)
    (hp : nativeBaseConclusion.{uΩ, _, _, _} S hT hb hA hR hSc) :
    nativeTimeConclusion.{uΩ, _, _, _} S hT hb hA hR hSc := by
  unfold nativeTimeConclusion
  intro q g K
  obtain ⟨A, hA1, N, L, Z, hpacket⟩ := hp
  refine ⟨A, hA1, N, L, Z, ?_⟩
  have htime := enrich_native_time_packet S hS hT hKD hb hA hR0 hR hSc A hA1 N L Z hpacket
  exact htime


/-- The same admitted relative tests have the actual two-sided weighted time inputs. -/
theorem exists_native_relative_excess_time_inputs
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B R : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ t ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c) (S.family.metric t) C)
    (hA : ∀ t ∈ Icc (c - T) c, VectorConnectionBound (S.family.metric c) (S.family.metric t) B)
    (hR0 : 0 ≤ R)
    (hR : ∀ t ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ R * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ R) :
    let q := S.family.metric c
    let g := S.family.metric
    let K := Icc (c - T) c
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
        (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
        (Z : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0),
        (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
          N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
            (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
              (reconstructVectorField (g t) S x)))) ∧
        Continuous (fun p => scalarH1ToL2 q (L p)) ∧
        @Measurable _ _ (borel _) (borel _) L ∧
        @Measurable _ _ (borel _) (borel _) Z ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0),
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
            N t (TensorH1ComplToTensorL2 (g t) 1 0
              (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          let b := scalarH1PosPart q (L (t, a) - k)
          ‖b‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          let b := scalarH1PosPart q (L (t, a) - k)
          L (t, Z (t, (a, k))) = b ∧
          vectorMetricFamilyMass q g hb hA t a (Z (t, (a, k))) -
            scalarMetricFamilyMass q g hb t k b = scalarMetricFamilyMass q g hb t b b ∧
          scalarMetricFamilyEnergy q g hb t b b ≤
            vectorMetricFamilyEnergy q g hb hA t a (Z (t, (a, k))) -
              scalarMetricFamilyEnergy q g hb t k b ∧
          ∀ (a' : TensorH1Compl q 1 0) (k' : TensorH1Compl q 0 0),
            let b' := scalarH1PosPart q (L (t, a') - k')
            2 * (vectorMetricFamilyMass q g hb hA t (a' - a) (Z (t, (a, k))) -
              scalarMetricFamilyMass q g hb t (k' - k) b) ≤
                scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b) ∧
        (∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          let β : K → TensorH1Compl q 0 0 := fun r =>
            scalarH1PosPart q (L (r, a) - k)
          let v : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
            TensorH1ComplToTensorL2 (g r) 1 0
              (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property) a)
          let w : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
            TensorH1ComplToTensorL2 (g r) 1 0
              (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property)
                (Z (r, (a, k))))
          let Q : K → ℝ := fun r =>
            -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
              vectorL2ScalarForm (g r) (hSc r r.property) (w r) (w r)
          (∀ (s t : K),
            IntervalIntegrable (fun r => Q (projIcc (c - T) c (sub_lt_self c hT).le r))
              volume (s : ℝ) (t : ℝ) ∧
            scalarMetricFamilyMass q g hb t (β t) (β t) -
              scalarMetricFamilyMass q g hb s (β s) (β s) =
                ∫ r in (s : ℝ)..(t : ℝ), Q (projIcc (c - T) c (sub_lt_self c hT).le r)) ∧
          ∀ r : K,
            let κ := scalarH1ToL2 (g r) (scalarH1MetricEquiv q (g r) (hb r r.property) k)
            let b := scalarH1ToL2 (g r)
              (scalarH1MetricEquiv q (g r) (hb r r.property) (β r))
            Integrable (fun x => metricScalarAt (g r) x * (κ x * b x))
              (riemannianVolumeMeasure I M (g r)) ∧
            Q r = -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
              vectorL2ScalarForm (g r) (hSc r r.property) (v r) (w r) +
              ∫ x, metricScalarAt (g r) x * (κ x * b x)
                ∂riemannianVolumeMeasure I M (g r)) ∧
        (∀ (s t : K) (a a' : TensorH1Compl q 1 0) (k k' : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k' x) →
          let b := scalarH1PosPart q (L (s, a) - k)
          let b' := scalarH1PosPart q (L (t, a') - k')
          let b₀ := scalarH1PosPart q (L (t, a) - k)
          let z := Z (s, (a, k))
          let z' := Z (t, (a', k'))
          let mv := vectorMetricFamilyMass q g hb hA
          let ms := scalarMetricFamilyMass q g hb
          2 * (mv s a (z' - z) - ms s k (b' - b)) ≤
            (ms t b' b' - ms s b b) + (ms t b₀ b₀ - ms s b b) +
              2 * ((mv s a z' - mv t a z') - (ms s k b' - ms t k b'))) ∧
        (∀ (U : TopologicalSpace.Opens M) (t : K)
          (a d : TensorH1Compl q 1 0) (k h : TensorH1Compl q 0 0),
          d ∈ vectorRelativeFormDomain q (U : Set M) →
          h ∈ scalarRelativeFormDomain q (U : Set M) →
          (∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
            0 ≤ scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ∧
            scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) h) x ≤
              scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x ∧
            N t (TensorH1ComplToTensorL2 (g t) 1 0
              (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)) x ≤
              scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) k) x) →
          let b := scalarH1PosPart q (L (t, a - d) - (k - h))
          b ∈ scalarRelativeFormDomain q (U : Set M) ∧
            Z (t, (a - d, k - h)) ∈ vectorRelativeFormDomain q (U : Set M)) ∧
        (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K),
          Measurable τ → ∀ (U : TopologicalSpace.Opens M)
            (a d : Ω → TensorH1Compl q 1 0) (k h : Ω → TensorH1Compl q 0 0),
          MemLp a 2 μ → MemLp d 2 μ → MemLp k 2 μ → MemLp h 2 μ →
          (∀ᵐ r ∂μ, d r ∈ vectorRelativeFormDomain q (U : Set M) ∧
            h r ∈ scalarRelativeFormDomain q (U : Set M)) →
          (∀ᵐ r ∂μ, ∀ᵐ x ∂riemannianVolumeMeasure I M (g (τ r)),
            0 ≤ scalarH1ToL2 (g (τ r))
              (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ∧
            scalarH1ToL2 (g (τ r))
              (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (h r)) x ≤
              scalarH1ToL2 (g (τ r))
                (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x ∧
            N (τ r) (TensorH1ComplToTensorL2 (g (τ r)) 1 0
              (vectorH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property)
                (hA (τ r) (τ r).property) (a r))) x ≤
              scalarH1ToL2 (g (τ r))
                (scalarH1MetricEquiv q (g (τ r)) (hb (τ r) (τ r).property) (k r)) x) →
          let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
          let β := fun r => scalarH1PosPart q (L (τ r, a r - d r) - (k r - h r))
          let W := fun r => (Z (τ r, (a r - d r, k r - h r)), -β r)
          MemLp W 2 μ ∧
            ∀ᵐ r ∂μ, ∃ v s,
              (vectorOpenH1Isometry q U v, scalarOpenH1Isometry q U s) = W r) ∧
        let pt := projIcc 0 T hT.le
        let τ : ℝ → K := fun r =>
          ⟨c - pt r, sub_le_sub_left (pt r).property.2 c, sub_le_self c (pt r).property.1⟩
        let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
        let iv := ContinuousLinearMap.fst ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
        let is := ContinuousLinearMap.snd ℝ (TensorH1Compl q 1 0) (TensorH1Compl q 0 0)
        let J : ℝ → X →L[ℝ] X →L[ℝ] ℝ := fun r =>
          (vectorMetricFamilyMass q g hb hA (τ r)).bilinearComp iv iv +
            (scalarMetricFamilyMass q g hb (τ r)).bilinearComp is is
        let V : ∀ t : K, TensorH1Compl q 1 0 → TensorL2 1 0 (g t) := fun t a =>
          TensorH1ComplToTensorL2 (g t) 1 0
            (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)
        ∀ u : Lp X 2 (volume : Measure ℝ),
          (∀ᵐ r ∂(volume : Measure ℝ), ∀ᵐ x ∂riemannianVolumeMeasure I M q,
            0 ≤ scalarH1ToL2 q (u r).2 x) →
          let W : ℝ → X := fun r =>
            (Z (τ r, u r), -scalarH1PosPart q (L (τ r, (u r).1) - (u r).2))
          let G : ℝ × X → ℝ := fun p =>
            let b := scalarH1PosPart q (L (τ p.1, p.2.1) - p.2.2)
            scalarMetricFamilyMass q g hb (τ p.1) b b
          let Eₑ : ℝ → ℝ := fun r => G (r, u r)
          let F : ℝ → ℝ := fun r =>
            -(-2 * vectorL2RicciForm (g (τ r)) (hR (τ r) (τ r).property)
                (V (τ r) (u r).1) (V (τ r) (Z (τ r, u r))) -
              vectorL2ScalarForm (g (τ r)) (hSc (τ r) (τ r).property)
                (V (τ r) (Z (τ r, u r))) (V (τ r) (Z (τ r, u r))))
          let Cₑ : ℝ → ℝ → ℝ := fun h r =>
            (G (r + h, u r) - G (r, u r)) / h -
              2 * ((J (r + h) - J r) (u r) (W (r + h)) / h)
          MemLp W 2 volume ∧ Integrable Eₑ volume ∧ Integrable F volume ∧
            ((fun r => J r (u r) (W r)) =ᵐ[volume] Eₑ) ∧
            ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
              tsupport η ⊆ Ioo (0 : ℝ) T →
              Integrable (fun r => η r * F r) volume ∧
              (∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (fun r => η r * Cₑ h r) volume) ∧
              Tendsto (fun h : ℝ => ∫ r, η r * Cₑ h r)
                (𝓝[≠] 0) (𝓝 (-(∫ r, η r * F r))) ∧
              (∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ r ∂(volume : Measure ℝ),
                r ∈ tsupport η →
                  2 * J r (u r) ((Icc (0 : ℝ) T).indicator W (r + h) -
                    (Icc (0 : ℝ) T).indicator W r) ≤
                      Eₑ (r + h) - Eₑ r + h * Cₑ h r) := by
  exact upgrade_native_time_conclusion S hS hT hKD hb hA hR0 hR hSc
    (get_native_base_conclusion S hS hT hKD hb hA hR0 hR hSc)

end DifferentialGeometry.PDE.RicciFlow
