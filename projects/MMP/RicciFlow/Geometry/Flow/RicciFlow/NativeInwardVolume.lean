/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInwardGraph

/-! # Ordinary product measure for the inward graph problem -/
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
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
/-- On each fixed compact support the coordinate and Haar integrals have
the same integrability and compare with constants independent of the test. -/
def nativeInwardVolumeComparison {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (h : SmoothRiemannianMetric 𝓘(ℝ, X) X) : Prop :=
  letI : MeasurableSpace X := borel X
  let μ := riemannianVolumeMeasure 𝓘(ℝ, X) X h
  ∀ m : Measure X, m.IsAddHaarMeasure → ∀ K : Set X, IsCompact K →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : Set X, MeasurableSet S →
      ∀ a : X → ℝ, (∀ z, 0 ≤ a z) → Function.support a ⊆ K →
        (IntegrableOn a S μ → IntegrableOn a S m ∧ (∫ z in S, a z ∂m) ≤ C * ∫ z in S, a z ∂μ) ∧
        (IntegrableOn a S m → IntegrableOn a S μ ∧ (∫ z in S, a z ∂μ) ≤ C * ∫ z in S, a z ∂m)

/-- Keep the physical differential expressions and vary only the measure. -/
def nativeInwardMeasureDensity (n : ℕ) [MeasurableSpace (ℝ × EuclideanSpace ℝ (Fin n))]
    (m : Measure (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  let H := {z : X | 0 < z.1}
  ∀ h : SmoothRiemannianMetric 𝓘(ℝ, X) X,
    let ν := m.restrict H
    let T := fun (w : X → ℝ) z => w z ^ 2 + normGradSqFun h w z
    let G := fun (w : X → ℝ) z => T w z + laplacian (LeviCivita h) h w z ^ 2
    ∀ O L : Set X, IsOpen O → IsCompact L → L ⊆ O →
    ∀ F : X → ℝ, tsupport F ⊆ L → ContDiffOn ℝ ∞ F H → (∀ z ∉ H, F z = 0) →
      Integrable (G F) ν →
      (∃ v : ℕ → X → ℝ, (∀ j, ContDiff ℝ ∞ (v j) ∧ tsupport (v j) ⊆ L ∩ H) ∧
        (∀ j, Integrable (T (F - v j)) ν) ∧
        Tendsto (fun j => ∫ z, T (F - v j) z ∂ν) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → ∃ w : X → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ O ∧ (∀ z, z.1 = 0 → w z = 0) ∧ Integrable (G (w - F)) ν ∧
        (∫ z, G (w - F) z ∂ν) ≤ ε

/-- Return from ordinary product measure to the metric volume for the same trials. -/
def nativeInwardVolumeContract (n : ℕ) : Prop :=
  nativeInwardMeasureDensity n volume → nativeInwardGraphDensity n

open scoped ENNReal

section Comparison
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

private lemma identity_density (h : SmoothRiemannianMetric 𝓘(ℝ, X) X) :
    ∃ a : X → ℝ, Continuous a ∧ (∀ z, 0 < a z) ∧
      riemannianVolumeMeasure 𝓘(ℝ, X) X h =
        (modelHaar (E := X)).withDensity (fun z => ENNReal.ofReal (a z)) := by
  let Φ := (Diffeomorph.refl 𝓘(ℝ, X) X 1).toPartialDiffeomorph
  refine ⟨paramDensity h Φ, continuousOn_univ.mp (paramDensity_contOn h Φ),
    fun z => paramDensity_pos h Φ (mem_univ z), ?_⟩
  ext1 S hs
  rw [withDensity_apply _ hs]
  have hvol := riemannianVolumeMeasure_image_param_eq h Φ hs (subset_univ S)
  change riemannianVolumeMeasure 𝓘(ℝ, X) X h (id '' S) = _ at hvol
  rw [image_id] at hvol
  exact hvol

private lemma haar_density (m : Measure X) [m.IsAddHaarMeasure] :
    ∃ b : X → ℝ, Continuous b ∧ (∀ z, 0 < b z) ∧
      m = (modelHaar (E := X)).withDensity (fun z => ENNReal.ofReal (b z)) := by
  let r := Measure.addHaarScalarFactor m (modelHaar (E := X))
  have hr : 0 < r := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨fun _ => (r : ℝ), continuous_const, fun _ => hr, ?_⟩
  rw [withDensity_const, ENNReal.ofReal_coe_nnreal]
  exact m.isAddLeftInvariant_eq_smul (modelHaar (E := X))

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
private lemma density_order {a b : X → ℝ} {K : Set X} (hk : IsCompact K)
    (ha : Continuous a) (hb : Continuous b) (hp : ∀ z, 0 < b z) :
    ∃ D : ℝ, ∀ z ∈ K, a z ≤ D * b z := by
  obtain ⟨D, hD⟩ := hk.bddAbove_image (ha.div hb (fun z => (hp z).ne')).continuousOn
  exact ⟨D, fun z hz => (div_le_iff₀ (hp z)).mp (hD (mem_image_of_mem _ hz))⟩

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
private lemma density_le (m : Measure X) {K : Set X} (hk : MeasurableSet K)
    {a b : X → ℝ} {C : ℝ} (hc : 0 ≤ C) (hab : ∀ z ∈ K, a z ≤ C * b z) :
    (m.withDensity (fun z => ENNReal.ofReal (a z))).restrict K ≤
      ENNReal.ofReal C • (m.withDensity (fun z => ENNReal.ofReal (b z))).restrict K := by
  rw [restrict_withDensity hk, restrict_withDensity hk,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hk] with z hz
  change ENNReal.ofReal (a z) ≤ ENNReal.ofReal C * ENNReal.ofReal (b z)
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (hab z hz)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
private lemma supported_order {μ ν : Measure X} {K S : Set X}
    (hk : MeasurableSet K) (hs : MeasurableSet S) {C : ℝ} (hc : 0 ≤ C)
    (hle : μ.restrict K ≤ ENNReal.ofReal C • ν.restrict K)
    {a : X → ℝ} (ha : ∀ z, 0 ≤ a z) (ht : Function.support a ⊆ K) (hi : IntegrableOn a S ν) :
    IntegrableOn a S μ ∧ (∫ z in S, a z ∂μ) ≤ C * ∫ z in S, a z ∂ν := by
  have he := Measure.restrict_mono_measure hle S
  rw [Measure.restrict_smul, Measure.restrict_restrict hs, Measure.restrict_restrict hs,
    inter_comm S K, ← Measure.restrict_restrict hk, ← Measure.restrict_restrict hk] at he
  have hi' : Integrable a (ENNReal.ofReal C • (ν.restrict S).restrict K) :=
    (hi.integrable.restrict (s := K)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrableOn_iff_integrable_of_support_subset ht).mp (hi'.mono_measure he), ?_⟩
  have hb := integral_mono_measure he (Eventually.of_forall ha) hi'
  have hz (z : X) (hz : z ∉ K) := Function.notMem_support.mp (mt (@ht z) hz)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hb
  exact hb

/-- On a fixed compact support, both directions of volume comparison hold
with one constant. The Riemannian density comes from the identity chart. -/
theorem native_inward_volume_compare (h : SmoothRiemannianMetric 𝓘(ℝ, X) X) :
    nativeInwardVolumeComparison h := by
  unfold nativeInwardVolumeComparison
  intro μ m hm K hk
  obtain ⟨a, ha, hp, he⟩ := identity_density h
  obtain ⟨b, hb, hq, hf⟩ := haar_density m
  obtain ⟨D, hd⟩ := density_order hk ha hb hq
  obtain ⟨E, he'⟩ := density_order hk hb ha hp
  let C := max 1 (max D E)
  have hc : 1 ≤ C := le_max_left _ _
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have h₁ : m.restrict K ≤ ENNReal.ofReal C • μ.restrict K := by
    unfold μ
    rw [he, hf]
    apply density_le _ hk.measurableSet hc'
    intro z hz
    exact (he' z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_right D E).trans (le_max_right _ _)) (hp z).le)
  have h₂ : μ.restrict K ≤ ENNReal.ofReal C • m.restrict K := by
    unfold μ
    rw [he, hf]
    apply density_le _ hk.measurableSet hc'
    intro z hz
    exact (hd z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_left D E).trans (le_max_right _ _)) (hq z).le)
  exact ⟨C, hc, fun _ hs _ hn ht =>
    ⟨supported_order hk.measurableSet hs hc' h₁ hn ht,
      supported_order hk.measurableSet hs hc' h₂ hn ht⟩⟩

end Comparison

open private both_zero sub_support from RicciFlow.Geometry.Flow.RicciFlow.NativeInwardGraph

private lemma haar_inward (n : ℕ) [mX : MeasurableSpace (ℝ × EuclideanSpace ℝ (Fin n))]
    [hb : BorelSpace (ℝ × EuclideanSpace ℝ (Fin n))]
    (m : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [hm : m.IsAddHaarMeasure]
    (hd : nativeInwardMeasureDensity n m) : nativeInwardGraphDensity n := by
  have he := hb.measurable_eq
  subst mX
  unfold nativeInwardGraphDensity
  intro X H h ν T G O L ho hl hs F hL hF hz hi hv ε hε
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have hh : MeasurableSet H := (isOpen_lt continuous_const continuous_fst).measurableSet
  let μ := m.restrict H
  obtain ⟨K, hk, hLK, hKO⟩ := exists_compact_between hl ho hs
  have hlk := hLK.trans interior_subset
  obtain ⟨C, hc, hc'⟩ := native_inward_volume_compare h m hm K hk
  have hp : 0 < C := zero_lt_one.trans_le hc
  have ht (u : X → ℝ) (hu : tsupport u ⊆ K) := hc' H hh (T u)
    (fun z => add_nonneg (sq_nonneg _) (normGradSqFun_nonneg h u z))
    (fun z hz' => Classical.byContradiction fun hz'' =>
      hz' (both_zero h (f := u) (fun he => hz'' (hu he))).1)
  have hg (u : X → ℝ) (hu : tsupport u ⊆ K) := hc' H hh (G u)
    (fun z => add_nonneg (add_nonneg (sq_nonneg _) (normGradSqFun_nonneg h u z)) (sq_nonneg _))
    (fun z hz' => Classical.byContradiction fun hz'' =>
      hz' (both_zero h (f := u) (fun he => hz'' (hu he))).2)
  obtain ⟨v, hv', hvi, hvl⟩ := hv
  have hb' (j : ℕ) := (ht (F - v j)
    (sub_support (hL.trans hlk) (((hv' j).2.trans inter_subset_left).trans hlk))).1 (hvi j)
  have hlim : Tendsto (fun j => ∫ z, T (F - v j) z ∂μ) atTop (𝓝 0) := by
    have h := hvl.const_mul C
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun j => integral_nonneg (fun z => add_nonneg (sq_nonneg _)
        (normGradSqFun_nonneg _ _ z))) (fun j => (hb' j).2)
  obtain ⟨w, hw, hwc, hwk, hwz, hwi, hwe⟩ :=
    hd h (interior K) L isOpen_interior hl hLK F hL hF hz
      ((hg F (hL.trans hlk)).1 hi).1
      ⟨v, hv', fun j => (hb' j).1, hlim⟩ (ε / C) (div_pos hε hp)
  obtain ⟨hwint, hwle⟩ := (hg (w - F)
    (sub_support (hwk.trans interior_subset) (hL.trans hlk))).2 hwi
  refine ⟨w, hw, hwc, (hwk.trans interior_subset).trans hKO, hwz, hwint, hwle.trans ?_⟩
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hp).mp hwe)

/-- Take the usual product measure, keeping the same physical operators
and zero-value boundary condition. -/
theorem native_inward_volume (n : ℕ) : nativeInwardVolumeContract n :=
  haar_inward n ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n))))

end DifferentialGeometry.PDE.RicciFlow
end
