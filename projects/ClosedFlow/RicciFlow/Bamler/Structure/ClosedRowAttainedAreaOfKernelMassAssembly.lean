/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMassChildren

/-! # Uniform attained area from kernel mass, over three analytic children

Bamler III (arXiv:2009.03243v2), Proposition 17.3; good-fiber note,
"Set `S = G₁₁ + G₂₂`" through "`|K_t| ≥ κ = 2md² > 0`".

Proved here: the weight bounds `w ≤ 1` and `w ≥ 2/49` near the identity Gram
matrix, the mass `μ_t(O) ≥ (2/49)(m₀ - η)` for every open neighborhood `O` of
the attained slice, the slice area from the planar translation lemma, and the
outer-measure Fubini assembly. The assembly
`closedRowAttainedAreaOfKernelMass_of_children` rests on the three statements of
`ClosedRowAttainedAreaOfKernelMassChildren`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Integral
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M :=
  borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

section Row
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Gram weight is at most one. -/
theorem closedRowGramWeight_le_one (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) :
    closedRowGramWeight X y t x ≤ 1 := by
  have h0 : 0 ≤ closedRowGram X y t 0 0 x := metric_inner_self_nonneg _ _ _
  have h1 : 0 ≤ closedRowGram X y t 1 1 x := metric_inner_self_nonneg _ _ _
  have hs : closedRowGram X y t 0 1 x = closedRowGram X y t 1 0 x :=
    (X.data.S.base.metric t).symm x _ _
  unfold closedRowGramWeight
  rw [hs, div_le_one (by positivity)]
  nlinarith [sq_nonneg (closedRowGram X y t 1 0 x), mul_nonneg h0 h1]

/-- Near the identity Gram matrix the weight is at least `2/49`. -/
theorem two_div_49_le_closedRowGramWeight (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M)
    (hx : ∀ a b : Fin 2,
      |closedRowGram X y t a b x - (if a = b then 1 else 0)| ≤ 1 / 4) :
    2 / 49 ≤ closedRowGramWeight X y t x := by
  have hne : ¬ ((0 : Fin 2) = 1) := by decide
  have hne' : ¬ ((1 : Fin 2) = 0) := by decide
  have h00 := hx 0 0
  have h11 := hx 1 1
  have h01 := hx 0 1
  have h10 := hx 1 0
  rw [ite_eq_left rfl] at h00 h11
  rw [ite_eq_right hne, sub_zero] at h01
  rw [ite_eq_right hne', sub_zero] at h10
  replace h00 := abs_le.1 h00
  replace h11 := abs_le.1 h11
  unfold closedRowGramWeight
  rw [le_div_iff₀ (by nlinarith)]
  set p := closedRowGram X y t 0 0 x
  set q := closedRowGram X y t 1 1 x
  set r := closedRowGram X y t 0 1 x
  set s := closedRowGram X y t 1 0 x
  have hpq : 9 / 16 ≤ p * q := by nlinarith
  have hrs : r * s ≤ 1 / 16 := by
    have hr : |r| ≤ 1 / 4 := h01
    have hs : |s| ≤ 1 / 4 := h10
    have : |r * s| ≤ 1 / 16 := by
      rw [abs_mul]; nlinarith [abs_nonneg r, abs_nonneg s]
    exact (abs_le.1 this).2
  have hS : (1 + p + q) ^ 2 ≤ 49 / 4 := by nlinarith
  nlinarith

/-- A band time of a late row. -/
theorem mem_band_of_mem_Ioo {δ t : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (ht : t ∈ Ioo (-2 : ℝ) (-1)) :
    t ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
  have hi : 4 ≤ δ⁻¹ := (le_inv_comm₀ (by norm_num) hδ).2
    (by rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]; exact hδ4)
  simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The plane map of the coordinates at a band time is continuous. -/
theorem closedRow_plane_continuous {X : ClosedUnitRicciSource.{u} E} {δ : ℝ}
    {y : Fin 2 → ℝ → X.data.M → ℝ}
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t : ℝ} (ht : t ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)) :
    Continuous fun x => (y 0 t x, y 1 t x) :=
  (splitting_component_contMDiff (hy.smooth 0) ht).continuous.prodMk
    (splitting_component_contMDiff (hy.smooth 1) ht).continuous

/-- The conjugate measure at a band time of a late row is a probability. -/
theorem closedRowConjugate_isProbability {X : ClosedUnitRicciSource.{u} E} {δ : ℝ}
    (htime : X.time = 0) (hstart : X.kernelStart ≤ splittingStart 0 δ 1)
    {t : ℝ} (ht : t ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)) (hδ : 0 < δ) :
    IsProbabilityMeasure (closedRowConjugate X t) := by
  have hK := X.isKernel
  rw [htime] at hK
  have hend : splittingEnd 0 δ 1 ≤ 0 := by
    simp only [splittingEnd, one_pow, mul_one, zero_sub]; linarith
  exact hK.isProbabilityMeasure_conjugate (hstart.trans ht.1) (ht.2.trans hend) le_rfl _

/-- At one good time of a late row, the attained slice has area at least
`m d² / 4`, `m = (2/49)(m₀ - η)`, `d = m / (4 (C + 1))`. -/
theorem closedRow_slice_area {X : ClosedUnitRicciSource.{u} E} {δ : ℝ}
    {y : Fin 2 → ℝ → X.data.M → ℝ} (htime : X.time = 0) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hstart : X.kernelStart ≤ splittingStart 0 δ 1)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) (-1)) {F₀ m₀ η C : ℝ} (hη0 : 0 ≤ η) (hη : η < m₀)
    (hC : 0 ≤ C)
    (hmass : ENNReal.ofReal m₀ ≤ conjugateKernelMeasure X.data.S.base.metric X.kernel
      0 X.data.basepoint t {x | y 0 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
        y 1 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
        kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤ F₀})
    {N : Set X.data.M} (hN : MeasurableSet N)
    (hNν : closedRowConjugate X t N ≤ ENNReal.ofReal η)
    (hNg : ∀ x ∉ N, ∀ a b : Fin 2,
      |closedRowGram X y t a b x - (if a = b then 1 else 0)| ≤ 1 / 4)
    (hder : ∀ ψ, IsPlanarUnitTest ψ → ∀ v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)),
      |∫ z, fderiv ℝ ψ z v ∂closedRowWeightedPushforward X y t| ≤ C) :
    ENNReal.ofReal (2 / 49 * (m₀ - η) / 4 * (2 / 49 * (m₀ - η) / (4 * (C + 1))) ^ 2) ≤
      (volume.prod volume) (Prod.mk t ⁻¹' closedRowAttainedSet X y F₀) := by
  have hband := mem_band_of_mem_Ioo hδ hδ4 ht
  have hprob := closedRowConjugate_isProbability htime hstart hband hδ
  have hYc := closedRow_plane_continuous hy hband
  have hYm : Measurable fun x => (y 0 t x, y 1 t x) := hYc.measurable
  set ν := closedRowConjugate X t
  set w : X.data.M → ℝ≥0∞ := fun x => ENNReal.ofReal (closedRowGramWeight X y t x)
  set μ := closedRowWeightedPushforward X y t
  have hμ : ∀ O : Set (ℝ × ℝ), MeasurableSet O →
      μ O = ∫⁻ x in (fun x => (y 0 t x, y 1 t x)) ⁻¹' O, w x ∂ν := by
    intro O hO
    change ((ν.withDensity w).map fun x => (y 0 t x, y 1 t x)) O = _
    rw [Measure.map_apply hYm hO, withDensity_apply _ (hYm hO)]
  have hμuniv : μ univ ≤ 1 := by
    rw [hμ univ MeasurableSet.univ, preimage_univ, Measure.restrict_univ]
    calc ∫⁻ x, w x ∂ν ≤ ∫⁻ _x, 1 ∂ν :=
          lintegral_mono fun x => ENNReal.ofReal_le_one.2 (closedRowGramWeight_le_one X y t x)
      _ = 1 := by rw [lintegral_const, one_mul, measure_univ]
  have hfin : IsFiniteMeasure μ := ⟨hμuniv.trans_lt ENNReal.one_lt_top⟩
  have hm : 0 < 2 / 49 * (m₀ - η) := by nlinarith
  rw [← Measure.volume_eq_prod]
  refine le_volume_of_planar_translation hμuniv hC hm
    (fun ψ hψ h => planar_translate_sub_le_two (fun ψ hψ => hder ψ hψ (1, 0) (by simp))
      (fun ψ hψ => hder ψ hψ (0, 1) (by simp)) hψ h) ?_
  intro O hO hAO
  rw [hμ O hO.measurableSet]
  set Q := {x | y 0 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ y 1 t x ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
    kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x ≤ F₀}
  set P := (fun x => (y 0 t x, y 1 t x)) ⁻¹' O
  have hP : MeasurableSet P := hYm hO.measurableSet
  have hQP : Q ⊆ P := by
    intro x hx
    apply hAO
    refine ⟨ht, ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      ⟨by linarith [hx.2.1.1], by linarith [hx.2.1.2]⟩, x, rfl, rfl, hx.2.2⟩
  have hQ : ν Q ≤ ν (P ∩ Nᶜ) + ν N := by
    calc ν Q ≤ ν ((P ∩ Nᶜ) ∪ N) := measure_mono fun x hx => by
          by_cases hxN : x ∈ N
          · exact Or.inr hxN
          · exact Or.inl ⟨hQP hx, hxN⟩
      _ ≤ _ := measure_union_le _ _
  have hPN : ENNReal.ofReal (m₀ - η) ≤ ν (P ∩ Nᶜ) := by
    have h1 : ENNReal.ofReal m₀ ≤ ν (P ∩ Nᶜ) + ENNReal.ofReal η :=
      hmass.trans (hQ.trans (add_le_add le_rfl hNν))
    rw [ENNReal.ofReal_sub _ hη0]
    exact tsub_le_iff_right.2 h1
  calc ENNReal.ofReal (2 / 49 * (m₀ - η))
      = ENNReal.ofReal (2 / 49) * ENNReal.ofReal (m₀ - η) :=
        ENNReal.ofReal_mul (by norm_num)
    _ ≤ ENNReal.ofReal (2 / 49) * ν (P ∩ Nᶜ) := by gcongr
    _ = ∫⁻ _x in P ∩ Nᶜ, ENNReal.ofReal (2 / 49) ∂ν := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in P ∩ Nᶜ, w x ∂ν :=
        setLIntegral_mono' (hP.inter hN.compl) fun x hx =>
          ENNReal.ofReal_le_ofReal (two_div_49_le_closedRowGramWeight X y t x (hNg x hx.2))
    _ ≤ ∫⁻ x in P, w x ∂ν := lintegral_mono_set inter_subset_left

end Row

/-- The attained-area theorem from kernel mass, over the three analytic children. -/
theorem closedRowAttainedAreaOfKernelMass_of_children
    (hgram : ClosedRowGramGoodTimesStatement.{u, uE})
    (hload : ClosedRowDerivativeLoadGoodTimesStatement.{u, uE})
    (hibp : ClosedRowWeightedPushforwardDerivativeStatement.{u, uE}) :
    ClosedRowAttainedAreaOfKernelMassStatement.{u, uE} := by
  intro E _ _ _ hdim A X δ y htime hδ hδ0 hstart hreg hent hy hstatic F₀ m₀ hm₀ hT
  set η := min (1 / 8 : ℝ) (m₀ / 4) with hη_def
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hηm : η < m₀ := (min_le_right _ _).trans_lt (by linarith)
  have hG1 := hgram E hdim A X δ y htime hδ hδ0 hstart hreg hent hy hstatic η hη0
  obtain ⟨C, hG2⟩ := hload E hdim A X δ y htime hδ hδ0 hstart hreg hent hy hstatic
  obtain ⟨C', hD⟩ := hibp
  set Cr : ℝ := (C' : ℝ) * C with hCr
  have hCr0 : 0 ≤ Cr := by positivity
  set m : ℝ := 2 / 49 * (m₀ - η)
  set κs : ℝ := m / 4 * (m / (4 * (Cr + 1))) ^ 2
  have hm : 0 < m := by positivity
  have hκs : 0 < κs := by positivity
  refine ⟨Real.toNNReal (κs * (1 / 4)), by positivity, ?_⟩
  have hδ4 : ∀ᶠ i in atTop, δ i ≤ 1 / 4 :=
    hδ0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hG1, hG2, hδ4] with i hi1 hi2 hiδ
  obtain ⟨G1, hG1s, hG1v, hG1t⟩ := hi1
  obtain ⟨G2, hG2s, hG2v, hG2t⟩ := hi2
  obtain ⟨T, hTs, hTv, hTm⟩ := hT i
  have hslice : ∀ t ∈ T ∩ G1 ∩ G2, ENNReal.ofReal κs ≤
      (volume.prod volume) (Prod.mk t ⁻¹' closedRowAttainedSet (X i) (y i) F₀) := by
    rintro t ⟨⟨htT, htG1⟩, htG2⟩
    obtain ⟨N, hN, hNν, hNg⟩ := hG1t t htG1
    refine closedRow_slice_area (htime i) (hδ i) hiδ (hstart i) (hy i) (hTs htT) hη0.le hηm hCr0
      (hTm t htT) hN hNν hNg fun ψ hψ v hv => ?_
    have h1 := hD E hdim (X i) (δ i) (y i) (htime i) (hδ i) hiδ (hstart i) (hreg i) (hy i) t
      (Ioo_subset_Icc_self (hG1s htG1)) ψ hψ v hv
    have h2 := hG2t t htG2
    have h3 : ENNReal.ofReal |∫ z, fderiv ℝ ψ z v ∂closedRowWeightedPushforward (X i) (y i) t|
        ≤ ENNReal.ofReal Cr := by
      calc _ ≤ _ := h1
        _ ≤ (C' : ℝ≥0∞) * C := by gcongr
        _ = ENNReal.ofReal Cr := by
          rw [hCr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_le_ofReal_iff hCr0).1 h3
  have hvol : ENNReal.ofReal (1 / 4) ≤ volume (T ∩ G1 ∩ G2) := by
    have hcover : T ⊆ (T ∩ G1 ∩ G2) ∪ (Ioo (-2 : ℝ) (-1) \ G1) ∪ (Ioo (-2 : ℝ) (-1) \ G2) := by
      intro t ht
      by_cases h1 : t ∈ G1
      · by_cases h2 : t ∈ G2
        · exact Or.inl (Or.inl ⟨⟨ht, h1⟩, h2⟩)
        · exact Or.inr ⟨hTs ht, h2⟩
      · exact Or.inl (Or.inr ⟨hTs ht, h1⟩)
    have hb : ENNReal.ofReal (1 / 2) ≤ volume (T ∩ G1 ∩ G2) + ENNReal.ofReal (1 / 4) := by
      calc ENNReal.ofReal (1 / 2) ≤ volume T := hTv
        _ ≤ volume (T ∩ G1 ∩ G2) + volume (Ioo (-2 : ℝ) (-1) \ G1) +
            volume (Ioo (-2 : ℝ) (-1) \ G2) :=
          (measure_mono hcover).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) le_rfl))
        _ ≤ volume (T ∩ G1 ∩ G2) + ENNReal.ofReal η + ENNReal.ofReal (1 / 8) := by
          gcongr
        _ ≤ volume (T ∩ G1 ∩ G2) + ENNReal.ofReal (1 / 4) := by
          rw [add_assoc, ← ENNReal.ofReal_add hη0.le (by norm_num)]
          gcongr
          linarith
    have he : ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [he] at hb
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hb
  calc ((Real.toNNReal (κs * (1 / 4)) : ℝ≥0) : ℝ≥0∞)
      = ENNReal.ofReal κs * ENNReal.ofReal (1 / 4) := by
        rw [← ENNReal.ofReal_mul hκs.le]; rfl
    _ ≤ ENNReal.ofReal κs * volume (T ∩ G1 ∩ G2) := by gcongr
    _ ≤ _ := mul_volume_le_prod_of_slices hslice

end RicciFlow.Bamler.Structure
