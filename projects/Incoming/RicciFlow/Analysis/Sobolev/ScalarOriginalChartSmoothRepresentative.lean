/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarProductSmoothRepresentative
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import DifferentialGeometry.Analysis.Integration.Measure.ContinuousRepresentative
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smooth representatives on the original time-manifold cylinder

Local product weak jets determine one smooth representative for the original
physical product measure. The local null-transport arguments apply to raw predicates.
-/

noncomputable section
open Bundle Set MeasureTheory Filter Manifold
open scoped Manifold ContDiff Topology ENNReal BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

section ChartNullTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
private local instance modelBorelMeasurableSpace : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance originalBorelMeasurableSpace : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "I0" => 𝓘(ℝ, E)
local notation "H" => E

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private lemma ae_map_chartInverse_iff (α : M) (μ : Measure E)
    (hμ : ∀ᵐ y ∂μ, y ∈ (extChartAt I0 α).target) {P : M → Prop} :
    (∀ᵐ x ∂μ.map (extChartAt I0 α).symm, P x) ↔
      ∀ᵐ y ∂μ, P ((extChartAt I0 α).symm y) := by
  let T := (extChartAt I0 α).target
  have hT : MeasurableSet T := measurableSet_extChartAt_target (I := I0) α
  let p : PartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I0 α
      continuousOn_toFun := continuousOn_extChartAt α
      continuousOn_invFun := continuousOn_extChartAt_symm α }
  let s : T → M := fun y => (extChartAt I0 α).symm y
  have hs : MeasurableEmbedding s := by
    apply p.symm.isEmbedding_restrict.measurableEmbedding
    have hrange : Set.range s = (extChartAt I0 α).source := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (extChartAt I0 α).map_target y.property
      · intro hx
        exact ⟨⟨extChartAt I0 α x, (extChartAt I0 α).map_source hx⟩,
          (extChartAt I0 α).left_inv hx⟩
    change MeasurableSet (Set.range s)
    rw [hrange, extChartAt_source]
    exact (chartAt H α).open_source.measurableSet
  let η : Measure T := Measure.comap Subtype.val μ
  have hmap : Measure.map (Subtype.val : T → E) η = μ := by
    rw [map_comap_subtype_coe hT]
    exact Measure.restrict_eq_self_of_ae_mem hμ
  have hinv : AEMeasurable (extChartAt I0 α).symm μ := by
    have ht : AEMeasurable (extChartAt I0 α).symm (μ.restrict T) :=
      (continuousOn_extChartAt_symm (I := I0) α).aemeasurable hT
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at ht
  have hsmap : Measure.map s η = μ.map (extChartAt I0 α).symm := by
    calc
      _ = (Measure.map (Subtype.val : T → E) η).map (extChartAt I0 α).symm :=
        (AEMeasurable.map_map_of_aemeasurable
          (by simpa only [hmap] using hinv) measurable_subtype_coe.aemeasurable).symm
      _ = _ := by rw [hmap]
  calc
    (∀ᵐ x ∂μ.map (extChartAt I0 α).symm, P x) ↔ ∀ᵐ y ∂η, P (s y) := by
      rw [← hsmap]
      exact hs.ae_map_iff
    _ ↔ ∀ᵐ y ∂μ, P ((extChartAt I0 α).symm y) := by
      rw [← hmap]
      exact ((MeasurableEmbedding.subtype_coe hT).ae_map_iff
        (μ := η) (p := fun y => P ((extChartAt I0 α).symm y))).symm


private lemma ae_prod_embedding_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : MeasurableEmbedding f) (τ : Measure ℝ) (μ : Measure X)
    [SFinite τ] [SFinite μ] {P : ℝ × Y → Prop} :
    (∀ᵐ p ∂τ.prod (μ.map f), P p) ↔ ∀ᵐ p ∂τ.prod μ, P (p.1, f p.2) := by
  have hmap := Measure.map_prod_map τ μ measurable_id hf.measurable
  rw [Measure.map_id] at hmap
  rw [hmap]
  exact (MeasurableEmbedding.id.prodMap hf).ae_map_iff


private lemma chart_ae_iff [T2Space M] [SigmaCompactSpace M]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (g : SmoothRiemannianMetric I0 M) (α : M) {O : Set E}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ (extChartAt I0 α).target) {P : M → Prop} :
    (∀ᵐ x ∂(riemannianVolumeMeasure I0 M g).restrict
      ((extChartAt I0 α).source ∩ (extChartAt I0 α) ⁻¹' O), P x) ↔
      ∀ᵐ y ∂ν.restrict O, P ((extChartAt I0 α).symm y) := by
  let e := extChartAt I0 α
  let W := e.source ∩ e ⁻¹' O
  have hsource : IsOpen e.source := by
    simpa only [e, extChartAt_source] using (chartAt E α).open_source
  have hW : MeasurableSet W :=
    ((continuousOn_extChartAt α).isOpen_inter_preimage hsource hO).measurableSet
  let K := e.symm '' closure O
  have hK : IsCompact K :=
    hOc.image_of_continuousOn ((continuousOn_extChartAt_symm α).mono hOs)
  have hKs : K ⊆ (chartAt E α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [e, extChartAt_source_eq_chartAt_source] using e.map_target (hOs hy)
  have hWK : W ⊆ K := by
    intro x hx
    exact ⟨e x, subset_closure hx.2, e.left_inv hx.1⟩
  have hvol : (riemannianVolumeMeasure I0 M g).restrict W =
      (chartLocalMeasure g α).restrict W := by
    have h := congrArg (fun μ : Measure M => μ.restrict W)
      (riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g α hK hKs)
    simpa only [Measure.restrict_restrict_of_subset hWK] using h
  let μ := (modelHaar (E := E)).restrict e.target
  let δ : E → ℝ≥0∞ := fun y => ENNReal.ofReal (chartDensity g α (e.symm y))
  have ht : MeasurableSet e.target := measurableSet_extChartAt_target (I := I0) α
  have hd : AEMeasurable δ μ :=
    (chartDensityOnE_contDiffOn g α).continuousOn.aemeasurable ht |>.ennreal_ofReal
  have hpos : ∀ᵐ y ∂μ, δ y ≠ 0 := by
    filter_upwards [ae_restrict_mem ht] with y hy
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (chartDensity_pos g α
      (DifferentialGeometry.Tensor.Coordinates.extChartAt_symm_mem_trivializationAt_baseSet
        (I := I0) α hy)))
  have htarget : ∀ᵐ y ∂μ.withDensity δ, y ∈ e.target :=
    (withDensity_absolutelyContinuous μ δ).ae_le (ae_restrict_mem ht)
  have hweight {Q : E → Prop} : (∀ᵐ y ∂μ.withDensity δ, Q y) ↔ ∀ᵐ y ∂μ, Q y :=
    ⟨fun h => (withDensity_absolutelyContinuous' hd hpos).ae_le h,
      fun h => (withDensity_absolutelyContinuous μ δ).ae_le h⟩
  have hhaar : (modelHaar (E := E)).restrict O ≪ ν.restrict O :=
    (Measure.absolutelyContinuous_isAddHaarMeasure (modelHaar (E := E)) ν).restrict O
  have hlebesgue : ν.restrict O ≪ (modelHaar (E := E)).restrict O :=
    (Measure.absolutelyContinuous_isAddHaarMeasure ν (modelHaar (E := E))).restrict O
  change (∀ᵐ x ∂(riemannianVolumeMeasure I0 M g).restrict W, P x) ↔ _
  rw [hvol, ae_restrict_iff' hW]
  change (∀ᵐ x ∂(μ.withDensity δ).map e.symm, x ∈ W → P x) ↔ _
  rw [ae_map_chartInverse_iff α (μ.withDensity δ) htarget, hweight]
  have hpre : ∀ y ∈ e.target, e.symm y ∈ W ↔ y ∈ O := by
    intro y hy
    simp only [W, mem_inter_iff, mem_preimage, e.map_target hy, true_and,
      e.right_inv hy]
  have hmid : (∀ᵐ y ∂μ, e.symm y ∈ W → P (e.symm y)) ↔
      ∀ᵐ y ∂(modelHaar (E := E)).restrict O, P (e.symm y) := by
    change (∀ᵐ y ∂(modelHaar (E := E)).restrict e.target, _) ↔ _
    rw [ae_restrict_iff' ht, ae_restrict_iff' hO.measurableSet]
    apply eventually_congr
    filter_upwards [] with y
    constructor
    · intro h hy
      have hyt := hOs (subset_closure hy)
      exact h hyt ((hpre y hyt).mpr hy)
    · intro h hyt hy
      exact h ((hpre y hyt).mp hy)
  rw [hmid]
  exact ⟨fun h => hlebesgue.ae_le h, fun h => hhaar.ae_le h⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private lemma ae_prod_chartInverse_iff (α : M) (τ : Measure ℝ) (μ : Measure E)
    [SFinite τ] [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ (extChartAt I0 α).target) {P : ℝ × M → Prop} :
    (∀ᵐ x ∂τ.prod (μ.map (extChartAt I0 α).symm), P x) ↔
      ∀ᵐ y ∂τ.prod μ, P (y.1, (extChartAt I0 α).symm y.2) := by
  let T := (extChartAt I0 α).target
  have hT : MeasurableSet T := measurableSet_extChartAt_target (I := I0) α
  let p : PartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I0 α
      continuousOn_toFun := continuousOn_extChartAt α
      continuousOn_invFun := continuousOn_extChartAt_symm α }
  let s : T → M := fun y => (extChartAt I0 α).symm y
  have hs : MeasurableEmbedding s := by
    apply p.symm.isEmbedding_restrict.measurableEmbedding
    have hrange : Set.range s = (extChartAt I0 α).source := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (extChartAt I0 α).map_target y.property
      · intro hx
        exact ⟨⟨extChartAt I0 α x, (extChartAt I0 α).map_source hx⟩,
          (extChartAt I0 α).left_inv hx⟩
    change MeasurableSet (Set.range s)
    rw [hrange, extChartAt_source]
    exact (chartAt H α).open_source.measurableSet
  let η : Measure T := Measure.comap Subtype.val μ
  have hmap : Measure.map (Subtype.val : T → E) η = μ := by
    rw [map_comap_subtype_coe hT]
    exact Measure.restrict_eq_self_of_ae_mem hμ
  have hinv : AEMeasurable (extChartAt I0 α).symm μ := by
    have ht : AEMeasurable (extChartAt I0 α).symm (μ.restrict T) :=
      (continuousOn_extChartAt_symm (I := I0) α).aemeasurable hT
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at ht
  have hsmap : Measure.map s η = μ.map (extChartAt I0 α).symm := by
    calc
      _ = (Measure.map (Subtype.val : T → E) η).map (extChartAt I0 α).symm :=
        (AEMeasurable.map_map_of_aemeasurable
          (by simpa only [hmap] using hinv) measurable_subtype_coe.aemeasurable).symm
      _ = _ := by rw [hmap]
  calc
    (∀ᵐ x ∂τ.prod (μ.map (extChartAt I0 α).symm), P x) ↔
        ∀ᵐ y ∂τ.prod η, P (y.1, s y.2) := by
      rw [← hsmap]
      exact ae_prod_embedding_iff s hs τ η
    _ ↔ ∀ᵐ y ∂τ.prod μ, P (y.1, (extChartAt I0 α).symm y.2) := by
      rw [← hmap]
      exact (ae_prod_embedding_iff (Subtype.val : T → E)
        (MeasurableEmbedding.subtype_coe hT) τ η
        (P := fun y => P (y.1, (extChartAt I0 α).symm y.2))).symm

private lemma chart_product_ae_iff [T2Space M] [SigmaCompactSpace M]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (g : SmoothRiemannianMetric I0 M) (α : M) (τ : Measure ℝ) [SFinite τ]
    {O : Set E} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ (extChartAt I0 α).target) {P : ℝ × M → Prop} :
    (∀ᵐ p ∂τ.prod ((riemannianVolumeMeasure I0 M g).restrict
      ((extChartAt I0 α).source ∩ (extChartAt I0 α) ⁻¹' O)), P p) ↔
      ∀ᵐ q ∂τ.prod (ν.restrict O), P (q.1, (extChartAt I0 α).symm q.2) := by
  let μ := ν.restrict O
  let ζ := (riemannianVolumeMeasure I0 M g).restrict
    ((extChartAt I0 α).source ∩ (extChartAt I0 α) ⁻¹' O)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_of_lt (lt_of_le_of_lt (measure_mono subset_closure) hOc.measure_lt_top))
  have ht : ∀ᵐ y ∂μ, y ∈ (extChartAt I0 α).target := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact hOs (subset_closure hy)
  have hiff {Q : M → Prop} : (∀ᵐ x ∂ζ, Q x) ↔
      ∀ᵐ x ∂μ.map (extChartAt I0 α).symm, Q x :=
    (chart_ae_iff ν g α hO hOc hOs).trans (ae_map_chartInverse_iff α μ ht).symm
  have h₁ : ζ ≪ μ.map (extChartAt I0 α).symm :=
    Measure.ae_le_iff_absolutelyContinuous.mp (fun _ h => hiff.mpr h)
  have h₂ : μ.map (extChartAt I0 α).symm ≪ ζ :=
    Measure.ae_le_iff_absolutelyContinuous.mp (fun _ h => hiff.mp h)
  have : SigmaFinite (riemannianVolumeMeasure I0 M g) :=
    riemannianVolumeMeasure_sigmaFinite g
  have : SFinite ζ := by dsimp only [ζ]; infer_instance
  have hp₁ := Measure.AbsolutelyContinuous.prod (μ := τ) (μ' := τ) .rfl h₁
  have hp₂ := Measure.AbsolutelyContinuous.prod (μ := τ) (μ' := τ) .rfl h₂
  change (∀ᵐ p ∂τ.prod ζ, P p) ↔ _
  exact (Iff.intro (fun h => hp₂.ae_le h) (fun h => hp₁.ae_le h)).trans
    (ae_prod_chartInverse_iff α τ μ ht)

end ChartNullTransport
section OriginalManifold
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance manifoldBorelMeasurableSpace : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "E0" => EuclideanSpace ℝ (Fin n)
local notation "I0" => 𝓘(ℝ, E0)

/-- Pull a raw function on time times the original manifold back through one chart. -/
def manifoldChartPullback (x : M) (u : ℝ × M → ℝ) : ℝ × E0 → ℝ :=
  fun p => u (p.1, (extChartAt I0 x).symm p.2)

/-- Every point has an actual chart cylinder supporting product weak jets of all
finite orders. Neither measurability of the raw representative nor compatibility
between the different finite jet families is an additional assumption. -/
def HasLocalChartWeakJets (A : Set ℝ) (u : ℝ × M → ℝ) : Prop :=
  ∀ t ∈ A, ∀ x : M, ∃ (c d : ℝ) (O : Set E0),
    c < t ∧ t < d ∧ Icc c d ⊆ A ∧ IsOpen O ∧
    extChartAt I0 x x ∈ O ∧ O ⊆ (extChartAt I0 x).target ∧
    ∀ m : ℕ, ∃ J : List (JetDirection n) →
      Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O)),
      HasProductWeakJet m ((volume.restrict (Icc c d)).prod (volume.restrict O))
        (Ioo c d ×ˢ O) (manifoldChartPullback x u) J

private lemma local_smooth_representation
    (g : SmoothRiemannianMetric I0 M) {A : Set ℝ} {u : ℝ × M → ℝ}
    (hu : HasLocalChartWeakJets (n := n) A u) (p : ℝ × M) (hp : p ∈ A ×ˢ univ) :
    ∃ (D : Set (ℝ × M)) (f : ℝ × M → ℝ), IsOpen D ∧ p ∈ D ∧ D ⊆ A ×ˢ univ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I0) 𝓘(ℝ) ∞ f D ∧
      f =ᵐ[((volume : Measure ℝ).prod (riemannianVolumeMeasure I0 M g)).restrict D] u := by
  have : SigmaFinite (riemannianVolumeMeasure I0 M g) := riemannianVolumeMeasure_sigmaFinite g
  obtain ⟨c, d, O, hct, htd, hA, hO, hxO, hOt, hj⟩ := hu p.1 hp.1 p.2
  obtain ⟨v, hv, huv, _⟩ := exists_smoothRepresentative_of_productWeakJets c d O hO
    (manifoldChartPullback p.2 u) hj
  obtain ⟨V, hV, hxV, hVO, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {extChartAt I0 p.2 p.2}) hO (singleton_subset_iff.mpr hxO)
  have hVsub : V ⊆ O := subset_closure.trans hVO
  let e := extChartAt I0 p.2
  let W := e.source ∩ e ⁻¹' V
  have hsource : IsOpen e.source := by
    simpa only [e, extChartAt_source] using (chartAt E0 p.2).open_source
  have hW : IsOpen W := (continuousOn_extChartAt p.2).isOpen_inter_preimage hsource hV
  let D := Ioo c d ×ˢ W
  let f : ℝ × M → ℝ := fun q => v (q.1, e q.2)
  refine ⟨D, f, isOpen_Ioo.prod hW, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨hct, htd⟩, mem_extChartAt_source p.2,
      hxV (mem_singleton (extChartAt I0 p.2 p.2))⟩
  · intro q hq
    exact ⟨hA ⟨le_of_lt hq.1.1, le_of_lt hq.1.2⟩, mem_univ _⟩
  · have he : ContMDiffOn (𝓘(ℝ, ℝ).prod I0) (𝓘(ℝ, ℝ).prod I0) ∞
        (Prod.map id e) D :=
      ((contMDiffOn_id : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ id (Ioo c d)).prodMap
        (contMDiffOn_extChartAt (I := I0) (x := p.2))).mono
        (fun q hq => ⟨hq.1, by simpa only [e, extChartAt_source] using hq.2.1⟩)
    have he' : ContMDiffOn (𝓘(ℝ, ℝ).prod I0) 𝓘(ℝ, ℝ × E0) ∞
        (Prod.map id e) D := (contMDiffOn_prod_module_iff _).mpr ((contMDiffOn_prod_iff _).mp he)
    exact hv.contMDiffOn.comp he' (fun q hq => ⟨hq.1, hVsub hq.2.2⟩)
  · have huv' : manifoldChartPullback p.2 u =ᵐ[
        (volume.restrict (Ioo c d)).prod (volume.restrict V)] v := by
      rw [restrict_Ioo_eq_restrict_Icc]
      exact (Measure.absolutelyContinuous_of_le
        (Measure.prod_mono le_rfl (Measure.restrict_mono hVsub le_rfl))).ae_eq huv
    have htransport := chart_product_ae_iff (E := E0) (M := M)
    have hb : borel E0 = WithLp.measurableSpace 2 ((i : Fin n) → ℝ) :=
      (@BorelSpace.measurable_eq E0 _ (WithLp.measurableSpace 2 ((i : Fin n) → ℝ))
        inferInstance).symm
    unfold originalBorelMeasurableSpace at htransport
    rw [hb] at htransport
    have htransport' := (htransport (volume : Measure E0) g p.2 (volume.restrict (Ioo c d))
      hV hVc (hVO.trans hOt) (P := fun q => f q = u q)).mpr ?_
    · change f =ᵐ[((volume : Measure ℝ).prod
        (riemannianVolumeMeasure I0 M g)).restrict (Ioo c d ×ˢ W)] u
      rw [← Measure.prod_restrict]
      exact htransport'
    · filter_upwards [huv',
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hV.measurableSet)] with q hq hqV
      change v (q.1, e (e.symm q.2)) = u (q.1, e.symm q.2)
      rw [e.right_inv (hOt (hVsub hqV))]
      exact hq.symm


private lemma global_smooth_representation
    (g : SmoothRiemannianMetric I0 M) {A : Set ℝ} (hA : IsOpen A)
    {u : ℝ × M → ℝ} (hu : HasLocalChartWeakJets (n := n) A u) :
    ∃ U : ℝ × M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I0) 𝓘(ℝ) ∞ U (A ×ˢ univ) ∧
      u =ᵐ[(volume.restrict A).prod (riemannianVolumeMeasure I0 M g)] U ∧
      (∀ z : ℝ × M → ℝ, ContinuousOn z (A ×ˢ univ) →
        z =ᵐ[(volume.restrict A).prod (riemannianVolumeMeasure I0 M g)] u →
        EqOn z U (A ×ˢ univ)) := by
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E0 M
  have : SigmaFinite (riemannianVolumeMeasure I0 M g) := riemannianVolumeMeasure_sigmaFinite g
  have : (riemannianVolumeMeasure I0 M g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  let μ := (volume : Measure ℝ).prod (riemannianVolumeMeasure I0 M g)
  have hloc := local_smooth_representation g hu
  obtain ⟨U, hUc, hUae⟩ := exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq
    μ (Ω := A ×ˢ univ) (w := u) (fun p hp => by
      obtain ⟨D, f, hD, hpD, hDA, hf, hfu⟩ := hloc p hp
      exact ⟨D, f, hD, hpD, hDA, hf.continuousOn, hfu⟩)
  refine ⟨U, ?_, ?_, ?_⟩
  · apply contMDiffOn_of_locally_contMDiffOn
    intro p hp
    obtain ⟨D, f, hD, hpD, hDA, hf, hfu⟩ := hloc p hp
    have hUaeD : U =ᵐ[μ.restrict D] u :=
      ae_restrict_of_ae_restrict_of_subset hDA hUae
    have hUf : EqOn U f D := μ.eqOn_open_of_ae_eq
      (hUaeD.trans hfu.symm)
      hD (hUc.mono hDA) hf.continuousOn
    exact ⟨D, hD, hpD, (hf.congr hUf).mono inter_subset_right⟩
  · simpa only [μ, ← Measure.restrict_prod_eq_prod_univ] using hUae.symm
  · intro z hz hzu
    have hzu' : z =ᵐ[μ.restrict (A ×ˢ univ)] u := by
      simpa only [μ, ← Measure.restrict_prod_eq_prod_univ] using hzu
    exact μ.eqOn_open_of_ae_eq (hzu'.trans hUae.symm) (hA.prod isOpen_univ) hz hUc


private lemma ae_restrict_of_locally_ae {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] (μ : Measure X) {S : Set X} {P : X → Prop}
    (h : ∀ x ∈ S, ∃ D : Set X, IsOpen D ∧ x ∈ D ∧ ∀ᵐ y ∂μ.restrict D, P y) :
    ∀ᵐ x ∂μ.restrict S, P x := by
  classical
  choose D hD hxD hP using (fun x : S => h x x.property)
  obtain ⟨K, hK, hcover⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    D hD (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxD ⟨x, hx⟩⟩)
  exact ae_restrict_of_ae_restrict_of_subset hcover
    ((ae_restrict_biUnion_iff D hK P).mpr (fun i _ => hP i))

private lemma chart_pullback_ae
    (g : SmoothRiemannianMetric I0 M) {A : Set ℝ} {P : ℝ × M → Prop}
    (hP : ∀ᵐ p ∂(volume.restrict A).prod (riemannianVolumeMeasure I0 M g), P p)
    (x : M) (c d : ℝ) (hA : Icc c d ⊆ A) {O : Set E0}
    (hO : IsOpen O) (hOt : O ⊆ (extChartAt I0 x).target) :
    ∀ᵐ q ∂(volume.restrict (Icc c d)).prod (volume.restrict O),
      P (q.1, (extChartAt I0 x).symm q.2) := by
  have : SigmaFinite (riemannianVolumeMeasure I0 M g) := riemannianVolumeMeasure_sigmaFinite g
  rw [← restrict_Ioo_eq_restrict_Icc, Measure.prod_restrict]
  apply ae_restrict_of_locally_ae
  intro p hp
  obtain ⟨V, hV, hpV, hVO, hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact {p.2}) hO (singleton_subset_iff.mpr hp.2)
  refine ⟨Ioo c d ×ˢ V, isOpen_Ioo.prod hV, ⟨hp.1, hpV (mem_singleton p.2)⟩, ?_⟩
  rw [← Measure.prod_restrict]
  have htransport := chart_product_ae_iff (E := E0) (M := M)
  have hb : borel E0 = WithLp.measurableSpace 2 ((i : Fin n) → ℝ) :=
    (@BorelSpace.measurable_eq E0 _ (WithLp.measurableSpace 2 ((i : Fin n) → ℝ))
      inferInstance).symm
  unfold originalBorelMeasurableSpace at htransport
  rw [hb] at htransport
  apply (htransport (volume : Measure E0) g x (volume.restrict (Ioo c d))
    hV hVc (hVO.trans hOt)).mp
  exact (Measure.absolutelyContinuous_of_le (Measure.prod_mono
    (Measure.restrict_mono (Ioo_subset_Icc_self.trans hA) le_rfl)
    Measure.restrict_le_self)).ae_le hP

omit [T2Space M] [SigmaCompactSpace M] in
private lemma chart_pullback_smooth {A : Set ℝ} {U : ℝ × M → ℝ}
    (hU : ContMDiffOn (𝓘(ℝ, ℝ).prod I0) 𝓘(ℝ) ∞ U (A ×ˢ univ))
    (x : M) (c d : ℝ) (hA : Icc c d ⊆ A) {O : Set E0}
    (hOt : O ⊆ (extChartAt I0 x).target) :
    ContDiffOn ℝ ∞ (manifoldChartPullback x U) (Ioo c d ×ˢ O) := by
  have he : ContMDiffOn (𝓘(ℝ, ℝ).prod I0) (𝓘(ℝ, ℝ).prod I0) ∞
      (Prod.map id (extChartAt I0 x).symm) (Ioo c d ×ˢ O) :=
    ((contMDiffOn_id : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ id (Ioo c d)).prodMap
      (contMDiffOn_extChartAt_symm (I := I0) x)).mono (fun p hp => ⟨hp.1, hOt hp.2⟩)
  have hf := hU.comp he (fun p hp => ⟨hA (Ioo_subset_Icc_self hp.1), mem_univ _⟩)
  have hf' : ContMDiffOn 𝓘(ℝ, ℝ × E0) 𝓘(ℝ) ∞ (manifoldChartPullback x U)
      (Ioo c d ×ˢ O) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hf
  exact hf'.contDiffOn

open DifferentialGeometry.Analysis.Sobolev

private theorem productCylinder_measure (c d : ℝ) (O : Set E0) :
    (volume.restrict (Icc c d)).prod (volume.restrict O) =
      (volume.prod (volume : Measure E0)).restrict (Ioo c d ×ˢ O) := by
  rw [← restrict_Ioo_eq_restrict_Icc, Measure.prod_restrict]

private theorem smooth_coefficientJet {Ω : Set (ℝ × E0)} (hΩ : IsOpen Ω) {f : (ℝ × E0) → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (w : List (JetDirection n)) :
    ContDiffOn ℝ ∞ (coefficientJet f w) Ω := by
  induction w with
  | nil => exact hf
  | cons d w ih =>
      exact (ih.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

private theorem productDerivative_identification {c d : ℝ} {O : Set E0}
    (hO : IsOpen O) {u f : (ℝ × E0) → ℝ}
    (v : Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O)))
    (hf : ContDiffOn ℝ ∞ f (Ioo c d ×ˢ O))
    (he : u =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)] f)
    (j : JetDirection n)
    (hv : HasProductWeakDerivative ((volume.restrict (Icc c d)).prod (volume.restrict O))
      (Ioo c d ×ˢ O) v u j) :
    v =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)]
      fun p => fderiv ℝ f p (jetDirection j) := by
  have hloc : LocallyIntegrableOn (fun p => v p) (Ioo c d ×ˢ O)
      (volume.prod (volume : Measure E0)) := by
    apply locallyIntegrableOn_of_locallyIntegrable_restrict
    rw [← productCylinder_measure]
    exact (Lp.memLp v).locallyIntegrable (by norm_num)
  have hh := ae_eq_fderiv_of_weak_deriv_of_contDiffOn
    (μ := volume.prod (volume : Measure E0))
    (isOpen_Ioo.prod hO) (jetDirection j) (hf.of_le (by simp)) hloc
    (fun φ hφ hc hs => by
      rw [← productCylinder_measure]
      exact (integral_congr_ae (he.symm.mul EventuallyEq.rfl)).trans
        (hv φ (hφ.of_le (by simp)) hc hs).2.2)
  rwa [← productCylinder_measure] at hh

private theorem productJet_identification {m : ℕ} {c d : ℝ} {O : Set E0}
    (hO : IsOpen O) {u f : (ℝ × E0) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo c d ×ˢ O))
    (he : u =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)] f)
    (J : List (JetDirection n) → Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O)))
    (hJ : HasProductWeakJet m ((volume.restrict (Icc c d)).prod (volume.restrict O))
      (Ioo c d ×ˢ O) u J)
    (w : List (JetDirection n)) (hw : w.length ≤ m) :
    J w =ᵐ[(volume.restrict (Icc c d)).prod (volume.restrict O)] coefficientJet f w := by
  induction w with
  | nil => exact hJ.1.trans he
  | cons j w ih =>
      have hl : w.length < m := by simpa only [List.length_cons, Nat.succ_le_iff] using hw
      exact productDerivative_identification hO (J (j :: w))
        (smooth_coefficientJet (isOpen_Ioo.prod hO) hf w)
        (ih (Nat.le_of_lt hl)) j (hJ.2 w hl j)

/-- Local all-order product weak jets determine one smooth representative on the
original time-manifold cylinder. It is unique against every continuous physical
representative and identifies every competing finite jet family on every eligible
chart cylinder. Neither raw measurability, global L², compactness of the manifold,
nor positive spatial dimension is required. -/
theorem exists_contMDiffOn_of_localChartWeakJets
    (g : SmoothRiemannianMetric I0 M) (A : Set ℝ) (hA : IsOpen A)
    (u : ℝ × M → ℝ) (hu : HasLocalChartWeakJets (n := n) A u) :
    ∃ U : ℝ × M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I0) 𝓘(ℝ) ∞ U (A ×ˢ univ) ∧
      u =ᵐ[(volume.restrict A).prod (riemannianVolumeMeasure I0 M g)] U ∧
      (∀ z : ℝ × M → ℝ, ContinuousOn z (A ×ˢ univ) →
        z =ᵐ[(volume.restrict A).prod (riemannianVolumeMeasure I0 M g)] u →
        EqOn z U (A ×ˢ univ)) ∧
      (∀ (x : M) (c d : ℝ), c < d → Icc c d ⊆ A →
        ∀ O : Set E0, IsOpen O → O ⊆ (extChartAt I0 x).target →
          ContDiffOn ℝ ∞ (manifoldChartPullback x U) (Ioo c d ×ˢ O) ∧
          (manifoldChartPullback x u =ᵐ[
            (volume.restrict (Icc c d)).prod (volume.restrict O)] manifoldChartPullback x U) ∧
          (∀ (m : ℕ) (J : List (JetDirection n) →
              Lp ℝ 2 ((volume.restrict (Icc c d)).prod (volume.restrict O))),
            HasProductWeakJet m ((volume.restrict (Icc c d)).prod (volume.restrict O))
              (Ioo c d ×ˢ O) (manifoldChartPullback x u) J →
            ∀ w, w.length ≤ m → J w =ᵐ[
              (volume.restrict (Icc c d)).prod (volume.restrict O)]
                coefficientJet (manifoldChartPullback x U) w)) := by
  obtain ⟨U, hUs, huU, hunique⟩ := global_smooth_representation g hA hu
  refine ⟨U, hUs, huU, hunique, ?_⟩
  intro x c d _hcd hca O hO hOt
  have hs := chart_pullback_smooth hUs x c d hca hOt
  have he : manifoldChartPullback x u =ᵐ[
      (volume.restrict (Icc c d)).prod (volume.restrict O)] manifoldChartPullback x U :=
    chart_pullback_ae g huU x c d hca hO hOt
  refine ⟨hs, he, ?_⟩
  intro m J hJ w hw
  exact productJet_identification hO hs he J hJ w hw

end OriginalManifold
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
