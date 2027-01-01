/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.MovingVectorExcessTest
import RicciFlow.Analysis.Sobolev.VectorL2FamilyMass
import RicciFlow.Analysis.Sobolev.VectorRadialRicciPairing
import RicciFlow.Analysis.Sobolev.VectorScalarVolumeRealization
import RicciFlow.Geometry.Flow.RicciFlow.VectorExcessTimeIntegral

/-! # Completed-data positive-excess time variation -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def massTransport (q r : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (hA : VectorConnectionBound q r B) : TensorH1Compl q 1 0 →L[ℝ] TensorL2 1 0 r :=
  (TensorH1ComplToTensorL2 r 1 0).comp (vectorH1MetricEquiv q r hb hA).toContinuousLinearMap

private lemma massTransport_eq (q r : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (hA : VectorConnectionBound q r B) (u : TensorH1Compl q 1 0) :
    massTransport q r hb hA u =
      vectorL2MetricEquiv q r hb (TensorH1ComplToTensorL2 q 1 0 u) :=
  congrArg (fun F => F u) (vectorH1MetricEquiv_toL2 q r hb hA)

private lemma mass_norm_le (m : SmoothRiemannianMetric I M) (a : TensorH1Compl m 1 0) :
    ‖TensorH1ComplToTensorL2 m 1 0 a‖ ≤ ‖a‖ := by
  refine UniformSpace.Completion.induction_on a (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro S
  rw [UniformSpace.Completion.norm_coe]
  change ‖TensorH1ComplToTensorL2 m 1 0 (smoothToTensorH1Compl m 1 0 S)‖ ≤ ‖S‖
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, UniformSpace.Completion.norm_coe]
  exact SmoothCcTensorH1.l2Norm_le_h1Norm S

section Curvature
variable (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
  {K : Set ℝ} {C B KR KS : ℝ}
  (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
  (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
  (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
    |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)
  (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ KS)

private def ricciForm (t : K) : TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ :=
  (vectorL2RicciForm (g t) (hR t t.property)).bilinearComp
    (massTransport q (g t) (hb t t.property) (hA t t.property))
    (massTransport q (g t) (hb t t.property) (hA t t.property))

private def scalarForm (t : K) : TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ :=
  (vectorL2ScalarForm (g t) (hSc t t.property)).bilinearComp
    (massTransport q (g t) (hb t t.property) (hA t t.property))
    (massTransport q (g t) (hb t t.property) (hA t t.property))

private lemma curvature_identities (t : K) (a b : TensorH1Compl q 1 0) :
    vectorL2FamilyMassRate q g hb hR hSc t
        (TensorH1ComplToTensorL2 q 1 0 a) (TensorH1ComplToTensorL2 q 1 0 b) =
      2 * ricciForm q g hb hA hR t a b + scalarForm q g hb hA hSc t a b ∧
    vectorMetricFamilyAdjoint q g hb hA hR hSc t a b =
      vectorMetricFamilyEnergy q g hb hA t a b +
        ricciForm q g hb hA hR t a b + scalarForm q g hb hA hSc t a b := by
  constructor
  · simp only [ricciForm, scalarForm, ContinuousLinearMap.bilinearComp_apply,
      massTransport_eq, vectorL2FamilyMassRate, two_smul]
    simp [two_mul]
  · rfl

private lemma curvature_continuous {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) :
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      ricciForm q g hb hA hR p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      scalarForm q g hb hA hSc p.1 p.2.1 p.2.2) := by
  have hh := vectorMetricFamilyForms_continuous q g hb hA hR hSc hg hKD hKR hKS
  have hl := (vectorL2FamilyMass_continuous q g hb hR hSc hg hKD hKR hKS).2
  have hp : Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      (p.1, (TensorH1ComplToTensorL2 q 1 0 p.2.1,
        TensorH1ComplToTensorL2 q 1 0 p.2.2))) := by fun_prop
  have hrate := hl.comp hp
  have hr : Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      ricciForm q g hb hA hR p.1 p.2.1 p.2.2) := by
    apply (hrate.sub (hh.2.2.sub hh.2.1)).congr
    intro p
    have h := curvature_identities q g hb hA hR hSc p.1 p.2.1 p.2.2
    simp only [Function.comp_apply, Pi.sub_apply]
    linarith only [h.1, h.2]
  refine ⟨hr, ?_⟩
  apply ((hh.2.2.sub hh.2.1).sub hr).congr
  intro p
  have h := (curvature_identities q g hb hA hR hSc p.1 p.2.1 p.2.2).2
  simp only [Pi.sub_apply]
  linarith only [h]


end Curvature
private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

open ScalarComparison in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_flat (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    metricSharp g x (g.inner x v).toLinearMap = v := by
  apply (metricFlatMap g x).injective
  exact (metricFlatMap g x).apply_symm_apply ((metricFlatMap g x) v)

open ScalarComparison in
private theorem flat_norm_ae (g : SmoothRiemannianMetric I M)
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g) (X : Core (I := I) (M := M))
    (α : compactForms (I := I) (M := M) 1)
    (hα : asCovector α.val = metricFlat g X.val)
    (hF : F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    physicalNorm g (F (compactTangentTensorEquiv g X)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => Real.sqrt (g.inner x (X.val x) (X.val x))) := by
  rw [hF, physicalNorm_oneL2]
  apply (coreNormL2_ae g α).trans
  filter_upwards with x
  change Real.sqrt (covectorPair g x (asCovector α.val x) (asCovector α.val x)) = _
  rw [hα]
  change Real.sqrt (g.inner x (X.val x) (metricSharp g x (g.inner x (X.val x)).toLinearMap)) = _
  rw [sharp_flat]


open ScalarComparison in
private lemma physical_duality (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → ScalarL2 g) (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (F : TensorL2 1 0 g ≃ₗᵢ[ℝ] CovectorL2 g)
    (hF : ∀ X : Core (I := I) (M := M),
      ∃ α : compactForms (I := I) (M := M) 1,
        asCovector α.val = metricFlat g X.val ∧
        F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α) :
    ∀ u, N u = physicalNorm g (F u) := by
  have he : N = (physicalNorm g) ∘ F := by
    apply (denseRange_compactTangentTensorL2 g).equalizer hN.continuous
      ((physicalNorm_lipschitz g).continuous.comp F.continuous)
    funext X
    obtain ⟨α, hα, hc⟩ := hF X
    have hn := hNc (compactTangentTensorEquiv g X)
    simp only [compactTangentTensorEquiv_apply] at hn
    erw [reconstructVectorField_vectorCoreToTensor] at hn
    exact Lp.ext (hn.trans (flat_norm_ae g F X α hα hc).symm)
  exact fun u => congrFun he u

open ScalarComparison in
private lemma vector_aligned_strong (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → ScalarL2 g) (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    {u w : ℕ → TensorL2 1 0 g} {u₀ w₀ : TensorL2 1 0 g}
    {b : ℕ → ScalarL2 g} {b₀ : ScalarL2 g}
    (hu : Tendsto u atTop (𝓝 u₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (had : ∀ j, ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ b j x ∧ b j x ≤ N (u j) x)
    (had₀ : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ b₀ x ∧ b₀ x ≤ N u₀ x)
    (hw : ∀ j, N (w j) = b j ∧ ⟪u j, w j⟫_ℝ = ⟪N (u j), b j⟫_ℝ)
    (hw₀ : N w₀ = b₀ ∧ ⟪u₀, w₀⟫_ℝ = ⟪N u₀, b₀⟫_ℝ) :
    Tendsto w atTop (𝓝 w₀) := by
  obtain ⟨F, _, hc, _, _⟩ := exists_vector_covector_metric_duality g
  have hFc (X : Core (I := I) (M := M)) :
      ∃ α : compactForms (I := I) (M := M) 1,
        asCovector α.val = metricFlat g X.val ∧
        F (compactTangentTensorEquiv g X) = oneL2 (baseCore g) α := by
    obtain ⟨α, hα, hf, _⟩ := hc X
    exact ⟨α, hα, hf⟩
  have hn := physical_duality g N hN hNc F hFc
  have hf := aligned_strong_tendsto g (F.continuous.tendsto u₀ |>.comp hu) hb
    (fun j => by
      simpa only [Function.comp_apply, ← hn] using had j) (by simpa only [← hn] using had₀)
    (w := fun j => F (w j)) (w₀ := F w₀)
    (fun j => by
      constructor
      · simpa only [← hn] using (hw j).1
      · simpa only [Function.comp_apply, F.inner_map_map, ← hn] using (hw j).2)
    (by
      constructor
      · simpa only [← hn] using hw₀.1
      · simpa only [F.inner_map_map, ← hn] using hw₀.2)
  exact F.isometry.tendsto_nhds_iff.mpr hf

private lemma scalar_pos_l2 (q : SmoothRiemannianMetric I M) (a : TensorH1Compl q 0 0) :
    scalarH1ToL2 q (scalarH1PosPart q a) = Lp.posPart (scalarH1ToL2 q a) :=
  Lp.ext ((scalarH1PosPart_scalar q a).trans (Lp.coeFn_posPart _).symm)


private lemma pos_transport (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (a : TensorH1Compl q 0 0) :
    scalarH1MetricEquiv q r hb (scalarH1PosPart q a) =
      scalarH1PosPart r (scalarH1MetricEquiv q r hb a) := by
  apply scalarH1ToL2_injective r
  apply Lp.ext
  have hac : (riemannianVolumeMeasure I M r).AbsolutelyContinuous
      (riemannianVolumeMeasure I M q) :=
    Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q r
      (zero_lt_one.trans_le hb.1) (fun x v => (hb.2 x (mem_univ x) v).2))
  filter_upwards [(scalarH1MetricEquiv_ae q r hb (scalarH1PosPart q a)).2,
    (scalarH1MetricEquiv_ae q r hb a).2, hac.ae_eq (scalarH1PosPart_scalar q a),
    scalarH1PosPart_scalar r (scalarH1MetricEquiv q r hb a)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄, h₂]


omit [I.Boundaryless] in
private lemma physical_properties (q : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 q → Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor q 1 0,
      N (S : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
        (fun x => Real.sqrt (q.inner x (reconstructVectorField q S x)
          (reconstructVectorField q S x)))) :
    ∀ u, ‖N u‖ = ‖u‖ ∧ ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ N u x := by
  obtain ⟨N₀, h₀, _⟩ := VectorPhysicalNorm.exists_unique_physical_vector_norm q
  have he : N = N₀ := by
    apply SmoothCcTensor.denseRange_toL2.equalizer hN.continuous h₀.1.continuous
    funext S
    exact Lp.ext ((hNc S).trans (h₀.2.1 S).symm)
  rw [he]
  exact h₀.2.2.1


private def scalarTransport (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) :
    TensorH1Compl q 0 0 →L[ℝ] ScalarComparison.ScalarL2 r :=
  (scalarH1ToL2 r).comp (scalarH1MetricEquiv q r hb).toContinuousLinearMap

omit [I.Boundaryless] in
private def scalarMeasureChange (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) :
    ScalarComparison.ScalarL2 q →L[ℝ] ScalarComparison.ScalarL2 r :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (volumeMeasure_le q r (zero_lt_one.trans_le hb.1)
      (fun x v => (hb.2 x (mem_univ x) v).2))

private lemma scalarTransport_eq (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (a : TensorH1Compl q 0 0) :
    scalarTransport q r hb a = scalarMeasureChange q r hb (scalarH1ToL2 q a) := by
  apply Lp.ext
  exact (scalarH1MetricEquiv_ae q r hb a).2.trans
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
      (volumeMeasure_le q r (zero_lt_one.trans_le hb.1)
        (fun x v => (hb.2 x (mem_univ x) v).2)) (scalarH1ToL2 q a)).symm

private lemma scalarTransport_pos (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (a : TensorH1Compl q 0 0) :
    scalarTransport q r hb (scalarH1PosPart q a) =
      Lp.posPart (scalarTransport q r hb a) := by
  change scalarH1ToL2 r (scalarH1MetricEquiv q r hb (scalarH1PosPart q a)) = _
  rw [pos_transport, scalar_pos_l2]
  rfl

private lemma scalarTransport_nonnegative (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) (a : TensorH1Compl q 0 0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q a x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M r, 0 ≤ scalarTransport q r hb a x := by
  have hac := Measure.absolutelyContinuous_of_le_smul
    (volumeMeasure_le q r (zero_lt_one.trans_le hb.1)
      (fun x v => (hb.2 x (mem_univ x) v).2))
  filter_upwards [hac.ae_le ha, (scalarH1MetricEquiv_ae q r hb a).2] with x hx he
  change 0 ≤ scalarH1ToL2 r (scalarH1MetricEquiv q r hb a) x
  rw [he]
  exact hx

private lemma positive_cross {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f : Lp ℝ 2 μ) : ⟪f, Lp.posPart f⟫_ℝ = ⟪Lp.posPart f, Lp.posPart f⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart f] with x hx
  simp only [Real.inner_apply, hx]
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h)]
    simp

private lemma native_alignment (q r : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (hA : VectorConnectionBound q r B)
    (N : TensorL2 1 0 r → ScalarComparison.ScalarL2 r) (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor r 1 0,
      N (S : TensorL2 1 0 r) =ᵐ[riemannianVolumeMeasure I M r]
        (fun x => Real.sqrt (r.inner x (reconstructVectorField r S x)
          (reconstructVectorField r S x))))
    (L : TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hL : ∀ a, scalarTransport q r hb (L a) = N (massTransport q r hb hA a))
    (a w : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0)
    (hk : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x)
    (hw : L w = scalarH1PosPart q (L a - k))
    (hm : let b := scalarTransport q r hb (scalarH1PosPart q (L a - k))
      ⟪massTransport q r hb hA a, massTransport q r hb hA w⟫_ℝ -
        ⟪scalarTransport q r hb k, b⟫_ℝ = ⟪b, b⟫_ℝ) :
    let b := scalarTransport q r hb (scalarH1PosPart q (L a - k))
    (∀ᵐ x ∂riemannianVolumeMeasure I M r,
      0 ≤ b x ∧ b x ≤ N (massTransport q r hb hA a) x) ∧
    N (massTransport q r hb hA w) = b ∧
    ⟪massTransport q r hb hA a, massTransport q r hb hA w⟫_ℝ =
      ⟪N (massTransport q r hb hA a), b⟫_ℝ := by
  intro b
  have he : b = Lp.posPart (N (massTransport q r hb hA a) - scalarTransport q r hb k) := by
    dsimp only [b]
    rw [scalarTransport_pos, map_sub, hL]
  have hp := positive_cross (riemannianVolumeMeasure I M r)
    (N (massTransport q r hb hA a) - scalarTransport q r hb k)
  rw [← he, inner_sub_left] at hp
  refine ⟨?_, (hL w).symm.trans (congrArg (scalarTransport q r hb) hw), ?_⟩
  · have hpos := (physical_properties r N hN hNc (massTransport q r hb hA a)).2
    have hkp := scalarTransport_nonnegative q r hb k hk
    rw [he]
    filter_upwards [hpos, hkp, Lp.coeFn_posPart
      (N (massTransport q r hb hA a) - scalarTransport q r hb k),
      Lp.coeFn_sub (N (massTransport q r hb hA a)) (scalarTransport q r hb k)]
      with x hx hkx hbx hsx
    rw [hbx, hsx]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ hkx) hx⟩
  · change ⟪massTransport q r hb hA a, massTransport q r hb hA w⟫_ℝ -
      ⟪scalarTransport q r hb k, b⟫_ℝ = ⟪b, b⟫_ℝ at hm
    linarith only [hm, hp]

private abbrev coreH1 (q : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :=
  smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X)

private lemma massTransport_core (q r : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (hA : VectorConnectionBound q r B) (X : Core (I := I) (M := M)) :
    massTransport q r hb hA (coreH1 q X) = compactTangentTensorEquiv r X := by
  rw [massTransport_eq]
  dsimp only [coreH1]
  erw [TensorH1ComplToTensorL2_vectorCoreToTensorH1]
  exact vectorL2MetricEquiv_tangent q r hb X

private lemma compact_curvature_pair (g : SmoothRiemannianMetric I M) {KR KS : ℝ}
    (hR : ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor g x v v| ≤ KR * g.inner x v v)
    (hSc : ∀ x : M, |metricScalarAt g x| ≤ KS)
    (N : TensorL2 1 0 g → ScalarComparison.ScalarL2 g) (hN : LipschitzWith 1 N)
    (hNc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (X : Core (I := I) (M := M)) (w : TensorL2 1 0 g) (b : ScalarComparison.ScalarL2 g)
    (had : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ b x ∧ b x ≤ N (compactTangentTensorEquiv g X) x)
    (hw : N w = b ∧ ⟪(compactTangentTensorEquiv g X : TensorL2 1 0 g), w⟫_ℝ =
      ⟪N (compactTangentTensorEquiv g X), b⟫_ℝ) (f : M → ℝ)
    (hf : b =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (Real.sqrt (g.inner x (X.val x) (X.val x)) - f x) 0)) :
    -2 * vectorL2RicciForm g hR (compactTangentTensorEquiv g X) w -
      vectorL2ScalarForm g hSc w w =
      ∫ x, -2 * (max (Real.sqrt (g.inner x (X.val x) (X.val x)) - f x) 0 /
        Real.sqrt (g.inner x (X.val x) (X.val x))) * ricciTensor g x (X.val x) (X.val x) -
        metricScalarAt g x * max (Real.sqrt (g.inner x (X.val x) (X.val x)) - f x) 0 ^ 2
        ∂riemannianVolumeMeasure I M g := by
  obtain ⟨F, hF, hp⟩ := exists_metric_duality_radial_ricci_pairing g hR
  have hn := physical_duality g N hN hNc F hF
  have hh := hp X b (F w) (by simpa only [← hn] using had) (by
    constructor
    · simpa only [← hn] using hw.1
    · simpa only [F.inner_map_map, ← hn] using hw.2)
  rw [F.symm_apply_apply] at hh
  have hs := vectorL2ScalarForm_eq_integral_physical_norm g hSc N hN hNc w
  rw [hw.1] at hs
  rw [hh.2, hs.2, ← integral_const_mul, ← integral_sub (hh.1.const_mul (-2)) hs.1]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx]
  ring

private lemma scalar_mass_square (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (a : TensorH1Compl q 0 0) (f : M → ℝ)
    (hf : scalarTransport q r hb a =ᵐ[riemannianVolumeMeasure I M r] f) :
    ⟪scalarTransport q r hb a, scalarTransport q r hb a⟫_ℝ =
      ∫ x, (f x) ^ 2 ∂riemannianVolumeMeasure I M r := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  simp only [hx, Real.inner_apply, pow_two]

private lemma compact_excess_ae (q r : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (hA : VectorConnectionBound q r B)
    (N : TensorL2 1 0 r → ScalarComparison.ScalarL2 r)
    (hNc : ∀ S : SmoothCcTensor r 1 0,
      N (S : TensorL2 1 0 r) =ᵐ[riemannianVolumeMeasure I M r]
        (fun x => Real.sqrt (r.inner x (reconstructVectorField r S x)
          (reconstructVectorField r S x))))
    (L : TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hL : ∀ a, scalarTransport q r hb (L a) = N (massTransport q r hb hA a))
    (X : Core (I := I) (M := M)) (k : TensorH1Compl q 0 0) (f : M → ℝ)
    (hf : scalarH1ToL2 q k =ᵐ[riemannianVolumeMeasure I M q] f) :
    scalarTransport q r hb (scalarH1PosPart q (L (coreH1 q X) - k))
      =ᵐ[riemannianVolumeMeasure I M r]
        (fun x => max (Real.sqrt (r.inner x (X.val x) (X.val x)) - f x) 0) := by
  have hn := hNc (compactTangentTensorEquiv r X)
  simp only [compactTangentTensorEquiv_apply] at hn
  erw [reconstructVectorField_vectorCoreToTensor] at hn
  have hac := Measure.absolutelyContinuous_of_le_smul
    (volumeMeasure_le q r (zero_lt_one.trans_le hb.1)
      (fun x v => (hb.2 x (mem_univ x) v).2))
  rw [scalarTransport_pos, map_sub, hL, massTransport_core]
  filter_upwards [Lp.coeFn_posPart
    (N (compactTangentTensorEquiv r X) - scalarTransport q r hb k),
    Lp.coeFn_sub (N (compactTangentTensorEquiv r X)) (scalarTransport q r hb k),
    hn, (scalarH1MetricEquiv_ae q r hb k).2, hac.ae_eq hf] with x hp hs hnx hkx hfx
  change scalarTransport q r hb k x = scalarH1ToL2 q k x at hkx
  change N (compactTangentTensorEquiv r X) x =
    Real.sqrt (r.inner x (X.val x) (X.val x)) at hnx
  rw [hp, hs, Pi.sub_apply, hnx, hkx, hfx]

private lemma scalar_positive_core (q : SmoothRiemannianMetric I M) (U : SmoothCcTensorH1 q 0 0) :
    let k := scalarH1PosPart q (smoothToTensorH1Compl q 0 0 U)
    let f : M → ℝ := fun x => max (TensorRSField.scalar0 U.toCcTensor.toSection x) 0
    Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      scalarH1ToL2 q k =ᵐ[riemannianVolumeMeasure I M q] f := by
  intro k f
  refine ⟨(TensorRSField.scalar0_smooth U.toCcTensor.toSection).continuous.max continuous_const,
    fun x => le_max_right _ _, ?_⟩
  have hc : scalarH1ToL2 q (smoothToTensorH1Compl q 0 0 U)
      =ᵐ[riemannianVolumeMeasure I M q] TensorRSField.scalar0 U.toCcTensor.toSection := by
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    exact (SmoothCcTensor.memLp_scalar0 q U.toCcTensor 2).coeFn_toLp
  filter_upwards [scalarH1PosPart_scalar q (smoothToTensorH1Compl q 0 0 U), hc] with x hp hx
  exact hp.trans (congrArg (fun z => max z 0) hx)

private lemma scalar_approximation (q : SmoothRiemannianMetric I M) (k : TensorH1Compl q 0 0)
    (hk : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) :
    ∃ U : ℕ → SmoothCcTensorH1 q 0 0,
      Tendsto (fun j => scalarH1ToL2 q
        (scalarH1PosPart q (smoothToTensorH1Compl q 0 0 (U j)))) atTop (𝓝 (scalarH1ToL2 q k)) := by
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp
    ((UniformSpace.Completion.denseRange_coe (α := SmoothCcTensorH1 q 0 0)) k)
  choose U hU using hv
  have hl : Tendsto (fun j => smoothToTensorH1Compl q 0 0 (U j)) atTop (𝓝 k) :=
    ht.congr' (Eventually.of_forall fun j => (hU j).symm)
  have hfixed : Lp.posPart (scalarH1ToL2 q k) = scalarH1ToL2 q k := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart (scalarH1ToL2 q k), hk] with x hp hx
    exact hp.trans (max_eq_left hx)
  refine ⟨U, ?_⟩
  simp only [scalar_pos_l2]
  rw [← hfixed]
  exact (Lp.continuous_posPart.tendsto _).comp (((scalarH1ToL2 q).continuous.tendsto k).comp hl)

private lemma measurable_curvature_expression
    {T V : Type*} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
    [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (F G : T × (V × V) → ℝ)
    (hF : Continuous F) (hG : Continuous G) (z : T → V) (hz : Measurable z) (a : V) :
    Measurable (fun t => -2 * F (t, (a, z t)) - G (t, (z t, z t))) :=
  (measurable_const.mul (hF.measurable.comp
    (measurable_id.prodMk (measurable_const.prodMk hz)))).sub
      (hG.measurable.comp (measurable_id.prodMk (hz.prodMk hz)))

section TimeData
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
  (q : SmoothRiemannianMetric I M) {lo hi C B KR KS : ℝ}
  (hb : ∀ t ∈ Icc lo hi,
    MetricUniformEquivalentOn (univ : Set M) q (S.family.metric t) C)
  (hA : ∀ t ∈ Icc lo hi, VectorConnectionBound q (S.family.metric t) B)
  (hR : ∀ t ∈ Icc lo hi, ∀ (x : M) (v : TangentSpace I x),
    |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
  (hSc : ∀ t ∈ Icc lo hi, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KS)
variable (N : ∀ t : (Icc lo hi), TensorL2 1 0 (S.family.metric t) → ScalarComparison.ScalarL2
  (S.family.metric t))
  (hN : ∀ t, LipschitzWith 1 (N t) ∧ ∀ U : SmoothCcTensor (S.family.metric t) 1 0,
    N t (U : TensorL2 1 0 (S.family.metric t)) =ᵐ[riemannianVolumeMeasure I M (S.family.metric t)]
      (fun x => Real.sqrt ((S.family.metric t).inner x (reconstructVectorField (S.family.metric
        t) U x)
        (reconstructVectorField (S.family.metric t) U x))))
  (L : (Icc lo hi) × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
  (hL : ∀ (t : (Icc lo hi)) (a : TensorH1Compl q 1 0),
    scalarTransport q (S.family.metric t) (hb t t.property) (L (t, a)) =
      N t (massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) a))
  (Z : (Icc lo hi) × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0)
  (hZ : ∀ (t : (Icc lo hi)) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
    (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
    let b := scalarH1PosPart q (L (t, a) - k)
    L (t, Z (t, (a, k))) = b ∧
    vectorMetricFamilyMass q S.family.metric hb hA t a (Z (t, (a, k))) -
      scalarMetricFamilyMass q S.family.metric hb t k b = scalarMetricFamilyMass q
        S.family.metric hb t b b)

private def excessMass (t : (Icc lo hi)) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0) : ℝ :=
  let b := scalarH1PosPart q (L (t, a) - k)
  scalarMetricFamilyMass q S.family.metric hb t b b

private def excessRate (t : (Icc lo hi)) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0) : ℝ :=
  -2 * ricciForm q S.family.metric hb hA hR t a (Z (t, (a, k))) -
    scalarForm q S.family.metric hb hA hSc t (Z (t, (a, k))) (Z (t, (a, k)))

include hN hL hZ in
private lemma data_alignment (t : (Icc lo hi)) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0)
    (hk : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) :
    let b := scalarTransport q (S.family.metric t) (hb t t.property) (scalarH1PosPart q (L (t,
      a) - k))
    let v := massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) a
    let w := massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) (Z (t, (a, k)))
    (∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric t), 0 ≤ b x ∧ b x ≤ N t v x) ∧
      N t w = b ∧ ⟪v, w⟫_ℝ = ⟪N t v, b⟫_ℝ :=
  native_alignment q (S.family.metric t) (hb t t.property) (hA t t.property) (N t) (hN t).1 (hN t).2
    (fun a => L (t, a)) (hL t) a (Z (t, (a, k))) k hk (hZ t a k hk).1 (hZ t a k hk).2

include hN hL hZ in
private lemma compact_variation (hS : IsSolutionOn S) (hlt : lo < hi)
    (hKD : (Icc lo hi) ⊆ D.regular) (X : Core (I := I) (M := M))
    (k : TensorH1Compl q 0 0) (f : M → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hfk : scalarH1ToL2 q k =ᵐ[riemannianVolumeMeasure I M q] f) (s t : (Icc lo hi)) :
    IntervalIntegrable
      (fun r => excessRate S q hb hA hR hSc Z (projIcc lo hi hlt.le r) (coreH1 q X) k)
      volume (s : ℝ) (t : ℝ) ∧
    excessMass S q hb L t (coreH1 q X) k - excessMass S q hb L s (coreH1 q X) k =
      ∫ r in (s : ℝ)..(t : ℝ),
        excessRate S q hb hA hR hSc Z (projIcc lo hi hlt.le r) (coreH1 q X) k := by
  have hk : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x := by
    filter_upwards [hfk] with x hx
    rw [hx]
    exact hf0 x
  let e : ℝ → ℝ := fun r => ∫ x, max (Real.sqrt ((S.family.metric r).inner x (X.val x) (X.val x)) -
    f x) 0 ^ 2 ∂riemannianVolumeMeasure I M (S.family.metric r)
  let d : ℝ → ℝ := fun r => ∫ x,
    -2 * (max (Real.sqrt ((S.family.metric r).inner x (X.val x) (X.val x)) - f x) 0 /
      Real.sqrt ((S.family.metric r).inner x (X.val x) (X.val x))) * ricciTensor
        (S.family.metric r) x (X.val x) (X.val x) -
      metricScalarAt (S.family.metric r) x * max (Real.sqrt ((S.family.metric r).inner x (X.val
        x) (X.val x)) - f x) 0 ^ 2
      ∂riemannianVolumeMeasure I M (S.family.metric r)
  have he (r : (Icc lo hi)) : excessMass S q hb L r (coreH1 q X) k = e r :=
    scalar_mass_square q (S.family.metric r) (hb r r.property) _ _
      (compact_excess_ae q (S.family.metric r) (hb r r.property) (hA r r.property) (N r) (hN r).2
        (fun a => L (r, a)) (hL r) X k f hfk)
  have hd (r : (Icc lo hi)) : excessRate S q hb hA hR hSc Z r (coreH1 q X) k = d r := by
    have ha := data_alignment S q hb hA N hN L hL Z hZ r (coreH1 q X) k hk
    dsimp only at ha
    rw [massTransport_core] at ha
    have hr := compact_curvature_pair (S.family.metric r) (hR r r.property) (hSc r r.property)
      (N r) (hN r).1 (hN r).2 X
      (massTransport q (S.family.metric r) (hb r r.property) (hA r r.property) (Z (r, (coreH1 q
        X, k))))
      _ ha.1 ha.2 f
      (compact_excess_ae q (S.family.metric r) (hb r r.property) (hA r r.property) (N r) (hN r).2
        (fun a => L (r, a)) (hL r) X k f hfk)
    change -2 * vectorL2RicciForm (S.family.metric r) (hR r r.property)
      (massTransport q (S.family.metric r) (hb r r.property) (hA r r.property) (coreH1 q X))
      (massTransport q (S.family.metric r) (hb r r.property) (hA r r.property) (Z (r, (coreH1 q
        X, k)))) -
      vectorL2ScalarForm (S.family.metric r) (hSc r r.property)
        (massTransport q (S.family.metric r) (hb r r.property) (hA r r.property) (Z (r, (coreH1
          q X, k))))
        (massTransport q (S.family.metric r) (hb r r.property) (hA r r.property) (Z (r, (coreH1
          q X, k)))) = _
    rw [massTransport_core]
    exact hr
  have hsub : uIcc (s : ℝ) (t : ℝ) ⊆ (Icc lo hi) := uIcc_subset_Icc s.property t.property
  have hFTC := vector_positiveExcess_integral_variation S hS X.val
    (compactlySupportedSmoothTangentSections_support X) f hf hf0 (fun _ hr => hKD (hsub hr))
  change IntervalIntegrable d volume (s : ℝ) (t : ℝ) ∧ e t - e s = ∫ r in (s : ℝ)..t, d r at hFTC
  have heq (r : ℝ) (hr : r ∈ uIcc (s : ℝ) (t : ℝ)) :
      d r = excessRate S q hb hA hR hSc Z (projIcc lo hi hlt.le r) (coreH1 q X) k := by
    rw [projIcc_of_mem hlt.le (hsub hr)]
    exact (hd ⟨r, hsub hr⟩).symm
  refine ⟨hFTC.1.congr (fun r hr => heq r (uIoc_subset_uIcc hr)), ?_⟩
  rw [he, he, hFTC.2]
  exact intervalIntegral.integral_congr heq

include hN hL hZ in
private lemma data_tendsto
    (hLc : Continuous (fun p => scalarH1ToL2 q (L p)))
    (t : Icc lo hi) {a : ℕ → TensorH1Compl q 1 0} {a₀ : TensorH1Compl q 1 0}
    {k : ℕ → TensorH1Compl q 0 0} {k₀ : TensorH1Compl q 0 0}
    (ha : Tendsto a atTop (𝓝 a₀))
    (hk : Tendsto (fun j => scalarH1ToL2 q (k j)) atTop (𝓝 (scalarH1ToL2 q k₀)))
    (hkpos : ∀ j, ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q (k j) x)
    (hk₀ : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k₀ x) :
    Tendsto (fun j => excessMass S q hb L t (a j) (k j)) atTop
      (𝓝 (excessMass S q hb L t a₀ k₀)) ∧
    Tendsto (fun j => excessRate S q hb hA hR hSc Z t (a j) (k j)) atTop
      (𝓝 (excessRate S q hb hA hR hSc Z t a₀ k₀)) := by
  let T := massTransport q (S.family.metric t) (hb t t.property) (hA t t.property)
  let b := fun a k => scalarTransport q (S.family.metric t) (hb t t.property)
    (scalarH1PosPart q (L (t, a) - k))
  have hlen : Tendsto (fun j => scalarH1ToL2 q (L (t, a j))) atTop
      (𝓝 (scalarH1ToL2 q (L (t, a₀)))) :=
    (hLc.tendsto (t, a₀)).comp (tendsto_const_nhds.prodMk_nhds ha)
  have hbase : Tendsto
      (fun j => scalarH1ToL2 q (scalarH1PosPart q (L (t, a j) - k j))) atTop
      (𝓝 (scalarH1ToL2 q (scalarH1PosPart q (L (t, a₀) - k₀)))) := by
    simp only [scalar_pos_l2, map_sub]
    exact (Lp.continuous_posPart.tendsto _).comp (hlen.sub hk)
  have hbL : Tendsto (fun j => b (a j) (k j)) atTop (𝓝 (b a₀ k₀)) := by
    dsimp only [b]
    simp only [scalarTransport_eq]
    exact ((scalarMeasureChange q (S.family.metric t) (hb t t.property)).continuous.tendsto _).comp
      hbase
  have hv : Tendsto (fun j => T (a j)) atTop (𝓝 (T a₀)) := (T.continuous.tendsto _).comp ha
  have hal := fun j => data_alignment S q hb hA N hN L hL Z hZ t (a j) (k j) (hkpos j)
  have hal₀ := data_alignment S q hb hA N hN L hL Z hZ t a₀ k₀ hk₀
  have hw : Tendsto (fun j => T (Z (t, (a j, k j)))) atTop (𝓝 (T (Z (t, (a₀, k₀))))) :=
    vector_aligned_strong (S.family.metric t) (N t) (hN t).1 (hN t).2 hv hbL
      (fun j => (hal j).1) hal₀.1 (fun j => (hal j).2) hal₀.2
  refine ⟨hbL.inner hbL, ?_⟩
  have hr := ((vectorL2RicciForm (S.family.metric t) (hR t t.property)).continuous₂.tendsto _).comp
    (hv.prodMk_nhds hw)
  have hs :=
    ((vectorL2ScalarForm (S.family.metric t) (hSc t t.property)).continuous₂.tendsto _).comp
      (hw.prodMk_nhds hw)
  exact (tendsto_const_nhds.mul hr).sub hs

include hN hL hZ in
private lemma rate_bound (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (t : Icc lo hi) (a : TensorH1Compl q 1 0)
      (k : TensorH1Compl q 0 0),
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
      ‖excessRate S q hb hA hR hSc Z t a k‖ ≤ G * ‖a‖ ^ 2 := by
  obtain ⟨A, hA1, hbound⟩ :=
    vectorMetricFamilyForms_bound q S.family.metric hb hA hR hSc hKR hKS
  refine ⟨(2 * KR + KS) * A, mul_nonneg (by positivity) (by linarith), ?_⟩
  intro t a k hk
  let v := massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) a
  let w := massTransport q (S.family.metric t) (hb t t.property) (hA t t.property) (Z (t, (a, k)))
  have ha := data_alignment S q hb hA N hN L hL Z hZ t a k hk
  have hn := physical_properties (S.family.metric t) (N t) (hN t).1 (hN t).2
  have hw : ‖w‖ ≤ ‖v‖ := by
    rw [← (hn w).1, ← (hn v).1, ha.2.1]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ha.1, (hn v).2] with x hx hvx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1, abs_of_nonneg hvx] using hx.2
  have hv : ‖v‖ ^ 2 ≤ A * ‖a‖ ^ 2 := by
    have hm := (hbound t a a).1
    change |⟪v, v⟫_ℝ| ≤ A * ‖a‖ * ‖a‖ at hm
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖v‖)] at hm
    simpa only [pow_two, mul_assoc] using hm
  have hr := vectorL2RicciForm_bound (S.family.metric t) (hR t t.property) v w
  have hs := vectorL2ScalarForm_bound (S.family.metric t) (hSc t t.property) w w
  change |-2 * vectorL2RicciForm (S.family.metric t) (hR t t.property) v w -
    vectorL2ScalarForm (S.family.metric t) (hSc t t.property) w w| ≤ _
  calc
    _ ≤ 2 * |vectorL2RicciForm (S.family.metric t) (hR t t.property) v w| +
        |vectorL2ScalarForm (S.family.metric t) (hSc t t.property) w w| := by
      simpa only [abs_mul, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
        abs_sub (-2 * vectorL2RicciForm (S.family.metric t) (hR t t.property) v w)
          (vectorL2ScalarForm (S.family.metric t) (hSc t t.property) w w)
    _ ≤ (2 * KR + KS) * ‖v‖ ^ 2 := by
      calc
        _ ≤ 2 * (KR * ‖v‖ * ‖w‖) + KS * ‖w‖ * ‖w‖ := by gcongr
        _ ≤ 2 * (KR * ‖v‖ * ‖v‖) + KS * ‖v‖ * ‖v‖ := by gcongr
        _ = _ := by ring
    _ ≤ (2 * KR + KS) * A * ‖a‖ ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hv (by positivity)

private lemma rate_measurable (hS : IsSolutionOn S) (hKD : Icc lo hi ⊆ D.regular)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS) (hZm : @Measurable _ _ (borel _) (borel _) Z)
    (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0) :
    Measurable (fun t => excessRate S q hb hA hR hSc Z t a k) := by
  let : MeasurableSpace (TensorH1Compl q 1 0) := borel _
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 1 0) := ⟨rfl⟩
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  change Measurable (fun t : Icc lo hi =>
    -2 * ricciForm q S.family.metric hb hA hR t a (Z (t, (a, k))) -
      scalarForm q S.family.metric hb hA hSc t (Z (t, (a, k))) (Z (t, (a, k))))
  have hc := curvature_continuous q S.family.metric hb hA hR hSc hS.smoothMetric hKD hKR hKS
  have hZm' : Measurable Z := hZm.mono OpensMeasurableSpace.borel_le le_rfl
  have hz : Measurable (fun t : Icc lo hi => Z (t, (a, k))) :=
    hZm'.comp (measurable_id.prodMk measurable_const)
  exact measurable_curvature_expression
    (fun p : (Icc lo hi) × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      ricciForm q S.family.metric hb hA hR p.1 p.2.1 p.2.2)
    (fun p : (Icc lo hi) × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      scalarForm q S.family.metric hb hA hSc p.1 p.2.1 p.2.2)
    hc.1 hc.2 (fun t => Z (t, (a, k))) hz a

include hN hL hZ in
private lemma completed_variation (hS : IsSolutionOn S) (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hLc : Continuous (fun p => scalarH1ToL2 q (L p)))
    (hZm : @Measurable _ _ (borel _) (borel _) Z)
    (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0)
    (hk : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) (s t : Icc lo hi) :
    IntervalIntegrable
      (fun r => excessRate S q hb hA hR hSc Z (projIcc lo hi hlt.le r) a k)
      volume (s : ℝ) (t : ℝ) ∧
    excessMass S q hb L t a k - excessMass S q hb L s a k =
      ∫ r in (s : ℝ)..(t : ℝ), excessRate S q hb hA hR hSc Z (projIcc lo hi hlt.le r) a k := by
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp ((denseRange_compactTangentTensorH1 q) a)
  choose X hX using hv
  have hXa : Tendsto (fun j => coreH1 q (X j)) atTop (𝓝 a) :=
    ht.congr' (Eventually.of_forall fun j => (hX j).symm)
  obtain ⟨U, hUk⟩ := scalar_approximation q k hk
  let a' := fun j => coreH1 q (X j)
  let k' := fun j => scalarH1PosPart q (smoothToTensorH1Compl q 0 0 (U j))
  let f := fun j x => max (TensorRSField.scalar0 (U j).toCcTensor.toSection x) 0
  have hcore (j : ℕ) : Continuous (f j) ∧ (∀ x, 0 ≤ f j x) ∧
      scalarH1ToL2 q (k' j) =ᵐ[riemannianVolumeMeasure I M q] f j := scalar_positive_core q (U j)
  have hkpos (j : ℕ) : ∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q (k' j) x := by
    filter_upwards [(hcore j).2.2] with x hx
    rw [hx]
    exact (hcore j).2.1 x
  have hconv (r : Icc lo hi) := data_tendsto S q hb hA hR hSc N hN L hL Z hZ hLc r
    hXa hUk hkpos hk
  obtain ⟨G, hG0, hG⟩ := rate_bound S q hb hA hR hSc N hN L hL Z hZ hKR hKS
  obtain ⟨R, hR0, hRn⟩ := (Metric.isBounded_range_of_tendsto _ hXa).exists_pos_norm_le
  let d := fun a k r => excessRate S q hb hA hR hSc Z (projIcc lo hi hlt.le r) a k
  have hdm (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0) : Measurable (d a k) :=
    (rate_measurable S q hb hA hR hSc Z hS hKD hKR hKS hZm a k).comp
      continuous_projIcc.measurable
  have hdi : IntervalIntegrable (d a k) volume (s : ℝ) (t : ℝ) := by
    rw [intervalIntegrable_iff']
    apply IntegrableOn.of_bound isCompact_uIcc.measure_lt_top (hdm a k).aestronglyMeasurable
      (G * ‖a‖ ^ 2)
    exact Eventually.of_forall fun r => hG (projIcc lo hi hlt.le r) a k hk
  have hdom (j : ℕ) (r : ℝ) : ‖d (a' j) (k' j) r‖ ≤ G * R ^ 2 := by
    apply (hG (projIcc lo hi hlt.le r) (a' j) (k' j) (hkpos j)).trans
    exact mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg _) hR0.le |>.mpr
      (hRn _ (mem_range_self j))) hG0
  have hint := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := (s : ℝ)) (b := (t : ℝ)) (l := atTop)
    (F := fun j => d (a' j) (k' j)) (f := d a k) (fun _ => G * R ^ 2)
    (Eventually.of_forall fun j => (hdm (a' j) (k' j)).aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun r _ => hdom j r)
    intervalIntegrable_const
    (Eventually.of_forall fun r _ => (hconv (projIcc lo hi hlt.le r)).2)
  have hFTC (j : ℕ) := compact_variation S q hb hA hR hSc N hN L hL Z hZ hS hlt hKD
    (X j) (k' j) (f j) (hcore j).1 (hcore j).2.1 (hcore j).2.2 s t
  refine ⟨hdi, tendsto_nhds_unique ((hconv t).1.sub (hconv s).1) ?_⟩
  exact hint.congr' (Eventually.of_forall fun j => (hFTC j).2.symm)

end TimeData

variable {D : RealTimeInterval}

/-- Actual positive-excess tests satisfy time-integrated variation for native completed data. -/
theorem exists_moving_vector_excess_integral_variation
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {lo hi C B KR KS : ℝ}
    (hlt : lo < hi) (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric t) C)
    (hA : ∀ t ∈ Icc lo hi, VectorConnectionBound q (S.family.metric t) B)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hR : ∀ t ∈ Icc lo hi, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc lo hi, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KS) :
    let g := S.family.metric
    let K := Icc lo hi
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
        ∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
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
          ∀ (s t : K),
            IntervalIntegrable (fun r => Q (projIcc lo hi hlt.le r)) volume (s : ℝ) (t : ℝ) ∧
            scalarMetricFamilyMass q g hb t (β t) (β t) -
              scalarMetricFamilyMass q g hb s (β s) (β s) =
                ∫ r in (s : ℝ)..(t : ℝ), Q (projIcc lo hi hlt.le r) := by
  intro g K
  obtain ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm, hL, hbound, htest, _⟩ :=
    exists_moving_vector_excess_tests.{_, _, _, 0} q g hS.smoothMetric isCompact_Icc hKD
      hb hA hKR hKS hR hSc
  refine ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm, hL, hbound, htest, ?_⟩
  intro a k hk β v w Q s t
  exact completed_variation S q hb hA hR hSc N hN L hL Z
    (fun t a k hk => ⟨(htest t a k hk).1, (htest t a k hk).2.1⟩)
    hS hlt hKD hKR hKS hLc hZm a k hk s t

end DifferentialGeometry.PDE.RicciFlow
