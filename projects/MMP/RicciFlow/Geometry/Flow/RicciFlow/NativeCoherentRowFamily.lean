/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily
import RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowComparison

/-! # Actual conjugate-row sources for one native proper-domain family -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- All three sharp comparisons use the two actual selected local row sources. -/
def nativeSelectedRowSourceComparison
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT)
    (bU : Lp ℝ 2 (riemannianVolumeMeasure I U ((solutionOnRestrictOpen S U).family.metric c)))
    (bV : Lp ℝ 2 (riemannianVolumeMeasure I V ((solutionOnRestrictOpen S V).family.metric c))) :
    Prop :=
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let q := S.family.metric c
  let qU := (solutionOnRestrictOpen S U).family.metric c
  let gU := fun t => (solutionOnRestrictOpen S U).family.metric (c - t)
  let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
  let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
  let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
  let Ks := (exists_unique_native_nested_scalar_H1_transport q hVU).choose
  let Lv := (exists_unique_native_vector_open_extension qU W).choose
  let Ls := scalarOpenL2Isometry qU W
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let hbU := FU.metricBound
  let hAU := FU.connectionBound
  let rev := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    (show c - t ∈ Icc (c - T) c from ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
  let hbUrev := fun t ht => hbU (c - t) (rev t ht)
  let aU := fun t ht => hAU (c - t) (rev t ht)
  let Ft := fun t : Icc (0 : ℝ) T => vectorL2MetricEquiv qU (gU t) (hbUrev t t.property)
  let N := fun t : Icc (0 : ℝ) T =>
    (VectorPhysicalNorm.exists_unique_physical_vector_norm (gU t)).choose
  let PvU := FU.vectorL2
  let QvU := FU.vectorH1
  let PsU := FU.scalarL2
  let QsU := FU.scalarH1
  let PvV := FV.vectorL2
  let QvV := FV.vectorH1
  let PsV := FV.scalarL2
  let QsV := FV.scalarH1
  ∀ (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
  let MU := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
  let MV := (exists_unique_native_source_open_extension q V Z hZ hunit).choose_spec.1.2.choose
  let avU := QvU (MU bU)
  let vvU := PvU (MU bU)
  let asU := QsU bU
  let vsU := PsU bU
  let avV := QvV (MV bV)
  let vvV := PvV (MV bV)
  let asV := QsV bV
  let vsV := PsV bV
  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U qU,
    N t (Ft t (vvU t - Lv (Jv.symm (vvV t)))) x ≤ (vsU t - Ls (Js.symm (vsV t))) x) ∧
  (∀ t : Icc (0 : ℝ) T, ∀ᵐ x ∂riemannianVolumeMeasure I U (gU t),
    N t (Ft t (vvU t - Lv (Jv.symm (vvV t)))) x ≤ (vsU t - Ls (Js.symm (vsV t))) x) ∧
  (∀ᵐ r ∂ν, ∀ᵐ x ∂riemannianVolumeMeasure I U (gU (pt r)),
    N (pt r) (TensorH1ComplToTensorL2 (gU (pt r)) 1 0
      (vectorH1MetricEquiv qU (gU (pt r)) (hbUrev (pt r) (pt r).property)
        (aU (pt r) (pt r).property)
        (avU r - vectorOpenH1Isometry qU W (Kv.symm (avV r))))) x ≤
    scalarH1ToL2 (gU (pt r))
      (scalarH1MetricEquiv qU (gU (pt r)) (hbUrev (pt r) (pt r).property)
        (asU r - scalarOpenH1Isometry qU W (Ks.symm (asV r)))) x)

/-- One operator family with actual locally L2 row data, full-row upper bounds and
sharp comparisons for the independently selected row restrictions. -/
def nativeCoherentRowFamilyContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) : Prop :=
  let O := {U : TopologicalSpace.Opens M // IsCompact (closure (U : Set M))}
  ∃ F : ∀ U : O,
    let : SigmaCompactSpace U.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.val.isOpen)
    NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U.val) hT,
  ∃ b : ∀ U : O,
    let : SigmaCompactSpace U.val := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.val.isOpen)
    Lp ℝ 2 (riemannianVolumeMeasure I U.val
      ((solutionOnRestrictOpen S U.val).family.metric c)),
    (∀ U : O,
      let : SigmaCompactSpace U.val := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.val.isOpen)
      let qU := (solutionOnRestrictOpen S U.val).family.metric c
      let gU := fun t => (solutionOnRestrictOpen S U.val).family.metric (c - t)
      (b U =ᵐ[riemannianVolumeMeasure I U.val qU] (fun x : U.val => k c (x : M))) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I U.val qU, 0 ≤ b U x) ∧
      (∀ t : Icc (0 : ℝ) T,
        (∀ᵐ x ∂riemannianVolumeMeasure I U.val qU,
          (F U).scalarL2 (b U) t x ≤ k (c - t) (x : M)) ∧
        (∀ᵐ x ∂riemannianVolumeMeasure I U.val (gU t),
          (F U).scalarL2 (b U) t x ≤ k (c - t) (x : M)))) ∧
    (∀ (U V : O) (hVU : V.val ≤ U.val),
      let : SigmaCompactSpace U.val := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.val.isOpen)
      let : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      let W := nestedOpen (U := U.val) (V := V.val)
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
      let q := S.family.metric c
      let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
      let rW0 := (exists_unique_scalar_open_L2_restriction (q.restrictOpen U.val) W).choose
      Js (rW0 (b U)) = b V ∧
      nativeSelectedRowSourceComparison S hT hVU (F U) (F V) (b U) (b V))


private lemma native_scalar_initial
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) :
    F.scalarL2 u ⟨0, le_rfl, hT.le⟩ = u := by
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  obtain ⟨p, _hm, _hd, hi, _ha, ht⟩ := F.scalarWeak u
  have hzero (a b : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      scalarL2MetricFamilyMass q g hb ⟨0, le_rfl, hT.le⟩ a b = ⟪a, b⟫_ℝ := by
    rw [(scalarL2MetricFamilyMass_pair q g hb ⟨0, le_rfl, hT.le⟩ a b).2]
    simp only [g, sub_zero, q]
    rw [L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun x => mul_comm _ _
  have hp (z : TensorH1Compl q 0 0) :
      ⟪F.scalarL2 u ⟨0, le_rfl, hT.le⟩, scalarH1ToL2 q z⟫_ℝ =
        ⟪u, scalarH1ToL2 q z⟫_ℝ := by
    have hz := ht ⟨0, le_rfl, hT.le⟩ z
    rw [hzero] at hz
    change _ = p.toFun 0 z at hz
    rw [timeH1.toFun_zero, hi] at hz
    exact hz
  apply ext_inner_right ℝ
  have he := (scalarH1ToL2_denseRange q).equalizer
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) (funext hp)
  intro z
  exact congrFun he z

private lemma actual_row_restriction
    (q : SmoothRiemannianMetric I M) (f : M → ℝ)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (bU : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)))
    (bV : Lp ℝ 2 (riemannianVolumeMeasure I V (q.restrictOpen V)))
    (hU : bU =ᵐ[riemannianVolumeMeasure I U (q.restrictOpen U)]
      (fun x : U => f (x : M)))
    (hV : bV =ᵐ[riemannianVolumeMeasure I V (q.restrictOpen V)]
      (fun x : V => f (x : M))) :
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let R := (exists_unique_scalar_open_L2_restriction (q.restrictOpen U) W).choose
    Js (R bU) = bV := by
  intro W _σW Js R
  have hr := (exists_unique_scalar_open_L2_restriction (q.restrictOpen U) W).choose_spec.1.1 bU
  have hu := ae_restrict_of_ae (s := (W : Set U)) hU
  rw [← map_riemannianVolumeMeasure_restrictOpen (q.restrictOpen U) W] at hu
  have huW := W.isOpenEmbedding'.measurableEmbedding.ae_map_iff.mp hu
  have he := (exists_unique_native_nested_scalar_transport q hVU).2.1
  have hrV := he.quasiMeasurePreserving.ae hr
  have huV := he.quasiMeasurePreserving.ae huW
  have hJ := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose_spec.1.1 (R bU)
  apply Lp.ext
  filter_upwards [hJ, hrV, huV, hV] with x hJx hrx hux hvx
  exact hJx.trans (hrx.trans (hux.trans hvx.symm))

open private scalar_comparison_for_any_bound from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowVectorDomination in
private lemma selected_scalar_below_row
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    (U : TopologicalSpace.Opens M) (hU : IsCompact (closure (U : Set M)))
    [SigmaCompactSpace U] {c T : ℝ} (hT : 0 < T)
    (hKD : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (b : Lp ℝ 2 (riemannianVolumeMeasure I U ((solutionOnRestrictOpen S U).family.metric c)))
    (hbval : b =ᵐ[riemannianVolumeMeasure I U ((solutionOnRestrictOpen S U).family.metric c)]
      (fun x : U => k c (x : M))) :
    ∀ t : Icc (0 : ℝ) T,
      (∀ᵐ x ∂riemannianVolumeMeasure I U ((solutionOnRestrictOpen S U).family.metric c),
        F.scalarL2 b t x ≤ k (c - t) (x : M)) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I U ((solutionOnRestrictOpen S U).family.metric (c - t)),
        F.scalarL2 b t x ≤ k (c - t) (x : M)) := by
  have hreg (t) (ht : t ∈ Icc (0 : ℝ) T) : c - t ∈ D.regular :=
    hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  obtain ⟨p, hm, hd, _hi, ha, _ht⟩ := F.scalarWeak b
  apply scalar_comparison_for_any_bound S hS k hk hpos hheat hU U subset_closure
    hT hreg F.metricConstant hb (F.scalarH1 b) p hm hd
    (F.scalarL2 b) (F.scalarL2 b).continuous ha
  rw [native_scalar_initial (solutionOnRestrictOpen S U) hT F b]
  exact hbval.mono fun _ hx => le_of_eq hx


set_option maxHeartbeats 2000000 in
-- Finite local budget for the exact restricted-bundle source substitution.
private lemma selected_row_comparison
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT)
    (bU : Lp ℝ 2 (riemannianVolumeMeasure I U ((solutionOnRestrictOpen S U).family.metric c)))
    (bV : Lp ℝ 2 (riemannianVolumeMeasure I V ((solutionOnRestrictOpen S V).family.metric c)))
    (hbU : ∀ᵐ x ∂riemannianVolumeMeasure I U ((solutionOnRestrictOpen S U).family.metric c),
      0 ≤ bU x)
    (hcomp : nativeSelectedLocalSourceComparison S hT hVU FU FV)
    (hcompat :
      let W := nestedOpen (U := U) (V := V)
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
      let Js := (exists_unique_native_nested_scalar_transport (S.family.metric c) hVU).2.2.2.choose
      let R :=
        (exists_unique_scalar_open_L2_restriction ((S.family.metric c).restrictOpen U) W).choose
      Js (R bU) = bV) :
    nativeSelectedRowSourceComparison S hT hVU FU FV bU bV := by
  dsimp only at hcompat
  subst bV
  unfold nativeSelectedRowSourceComparison
  intro W _σW q qU gU Jv Js Kv Ks Lv Ls ν pt hb hA rev hbRev aU Ft N
    PvU QvU PsU QsU PvV QvV PsV QsV Z hZ hunit MU MV
  exact hcomp Z hZ hunit bU hbU

open private precompact_scalar_l2 from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowVectorDomination in
/-- Actual row restrictions feed a single family, obey canonical compatibility,
remain below the full row and satisfy all three sharp nested comparisons. -/
theorem exists_native_coherent_row_family
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) :
    nativeCoherentRowFamilyContract (c := c) S k hT := by
  classical
  unfold nativeCoherentRowFamilyContract
  intro O
  obtain ⟨F, hF⟩ := exists_native_coherent_proper_evolution_family S hS hT hKD
  have he (U : O) :
      let : SigmaCompactSpace U.val := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.val.isOpen)
      ∃ b : Lp ℝ 2 (riemannianVolumeMeasure I U.val
        ((solutionOnRestrictOpen S U.val).family.metric c)),
        b =ᵐ[riemannianVolumeMeasure I U.val
          ((solutionOnRestrictOpen S U.val).family.metric c)]
          (fun x : U.val => k c (x : M)) := by
    intro _σ
    exact precompact_scalar_l2 (S.family.metric c) (k c) U.property U.val subset_closure
  let b := fun U : O => (he U).choose
  have hb (U : O) := (he U).choose_spec
  have hn (U : O) :
      let : SigmaCompactSpace U.val := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.val.isOpen)
      ∀ᵐ x ∂riemannianVolumeMeasure I U.val
        ((solutionOnRestrictOpen S U.val).family.metric c), 0 ≤ b U x := by
    intro _σ
    filter_upwards [hb U] with x hx
    rw [hx]
    exact (hpos c (hKD ⟨sub_le_self c hT.le, le_rfl⟩) x).le
  refine ⟨F, b, ?_, ?_⟩
  · intro U _σU qU gU
    exact ⟨hb U, hn U, selected_scalar_below_row S hS k hk hpos hheat U.val U.property
      hT hKD (F U) (b U) (hb U)⟩
  · intro U V hVU _σU _σV W _σW q Js rW0
    have hc := actual_row_restriction (S.family.metric c) (k c) hVU
      (b U) (b V) (hb U) (hb V)
    exact ⟨hc, selected_row_comparison S hT hVU (F U) (F V)
      (b U) (b V) (hn U) (hF U V hVU) hc⟩

end DifferentialGeometry.PDE.RicciFlow
end
