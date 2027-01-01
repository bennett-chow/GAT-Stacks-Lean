/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorRowLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeVectorMetricRestriction

/-! # Moving physical domination of canonical local vector limits -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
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

/-- The actual canonical local vector density obeys the original moving row bound. -/
def nativeCanonicalVectorPhysicalBoundContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) : Prop :=
  let q := S.family.metric c
  let O := {A : TopologicalSpace.Opens M // IsCompact (closure (A : Set M))}
  let : ∀ A : O, SigmaCompactSpace A.val := fun A => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I A.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∃ hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT,
    ∀ (A : O) (Z : Test)
      (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S A.val) hT)
      (t : Icc (0 : ℝ) T),
    let gA := (S.family.metric (c - t)).restrictOpen A.val
    let hb := F.metricBound (c - t) ⟨sub_le_sub_left t.property.2 c,
      sub_le_self c t.property.1⟩
    let Ft := vectorL2MetricEquiv (q.restrictOpen A.val) gA hb
    let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm gA).choose
    ∀ᵐ x ∂riemannianVolumeMeasure I A.val gA,
      N (Ft (hc.choose A Z t)) x ≤ k (c - t) (x : M)

private lemma nested_metric_transport (q h : SmoothRiemannianMetric I M)
    {U A : TopologicalSpace.Opens M} (hAU : A ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace A] {CA CW : ℝ}
    (hbA : MetricUniformEquivalentOn (univ : Set A) (q.restrictOpen A) (h.restrictOpen A) CA) :
    let W := nestedOpen (U := U) (V := A)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    ∀ hbW : MetricUniformEquivalentOn (univ : Set W) ((q.restrictOpen U).restrictOpen W)
        ((h.restrictOpen U).restrictOpen W) CW,
    let Jq := (exists_unique_native_nested_vector_transport q hAU).choose
    let Jh := (exists_unique_native_nested_vector_transport h hAU).choose
    let FW := vectorL2MetricEquiv ((q.restrictOpen U).restrictOpen W)
      ((h.restrictOpen U).restrictOpen W) hbW
    let FA := vectorL2MetricEquiv (q.restrictOpen A) (h.restrictOpen A) hbA
    ∀ v : TensorL2 1 0 ((q.restrictOpen U).restrictOpen W), Jh (FW v) = FA (Jq v) := by
  intro W _σW hbW Jq Jh FW FA v
  refine (denseRange_compactTangentTensorL2 ((q.restrictOpen U).restrictOpen W)).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  obtain ⟨Y, hY, hqY⟩ := (exists_unique_native_nested_vector_transport q hAU).choose_spec.1.1 X
  obtain ⟨Z, hZ, hhZ⟩ := (exists_unique_native_nested_vector_transport h hAU).choose_spec.1.1 X
  have hyz : Y = Z := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    exact (hY x).trans (hZ x).symm
  change Jh (vectorL2MetricEquiv _ _ hbW
    (compactTangentTensorEquiv ((q.restrictOpen U).restrictOpen W) X)) =
    vectorL2MetricEquiv _ _ hbA
      (Jq (compactTangentTensorEquiv ((q.restrictOpen U).restrictOpen W) X))
  rw [vectorL2MetricEquiv_tangent, hhZ, hqY, vectorL2MetricEquiv_tangent, hyz]
open private vector_nested_restrict_extension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalVectorRowLimit in
open private ae_open from RicciFlow.Analysis.Integration.L2.ScalarOpenRestriction in
private lemma localized_sharp_bound (q h : SmoothRiemannianMetric I M)
    {U A : TopologicalSpace.Opens M} (hAU : A ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace A] {CU CA : ℝ}
    (hbU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (h.restrictOpen U) CU)
    (hbA : MetricUniformEquivalentOn (univ : Set A) (q.restrictOpen A) (h.restrictOpen A) CA) :
    let R := (exists_unique_native_vector_open_L2_restriction q A).choose
    let L := (exists_unique_native_vector_open_extension q U).choose
    let FU := vectorL2MetricEquiv (q.restrictOpen U) (h.restrictOpen U) hbU
    let FA := vectorL2MetricEquiv (q.restrictOpen A) (h.restrictOpen A) hbA
    let NU := (VectorPhysicalNorm.exists_unique_physical_vector_norm (h.restrictOpen U)).choose
    let NA := (VectorPhysicalNorm.exists_unique_physical_vector_norm (h.restrictOpen A)).choose
    ∀ (u : TensorL2 1 0 (q.restrictOpen U)) (f : M → ℝ),
      (∀ᵐ x ∂riemannianVolumeMeasure I U (h.restrictOpen U), NU (FU u) x ≤ f (x : M)) →
      ∀ᵐ x ∂riemannianVolumeMeasure I A (h.restrictOpen A), NA (FA (R (L u))) x ≤ f (x : M) := by
  intro R L FU FA NU NA u f hf
  let W := nestedOpen (U := U) (V := A)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  have hbW : MetricUniformEquivalentOn (univ : Set W) ((q.restrictOpen U).restrictOpen W)
      ((h.restrictOpen U).restrictOpen W) CU :=
    ⟨hbU.1, fun x _ v => by
      simpa only [SmoothRiemannianMetric.restrictOpen_inner] using hbU.2 x.val (mem_univ _) v⟩
  let Rq := (exists_unique_native_vector_open_L2_restriction (q.restrictOpen U) W).choose
  let Rh := (exists_unique_native_vector_open_L2_restriction (h.restrictOpen U) W).choose
  let Rs := (exists_unique_scalar_open_L2_restriction (h.restrictOpen U) W).choose
  let Jq := (exists_unique_native_nested_vector_transport q hAU).choose
  let Jh := (exists_unique_native_nested_vector_transport h hAU).choose
  let Js := (exists_unique_native_nested_scalar_transport h hAU).2.2.2.choose
  let NW := (VectorPhysicalNorm.exists_unique_physical_vector_norm
    ((h.restrictOpen U).restrictOpen W)).choose
  let FW := vectorL2MetricEquiv ((q.restrictOpen U).restrictOpen W)
    ((h.restrictOpen U).restrictOpen W) hbW
  have he1 : Jq (Rq u) = R (L u) := vector_nested_restrict_extension q hAU u
  have he2 : Jh (FW (Rq u)) = FA (Jq (Rq u)) := nested_metric_transport q h hAU hbA hbW (Rq u)
  have he3 : Rh (FU u) = FW (Rq u) :=
    native_vector_metric_restriction (q.restrictOpen U) (h.restrictOpen U) hbU W hbW u
  have he : FA (R (L u)) = Jh (Rh (FU u)) :=
    (congrArg FA he1).symm.trans (he2.symm.trans (congrArg Jh he3).symm)
  have hn : NA (Jh (Rh (FU u))) = Js (NW (Rh (FU u))) :=
    (native_nested_source_order h hAU).2.2.2.2.1 (Rh (FU u))
  have hr : NW (Rh (FU u)) = Rs (NU (FU u)) :=
    (exists_unique_native_vector_open_L2_restriction (h.restrictOpen U) W).choose_spec.1.2.2.2.2.1
      (FU u)
  let l := Rs (NU (FU u))
  have hl : ∀ᵐ x ∂riemannianVolumeMeasure I W ((h.restrictOpen U).restrictOpen W),
      l x ≤ f ((x : U) : M) := by
    filter_upwards [(exists_unique_scalar_open_L2_restriction (h.restrictOpen U) W).choose_spec.1.1
      (NU (FU u)), ae_open (h.restrictOpen U) W _ hf] with x hx hy
    exact hx.trans_le hy
  have hm := (exists_unique_native_nested_scalar_transport h hAU).2.1
  have ht := hm.quasiMeasurePreserving.tendsto_ae.eventually hl
  have hj := (exists_unique_native_nested_scalar_transport h hAU).2.2.2.choose_spec.1.1 l
  rw [he, hn, hr]
  filter_upwards [hj, ht] with x hx hy
  exact hx.trans_le hy
private local instance : SigmaCompactSpace (⊥ : TopologicalSpace.Opens M) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (show IsSigmaCompact ((⊥ : TopologicalSpace.Opens M) : Set M) from
      isCompact_empty.isSigmaCompact)

private lemma row_domination_of_empty
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FE : NativeSlabEvolution (c := c)
      (solutionOnRestrictOpen S (⊥ : TopologicalSpace.Opens M)) hT)
    (bU : Lp ℝ 2 (riemannianVolumeMeasure I U ((S.family.metric c).restrictOpen U)))
    (bE : Lp ℝ 2 (riemannianVolumeMeasure I (⊥ : TopologicalSpace.Opens M)
      ((S.family.metric c).restrictOpen ⊥)))
    (hbE : bE = 0)
    (hcmp : nativeSelectedRowSourceComparison S hT (show (⊥ : TopologicalSpace.Opens M) ≤ U
      from bot_le) FU FE bU bE) :
    let q := S.family.metric c
    ∀ (Z : ∀ x : M, TangentSpace I x)
      (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
    let Mult := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
    ∀ t : Icc (0 : ℝ) T,
    let gU := (S.family.metric (c - t)).restrictOpen U
    let hb := FU.metricBound (c - t) ⟨sub_le_sub_left t.property.2 c,
      sub_le_self c t.property.1⟩
    let Ft := vectorL2MetricEquiv (q.restrictOpen U) gU hb
    let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm gU).choose
    ∀ᵐ x ∂riemannianVolumeMeasure I U gU,
      N (Ft (FU.vectorL2 (Mult bU) t)) x ≤ FU.scalarL2 bU t x := by
  intro q Z hZ hunit Mult t gU hb Ft N
  have hv0 : FE.vectorL2 0 t = 0 := by rw [map_zero]; rfl
  have hs0 : FE.scalarL2 0 t = 0 := by rw [map_zero]; rfl
  let W := nestedOpen (U := U) (V := (⊥ : TopologicalSpace.Opens M))
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let Jv := (exists_unique_native_nested_vector_transport q
    (show (⊥ : TopologicalSpace.Opens M) ≤ U from bot_le)).choose
  let Js := (exists_unique_native_nested_scalar_transport q
    (show (⊥ : TopologicalSpace.Opens M) ≤ U from bot_le)).2.2.2.choose
  let Lv := (exists_unique_native_vector_open_extension (q.restrictOpen U) W).choose
  let Ls := scalarOpenL2Isometry (q.restrictOpen U) W
  let ME := (exists_unique_native_source_open_extension q ⊥ Z hZ hunit).choose_spec.1.2.choose
  let vU : TensorL2 1 0 (q.restrictOpen U) := FU.vectorL2 (Mult bU) t
  let vE : TensorL2 1 0 (q.restrictOpen ⊥) := FE.vectorL2 (ME bE) t
  let sU : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)) := FU.scalarL2 bU t
  let sE : Lp ℝ 2 (riemannianVolumeMeasure I (⊥ : TopologicalSpace.Opens M)
    (q.restrictOpen ⊥)) := FE.scalarL2 bE t
  have hvE : vE = 0 := by
    change FE.vectorL2 (ME bE) t = 0
    rw [hbE, map_zero]
    exact hv0
  have hsE : sE = 0 := by
    change FE.scalarL2 bE t = 0
    rw [hbE]
    exact hs0
  have hh : ∀ᵐ x ∂riemannianVolumeMeasure I U gU,
      N (Ft (vU - Lv (Jv.symm vE))) x ≤ (sU - Ls (Js.symm sE)) x :=
    (hcmp Z hZ hunit).2.1 t
  have hh' : ∀ᵐ x ∂riemannianVolumeMeasure I U gU, N (Ft vU) x ≤ sU x := by
    simpa only [hvE, hsE, map_zero, sub_zero] using hh
  exact hh'

open private precompact_scalar_l2 from
  RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowVectorDomination in
private lemma physical_bound_of_local_limit (q h : SmoothRiemannianMetric I M)
    (U : ℕ → TopologicalSpace.Opens M) [∀ n, SigmaCompactSpace (U n)]
    (C : ℕ → ℝ)
    (hbU : ∀ n, MetricUniformEquivalentOn (univ : Set (U n))
      (q.restrictOpen (U n)) (h.restrictOpen (U n)) (C n))
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (hA : IsCompact (closure (A : Set M))) {CA : ℝ}
    (hbA : MetricUniformEquivalentOn (univ : Set A) (q.restrictOpen A) (h.restrictOpen A) CA)
    (hAU : ∀ᶠ n in atTop, A ≤ U n)
    (v : ∀ n, TensorL2 1 0 (q.restrictOpen (U n))) (f : C^∞⟮I, M; ℝ⟯)
    (hdom : ∀ n, ∀ᵐ x ∂riemannianVolumeMeasure I (U n) (h.restrictOpen (U n)),
      (VectorPhysicalNorm.exists_unique_physical_vector_norm (h.restrictOpen (U n))).choose
        (vectorL2MetricEquiv (q.restrictOpen (U n)) (h.restrictOpen (U n)) (hbU n) (v n)) x ≤
          f (x : M)) :
    let R := (exists_unique_native_vector_open_L2_restriction q A).choose
    let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
    let FA := vectorL2MetricEquiv (q.restrictOpen A) (h.restrictOpen A) hbA
    let NA := (VectorPhysicalNorm.exists_unique_physical_vector_norm (h.restrictOpen A)).choose
    ∀ w : TensorL2 1 0 (q.restrictOpen A),
      Tendsto (fun n => R (L n (v n))) atTop (𝓝 w) →
      ∀ᵐ x ∂riemannianVolumeMeasure I A (h.restrictOpen A), NA (FA w) x ≤ f (x : M) := by
  intro R L FA NA w hw
  obtain ⟨b, hb⟩ := precompact_scalar_l2 h f hA A subset_closure
  have hc : Tendsto (fun n => FA (R (L n (v n)))) atTop (𝓝 (FA w)) :=
    FA.continuous.continuousAt.tendsto.comp hw
  have hn : ∀ᶠ n in atTop, ∀ᵐ x ∂riemannianVolumeMeasure I A (h.restrictOpen A),
      NA (FA (R (L n (v n)))) x ≤ b x := by
    filter_upwards [hAU] with n hn
    have hd := localized_sharp_bound q h hn (hbU n) hbA (v n) f (hdom n)
    filter_upwards [hd, hb] with x hx hb
    exact hx.trans_eq hb.symm
  have he := (VectorPhysicalNorm.exists_unique_physical_vector_norm
    (h.restrictOpen A)).choose_spec.1.2.2.2.2
      (fun n => FA (R (L n (v n)))) (FA w) (fun _ => b) b hc tendsto_const_nhds hn
  filter_upwards [he, hb] with x hx hb
  exact hx.trans_eq hb

set_option maxHeartbeats 2400000 in
-- The assembly specializes dependent canonical and coherent families on one exhaustion.
/-- The canonical compatible local density obeys the sharp original moving row bound. -/
theorem exists_native_canonical_vector_physical_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) :
    nativeCanonicalVectorPhysicalBoundContract (c := c) S k hT := by
  classical
  unfold nativeCanonicalVectorPhysicalBoundContract
  intro q O _σO Test
  let hc := exists_native_canonical_vector_row_limit S hS k hk hpos hheat hT hKD
  refine ⟨hc, ?_⟩
  intro A Z F t gA hb Ft N
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  let U : ℕ → TopologicalSpace.Opens M := fun n => ⟨interior (K n), isOpen_interior⟩
  have hU (n : ℕ) : IsCompact (closure (U n : Set M)) :=
    (K.isCompact n).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact n).isClosed)
  have hmU : Monotone U := fun _ _ h => interior_mono (K.subset h)
  have hcU : (⋃ n, (U n : Set M)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n + 1, K.subset_interior_succ n hn⟩
  let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
  obtain ⟨F0, b0, hb0, hcmp⟩ := exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  let FU := fun n => F0 ⟨U n, hU n⟩
  let bU := fun n => b0 ⟨U n, hU n⟩
  have hbU (n) : bU n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
      (fun x : U n => k c (x : M)) := (hb0 ⟨U n, hU n⟩).1
  have hE : IsCompact (closure ((⊥ : TopologicalSpace.Opens M) : Set M)) := by
    change IsCompact (closure (∅ : Set M))
    rw [closure_empty]
    exact isCompact_empty
  let E0 : O := ⟨⊥, hE⟩
  have hbE : b0 E0 = 0 := by
    apply Lp.ext
    filter_upwards [] with x
    exact False.elim x.property
  let Mult := fun n => (exists_unique_native_source_open_extension q (U n)
    Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose
  let v : ∀ n, TensorL2 1 0 (q.restrictOpen (U n)) :=
    fun n => (FU n).vectorL2 (Mult n (bU n)) t
  let R := (exists_unique_native_vector_open_L2_restriction q A.val).choose
  let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
  have hconv : Tendsto (fun n => R (L n (v n))) atTop (𝓝 (hc.choose A Z t)) :=
    hc.choose_spec.1 A Z U hU hmU hcU FU bU hbU t
  have hbUn (n : ℕ) : MetricUniformEquivalentOn (univ : Set (U n))
      (q.restrictOpen (U n)) ((S.family.metric (c - t)).restrictOpen (U n))
      (FU n).metricConstant :=
    (FU n).metricBound (c - t) ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
  have hdom (n : ℕ) : ∀ᵐ x ∂riemannianVolumeMeasure I (U n)
      ((S.family.metric (c - t)).restrictOpen (U n)),
      (VectorPhysicalNorm.exists_unique_physical_vector_norm
        ((S.family.metric (c - t)).restrictOpen (U n))).choose
          (vectorL2MetricEquiv (q.restrictOpen (U n))
            ((S.family.metric (c - t)).restrictOpen (U n)) (hbUn n) (v n)) x ≤
              k (c - t) (x : M) := by
    have hd := row_domination_of_empty S hT (U n) (FU n) (F0 E0) (bU n) (b0 E0) hbE
      (hcmp ⟨U n, hU n⟩ E0 bot_le).2 Z.val Z.property.1 Z.property.2 t
    have hu := ((hb0 ⟨U n, hU n⟩).2.2 t).2
    filter_upwards [hd, hu] with x hx hy
    exact hx.trans hy
  obtain ⟨K0, hK0⟩ := A.property.elim_directed_cover (fun n => (U n : Set M))
    (fun n => (U n).isOpen) (by rw [hcU]; exact subset_univ _)
    (Monotone.directed_le (fun i j hij => hmU hij))
  have hAU : ∀ᶠ n in atTop, A.val ≤ U n := by
    filter_upwards [eventually_ge_atTop K0] with n hn
    exact (subset_closure.trans hK0).trans (hmU hn)
  have hout := physical_bound_of_local_limit q (S.family.metric (c - t)) U
    (fun n => (FU n).metricConstant) hbUn A.val A.property hb hAU v (k (c - t)) hdom
    (hc.choose A Z t) hconv
  exact hout

end DifferentialGeometry.PDE.RicciFlow
end
