/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalVectorRowLimit

/-! # Canonical compatible local vector row limits -/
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

set_option maxHeartbeats 400000 in
-- Elaborates the dependent family on all original opens and actual bounded tests.
/-- One compatible family of actual local vector limits works for every original
proper exhaustion and all native evolution/row-representative choices. -/
def nativeCanonicalVectorRowLimitContract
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
  ∃ w : ∀ A : O, Test → Icc (0 : ℝ) T → TensorL2 1 0 (q.restrictOpen A.val),
    (∀ (A : O) (Z : Test),
      let R := (exists_unique_native_vector_open_L2_restriction q A.val).choose
      ∀ (U : ℕ → TopologicalSpace.Opens M)
        (_hU : ∀ n, IsCompact (closure (U n : Set M))) (_hmono : Monotone U)
        (_hcover : (⋃ n, (U n : Set M)) = univ),
      let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
      ∀ (F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
        (b : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))))
        (_hb : ∀ n, b n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
          (fun x : U n => k c (x : M))),
      let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
      let Mult := fun n => (exists_unique_native_source_open_extension q (U n)
        Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose
      ∀ t : Icc (0 : ℝ) T,
        Tendsto (fun n => R (L n ((F n).vectorL2 (Mult n (b n)) t))) atTop (𝓝 (w A Z t))) ∧
    ∀ (A B : O) (hAB : A.val ≤ B.val) (Z : Test),
      let W := nestedOpen (U := B.val) (V := A.val)
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
      let J := (exists_unique_native_nested_vector_transport q hAB).choose
      let R := (exists_unique_native_vector_open_L2_restriction (q.restrictOpen B.val) W).choose
      ∀ t : Icc (0 : ℝ) T, J (R (w B Z t)) = w A Z t

private lemma limits_eq_of_controlled_difference
    {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (u v : ℕ → V) (a b : ℕ → W) (u₀ v₀ : V) (l : W)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (ha : Tendsto a atTop (𝓝 l)) (hb : Tendsto b atTop (𝓝 l)) (C : ℝ)
    (h : ∀ᶠ n in atTop, ‖v n - u n‖ ≤ C * ‖b n - a n‖) : u₀ = v₀ := by
  have hz : Tendsto (fun n => C * ‖b n - a n‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds.mul (hb.sub ha).norm)
  have hd : Tendsto (fun n => ‖v n - u n‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) h hz
  have he : ‖v₀ - u₀‖ = 0 := tendsto_nhds_unique (hv.sub hu).norm hd
  exact (sub_eq_zero.mp (norm_eq_zero.mp he)).symm

open private vector_nested_extension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalVectorRowLimit in
private lemma vector_nested_restriction (q : SmoothRiemannianMetric I M)
    {U A : TopologicalSpace.Opens M} (hAU : A ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace A] :
    let W := nestedOpen (U := U) (V := A)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let J := (exists_unique_native_nested_vector_transport q hAU).choose
    let RW := (exists_unique_native_vector_open_L2_restriction (q.restrictOpen U) W).choose
    let RU := (exists_unique_native_vector_open_L2_restriction q U).choose
    let RA := (exists_unique_native_vector_open_L2_restriction q A).choose
    ∀ v : TensorL2 1 0 q, J (RW (RU v)) = RA v := by
  intro W _σW J RW RU RA v
  let LU := (exists_unique_native_vector_open_extension q U).choose
  let LA := (exists_unique_native_vector_open_extension q A).choose
  let LW := (exists_unique_native_vector_open_extension (q.restrictOpen U) W).choose
  apply ext_inner_right ℝ
  intro z
  have hE : LA (J (J.symm z)) = LU (LW (J.symm z)) :=
    vector_nested_extension q hAU (J.symm z)
  calc
    ⟪J (RW (RU v)), z⟫_ℝ = ⟪RW (RU v), J.symm z⟫_ℝ := by
      simpa only [J.apply_symm_apply] using (J.inner_map_map (RW (RU v)) (J.symm z))
    _ = ⟪RU v, LW (J.symm z)⟫_ℝ :=
      (exists_unique_native_vector_open_L2_restriction (q.restrictOpen U) W).choose_spec.1.2.2.1
        (RU v) (J.symm z)
    _ = ⟪v, LU (LW (J.symm z))⟫_ℝ :=
      (exists_unique_native_vector_open_L2_restriction q U).choose_spec.1.2.2.1 v _
    _ = ⟪v, LA z⟫_ℝ := by rw [← hE, J.apply_symm_apply]
    _ = ⟪RA v, z⟫_ℝ :=
      ((exists_unique_native_vector_open_L2_restriction q A).choose_spec.1.2.2.1 v z).symm

set_option maxHeartbeats 900000 in
-- Compares two actual solver families through cofinal native restrictions and scalar limits.
open private proper_exhaustions_cofinal from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalScalarRowLimit in
open private selected_local_comparison from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily in
open private selected_row_comparison actual_row_restriction from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily in
open private observed_row_difference from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalVectorRowLimit in
private lemma vector_limits_eq
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (U V : ℕ → TopologicalSpace.Opens M)
    [∀ n, SigmaCompactSpace (U n)] [∀ n, SigmaCompactSpace (V n)]
    (hU : ∀ n, IsCompact (closure (U n : Set M))) (hmU : Monotone U)
    (hcU : (⋃ n, (U n : Set M)) = univ)
    (hV : ∀ n, IsCompact (closure (V n : Set M))) (hmV : Monotone V)
    (hcV : (⋃ n, (V n : Set M)) = univ)
    (FU : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
    (FV : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (V n)) hT)
    (bU : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))))
    (bV : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (V n)
      ((S.family.metric c).restrictOpen (V n))))
    (hbU : ∀ n, bU n =ᵐ[riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))] (fun x : U n => k c (x : M)))
    (hbV : ∀ n, bV n =ᵐ[riemannianVolumeMeasure I (V n)
      ((S.family.metric c).restrictOpen (V n))] (fun x : V n => k c (x : M)))
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (hA : IsCompact (closure (A : Set M)))
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c),
      (S.family.metric c).inner x (Z x) (Z x) ≤ 1) :
    let q := S.family.metric c
    let R := (exists_unique_native_vector_open_L2_restriction q A).choose
    let LU := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
    let LV := fun n => (exists_unique_native_vector_open_extension q (V n)).choose
    let MU := fun n => (exists_unique_native_source_open_extension q (U n)
      Z hZ hunit).choose_spec.1.2.choose
    let MV := fun n => (exists_unique_native_source_open_extension q (V n)
      Z hZ hunit).choose_spec.1.2.choose
    let us := fun (n : ℕ) (t : Icc (0 : ℝ) T) => R (LU n ((FU n).vectorL2 (MU n (bU n)) t))
    let vs := fun (n : ℕ) (t : Icc (0 : ℝ) T) => R (LV n ((FV n).vectorL2 (MV n (bV n)) t))
    ∀ (u v : TensorL2 1 0 (q.restrictOpen A)) (t : Icc (0 : ℝ) T),
      Tendsto (fun n => us n t) atTop (𝓝 u) →
      Tendsto (fun n => vs n t) atTop (𝓝 v) → u = v := by
  classical
  intro q R LU LV MU MV us vs u v t hu hv
  choose j hj using proper_exhaustions_cofinal U V hU hmV hcV
  let idx := fun n => max n (j n)
  have hidx : Tendsto idx atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left n (j n)) tendsto_id
  have hUV (n : ℕ) : U n ≤ V (idx n) :=
    (hj n).trans (hmV (le_max_right n (j n)))
  obtain ⟨w, _hwbound, hw⟩ :=
    exists_native_canonical_scalar_row_limit S hS k hk hpos hheat hT hKD A hA
  let Rs := (exists_unique_scalar_open_L2_restriction q A).choose
  let su := fun n => Rs (scalarOpenL2Isometry q (U n) ((FU n).scalarL2 (bU n) t))
  let sv := fun n => Rs (scalarOpenL2Isometry q (V n) ((FV n).scalarL2 (bV n) t))
  have hsu : Tendsto su atTop (𝓝 (w t)) := (hw U hU hmU hcU FU bU hbU t).1
  have hsv : Tendsto sv atTop (𝓝 (w t)) := (hw V hV hmV hcV FV bV hbV t).1
  have hest := exists_native_localized_vector_metric_norm S hS hT hKD A hA
  obtain ⟨N, hN⟩ := hA.elim_directed_cover (fun n => (V n : Set M))
    (fun n => (V n).isOpen) (by rw [hcV]; exact subset_univ _)
    (Monotone.directed_le (fun i j hij => hmV hij))
  have hbound : ∀ᶠ n in atTop,
      ‖vs (idx n) t - us n t‖ ≤ Real.sqrt hest.choose * ‖sv (idx n) - su n‖ := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hAV : A ≤ V (idx n) :=
      (subset_closure.trans hN).trans (hmV (hn.trans (le_max_left n (j n))))
    have hbn : ∀ᵐ x ∂riemannianVolumeMeasure I (V (idx n)) (q.restrictOpen (V (idx n))),
        0 ≤ bV (idx n) x := by
      filter_upwards [hbV (idx n)] with x hx
      rw [hx]
      exact (hpos c (hKD ⟨sub_le_self c hT.le, le_rfl⟩) x).le
    have hcompat := actual_row_restriction q (k c) (hUV n)
      (bV (idx n)) (bU n) (hbV (idx n)) (hbU n)
    have hc := selected_local_comparison S hS hT hKD (hUV n) (FV (idx n)) (FU n)
    have hrow := selected_row_comparison S hT (hUV n) (FV (idx n)) (FU n)
      (bV (idx n)) (bU n) hbn hc hcompat
    have hh := observed_row_difference S hT A hest (hUV n) hAV
      (FV (idx n)) (FU n) (bV (idx n)) (bU n) hrow Z hZ hunit t
    exact hh
  exact limits_eq_of_controlled_difference (fun n => us n t) (fun n => vs (idx n) t)
    su (fun n => sv (idx n)) u v (w t) hu (hv.comp hidx) hsu (hsv.comp hidx)
    (Real.sqrt hest.choose) hbound

set_option maxHeartbeats 900000 in
-- Separates native-family limit identification from dependent family assembly.
private lemma vector_converges_to_reference
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (U V : ℕ → TopologicalSpace.Opens M)
    [∀ n, SigmaCompactSpace (U n)] [∀ n, SigmaCompactSpace (V n)]
    (hU : ∀ n, IsCompact (closure (U n : Set M))) (hmU : Monotone U)
    (hcU : (⋃ n, (U n : Set M)) = univ)
    (hV : ∀ n, IsCompact (closure (V n : Set M))) (hmV : Monotone V)
    (hcV : (⋃ n, (V n : Set M)) = univ)
    (FU : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
    (FV : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (V n)) hT)
    (bU : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))))
    (bV : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (V n)
      ((S.family.metric c).restrictOpen (V n))))
    (hbU : ∀ n, bU n =ᵐ[riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))] (fun x : U n => k c (x : M)))
    (hbV : ∀ n, bV n =ᵐ[riemannianVolumeMeasure I (V n)
      ((S.family.metric c).restrictOpen (V n))] (fun x : V n => k c (x : M)))
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (hA : IsCompact (closure (A : Set M)))
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c),
      (S.family.metric c).inner x (Z x) (Z x) ≤ 1) :
    let q := S.family.metric c
    let R := (exists_unique_native_vector_open_L2_restriction q A).choose
    let LU := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
    let LV := fun n => (exists_unique_native_vector_open_extension q (V n)).choose
    let MU := fun n => (exists_unique_native_source_open_extension q (U n)
      Z hZ hunit).choose_spec.1.2.choose
    let MV := fun n => (exists_unique_native_source_open_extension q (V n)
      Z hZ hunit).choose_spec.1.2.choose
    let us := fun (n : ℕ) (t : Icc (0 : ℝ) T) => R (LU n ((FU n).vectorL2 (MU n (bU n)) t))
    let vs := fun (n : ℕ) (t : Icc (0 : ℝ) T) => R (LV n ((FV n).vectorL2 (MV n (bV n)) t))
    ∀ (u : TensorL2 1 0 (q.restrictOpen A)) (t : Icc (0 : ℝ) T),
      Tendsto (fun n => us n t) atTop (𝓝 u) →
      Tendsto (fun n => vs n t) atTop (𝓝 u) := by
  intro q R LU LV MU MV us vs u t hu
  obtain ⟨_B, _hB, _N, hf⟩ := exists_native_local_vector_row_limit S hS k hk hpos hheat
    hT hKD V hV hmV hcV FV bV hbV A hA
  obtain ⟨z, hz⟩ := hf Z hZ hunit
  have he := vector_limits_eq S hS k hk hpos hheat hT hKD
    U V hU hmU hcU hV hmV hcV FU FV bU bV hbU hbV A hA
    Z hZ hunit u (z t) t hu (hz t).1
  have hn : 𝓝 (z t) = 𝓝 u := congrArg nhds he.symm
  exact (hz t).1.mono_right hn.le

set_option maxHeartbeats 2400000 in
-- Elaborates the dependent family and all native choices on one reference exhaustion;
-- the finite local budget also covers kernel checking of these composed witnesses.
-- Selects one reference exhaustion and transports all actual limits by cofinal comparison.
/-- The local vector row limits are independent of exhaustion and compatible on nested opens. -/
theorem exists_native_canonical_vector_row_limit
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular) :
    nativeCanonicalVectorRowLimitContract (c := c) S k hT := by
  classical
  unfold nativeCanonicalVectorRowLimitContract
  intro q O _σO Test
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
  obtain ⟨F0, b0, hb0, _hcmp⟩ := exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  let FU := fun n => F0 ⟨U n, hU n⟩
  let bU := fun n => b0 ⟨U n, hU n⟩
  have hbU (n) : bU n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
      (fun x : U n => k c (x : M)) := (hb0 ⟨U n, hU n⟩).1
  let R := fun A : O => (exists_unique_native_vector_open_L2_restriction q A.val).choose
  let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
  let Mult := fun (Z : Test) n => (exists_unique_native_source_open_extension q (U n)
    Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose
  let us := fun (A : O) (Z : Test) (n : ℕ) (t : Icc (0 : ℝ) T) =>
    R A (L n ((FU n).vectorL2 (Mult Z n (bU n)) t))
  have hex (A : O) (Z : Test) : ∃ w : Icc (0 : ℝ) T → TensorL2 1 0 (q.restrictOpen A.val),
      ∀ t, Tendsto (fun n => us A Z n t) atTop (𝓝 (w t)) := by
    obtain ⟨_B, _hB, _N, hf⟩ := exists_native_local_vector_row_limit S hS k hk hpos hheat
      hT hKD U hU hmU hcU FU bU hbU A.val A.property
    obtain ⟨w, hw⟩ := hf Z.val Z.property.1 Z.property.2
    exact ⟨w, fun t => (hw t).1⟩
  choose w hw using hex
  refine ⟨w, ?_, ?_⟩
  · intro A Z _R V hV hmV hcV _σV FV bV hbV _L _Mult t
    have hh := vector_converges_to_reference S hS k hk hpos hheat hT hKD
      U V hU hmU hcU hV hmV hcV FU FV bU bV hbU hbV A.val A.property
      Z.val Z.property.1 Z.property.2 (w A Z t) t (hw A Z t)
    exact hh
  · intro A B hAB Z W _σW J RW t
    have hlim := (J.continuous.comp RW.continuous).continuousAt.tendsto.comp (hw B Z t)
    have he (n : ℕ) : J (RW (us B Z n t)) = us A Z n t :=
      vector_nested_restriction q hAB (L n ((FU n).vectorL2 (Mult Z n (bU n)) t))
    have hlim' : Tendsto (fun n => us A Z n t) atTop (𝓝 (J (RW (w B Z t)))) :=
      hlim.congr' (Eventually.of_forall he)
    exact tendsto_nhds_unique hlim' (hw A Z t)

end DifferentialGeometry.PDE.RicciFlow
end
