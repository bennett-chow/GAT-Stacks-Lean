/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalizedVectorMetricNorm
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompatibleScalarRowLimit

/-! # Local strong limits of native conjugate vector rows -/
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

/-- Every actual increasing proper exhaustion yields local strong vector limits.
The comparison constant and spatial threshold are chosen before the bounded test and clock. -/
def nativeLocalVectorRowLimitContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (U : ℕ → TopologicalSpace.Opens M) [∀ n, SigmaCompactSpace (U n)]
    (F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
    (b : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))))
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A] : Prop :=
  let q := S.family.metric c
  let Rv := (exists_unique_native_vector_open_L2_restriction q A).choose
  let Rs := (exists_unique_scalar_open_L2_restriction q A).choose
  let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
  let s := fun (n : ℕ) (t : Icc (0 : ℝ) T) =>
    Rs (scalarOpenL2Isometry q (U n) ((F n).scalarL2 (b n) t))
  ∃ B : ℝ, 1 ≤ B ∧ ∃ N : ℕ,
    ∀ (Z : ∀ x : M, TangentSpace I x)
      (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
    let Mult := fun n =>
      (exists_unique_native_source_open_extension q (U n) Z hZ hunit).choose_spec.1.2.choose
    let v := fun (n : ℕ) (t : Icc (0 : ℝ) T) =>
      Rv (L n ((F n).vectorL2 (Mult n (b n)) t))
    ∃ w : Icc (0 : ℝ) T → TensorL2 1 0 (q.restrictOpen A),
      ∀ t : Icc (0 : ℝ) T,
        Tendsto (fun n => v n t) atTop (𝓝 (w t)) ∧
        ∀ (n m : ℕ), N ≤ n → N ≤ m →
          ‖v m t - v n t‖ ≤ Real.sqrt B * ‖s m t - s n t‖

private lemma cauchy_of_scalar_control
    {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (v : ℕ → V) (s : ℕ → W) {C : ℝ} (hC : 0 < C) (N : ℕ)
    (h : ∀ n m, N ≤ n → N ≤ m → ‖v m - v n‖ ≤ C * ‖s m - s n‖)
    (hs : CauchySeq s) : CauchySeq v := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hs (ε / C) (div_pos hε hC)
  refine ⟨max N K, ?_⟩
  intro m hm n hn
  rw [dist_eq_norm]
  have hmn := h n m ((le_max_left N K).trans hn) ((le_max_left N K).trans hm)
  have hsmall := hK m ((le_max_right N K).trans hm) n ((le_max_right N K).trans hn)
  rw [dist_eq_norm] at hsmall
  exact hmn.trans_lt ((mul_lt_mul_of_pos_left hsmall hC).trans_eq
    (mul_div_cancel₀ ε (ne_of_gt hC)))

private lemma vector_nested_extension (q : SmoothRiemannianMetric I M)
    {U A : TopologicalSpace.Opens M} (hAU : A ≤ U)
    [SigmaCompactSpace U] :
    let W := nestedOpen (U := U) (V := A)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let J := (exists_unique_native_nested_vector_transport q hAU).choose
    let LA := (exists_unique_native_vector_open_extension q A).choose
    let LU := (exists_unique_native_vector_open_extension q U).choose
    let LW := (exists_unique_native_vector_open_extension (q.restrictOpen U) W).choose
    ∀ w : TensorL2 1 0 ((q.restrictOpen U).restrictOpen W), LA (J w) = LU (LW w) := by
  intro W _σW J LA LU LW w
  exact (exists_unique_native_nested_vector_transport q hAU).choose_spec.1.2.2.1 LA LU LW
    (exists_unique_native_vector_open_extension q A).choose_spec.1.1
    (exists_unique_native_vector_open_extension q U).choose_spec.1.1
    (exists_unique_native_vector_open_extension (q.restrictOpen U) W).choose_spec.1.1 w

private lemma vector_nested_restrict_extension (q : SmoothRiemannianMetric I M)
    {U A : TopologicalSpace.Opens M} (hAU : A ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace A] :
    let W := nestedOpen (U := U) (V := A)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let J := (exists_unique_native_nested_vector_transport q hAU).choose
    let RW := (exists_unique_native_vector_open_L2_restriction (q.restrictOpen U) W).choose
    let RA := (exists_unique_native_vector_open_L2_restriction q A).choose
    let LU := (exists_unique_native_vector_open_extension q U).choose
    ∀ u : TensorL2 1 0 (q.restrictOpen U), J (RW u) = RA (LU u) := by
  intro W _σW J RW RA LU u
  let LA := (exists_unique_native_vector_open_extension q A).choose
  let LW := (exists_unique_native_vector_open_extension (q.restrictOpen U) W).choose
  have hE (w : TensorL2 1 0 ((q.restrictOpen U).restrictOpen W)) :
      LA (J w) = LU (LW w) :=
    vector_nested_extension q hAU w
  apply ext_inner_right ℝ
  intro z
  calc
    ⟪J (RW u), z⟫_ℝ = ⟪RW u, J.symm z⟫_ℝ := by
      simpa only [J.apply_symm_apply] using (J.inner_map_map (RW u) (J.symm z))
    _ = ⟪u, LW (J.symm z)⟫_ℝ :=
      (exists_unique_native_vector_open_L2_restriction (q.restrictOpen U) W).choose_spec.1.2.2.1
        u (J.symm z)
    _ = ⟪LU u, LU (LW (J.symm z))⟫_ℝ := (LU.inner_map_map _ _).symm
    _ = ⟪LU u, LA z⟫_ℝ := by rw [← hE, J.apply_symm_apply]
    _ = ⟪RA (LU u), z⟫_ℝ :=
      ((exists_unique_native_vector_open_L2_restriction q A).choose_spec.1.2.2.1 _ z).symm

private lemma scalar_nested_restrict_extension (q : SmoothRiemannianMetric I M)
    {U A : TopologicalSpace.Opens M} (hAU : A ≤ U)
    [SigmaCompactSpace U] :
    let W := nestedOpen (U := U) (V := A)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let J := (exists_unique_native_nested_scalar_transport q hAU).2.2.2.choose
    let RW := (exists_unique_scalar_open_L2_restriction (q.restrictOpen U) W).choose
    let RA := (exists_unique_scalar_open_L2_restriction q A).choose
    ∀ u : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)),
      J (RW u) = RA (scalarOpenL2Isometry q U u) := by
  intro W _σW J RW RA u
  let RU := (exists_unique_scalar_open_L2_restriction q U).choose
  have hr : RU (scalarOpenL2Isometry q U u) = u :=
    (exists_unique_scalar_open_L2_restriction q U).choose_spec.1.2.2.2.1 u
  have he : J (RW (RU (scalarOpenL2Isometry q U u))) = RA (scalarOpenL2Isometry q U u) :=
    (native_nested_source_order q hAU).1 (scalarOpenL2Isometry q U u)
  rwa [hr] at he

private lemma nested_extension_differences (q : SmoothRiemannianMetric I M)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V] :
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
    let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
    let LU := (exists_unique_native_vector_open_extension q U).choose
    let LV := (exists_unique_native_vector_open_extension q V).choose
    let LW := (exists_unique_native_vector_open_extension (q.restrictOpen U) W).choose
    ∀ (u : TensorL2 1 0 (q.restrictOpen U)) (v : TensorL2 1 0 (q.restrictOpen V))
      (f : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)))
      (g : Lp ℝ 2 (riemannianVolumeMeasure I V (q.restrictOpen V))),
      LU (u - LW (Jv.symm v)) = LU u - LV v ∧
      scalarOpenL2Isometry q U (f - scalarOpenL2Isometry (q.restrictOpen U) W (Js.symm g)) =
        scalarOpenL2Isometry q U f - scalarOpenL2Isometry q V g := by
  intro W _σW Jv Js LU LV LW u v f g
  have hv : LV (Jv (Jv.symm v)) = LU (LW (Jv.symm v)) :=
    vector_nested_extension q hVU (Jv.symm v)
  have hs : scalarOpenL2Isometry q V (Js (Js.symm g)) =
      scalarOpenL2Isometry q U (scalarOpenL2Isometry (q.restrictOpen U) W (Js.symm g)) :=
    (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose_spec.1.2.2 (Js.symm g)
  rw [Jv.apply_symm_apply] at hv
  rw [Js.apply_symm_apply] at hs
  constructor
  · rw [map_sub, ← hv]
  · rw [map_sub, ← hs]

set_option maxHeartbeats 900000 in
-- Identifies actual evolution, nested transport and observation restriction carriers.
private lemma observed_row_difference
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (hest : nativeLocalizedVectorMetricNormContract (c := c) S hT A)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) (hAU : A ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT)
    (bU : Lp ℝ 2 (riemannianVolumeMeasure I U ((S.family.metric c).restrictOpen U)))
    (bV : Lp ℝ 2 (riemannianVolumeMeasure I V ((S.family.metric c).restrictOpen V)))
    (hcmp : nativeSelectedRowSourceComparison S hT hVU FU FV bU bV) :
    let q := S.family.metric c
    let Rv := (exists_unique_native_vector_open_L2_restriction q A).choose
    let Rs := (exists_unique_scalar_open_L2_restriction q A).choose
    let LU := (exists_unique_native_vector_open_extension q U).choose
    let LV := (exists_unique_native_vector_open_extension q V).choose
    ∀ (Z : ∀ x : M, TangentSpace I x)
      (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
        (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
      (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
    let MU := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
    let MV := (exists_unique_native_source_open_extension q V Z hZ hunit).choose_spec.1.2.choose
    ∀ t : Icc (0 : ℝ) T,
      ‖Rv (LU (FU.vectorL2 (MU bU) t)) - Rv (LV (FV.vectorL2 (MV bV) t))‖ ≤
        Real.sqrt hest.choose * ‖Rs (scalarOpenL2Isometry q U (FU.scalarL2 bU t)) -
          Rs (scalarOpenL2Isometry q V (FV.scalarL2 bV t))‖ := by
  intro q Rv Rs LU LV Z hZ hunit MU MV t
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
  let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
  let LW := (exists_unique_native_vector_open_extension (q.restrictOpen U) W).choose
  let u : TensorL2 1 0 (q.restrictOpen U) := FU.vectorL2 (MU bU) t
  let v : TensorL2 1 0 (q.restrictOpen V) := FV.vectorL2 (MV bV) t
  let f : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)) := FU.scalarL2 bU t
  let g : Lp ℝ 2 (riemannianVolumeMeasure I V (q.restrictOpen V)) := FV.scalarL2 bV t
  let du := u - LW (Jv.symm v)
  let df := f - scalarOpenL2Isometry (q.restrictOpen U) W (Js.symm g)
  have hc := (hcmp Z hZ hunit).1 t
  have hd0 := hest.choose_spec.2 U hAU FU t
  have hd := (hd0 du df hc).2
  have hv := vector_nested_restrict_extension q hAU du
  have hs := scalar_nested_restrict_extension q hAU df
  have hd' := (congrArg norm hv).symm.trans_le
    (hd.trans_eq (congrArg (fun f => Real.sqrt hest.choose * ‖f‖) hs))
  have he := nested_extension_differences q hVU u v f g
  have hev : LU du = LU u - LV v := he.1
  have hes : scalarOpenL2Isometry q U df =
      scalarOpenL2Isometry q U f - scalarOpenL2Isometry q V g := he.2
  have hv' := congrArg Rv hev
  have hs' := congrArg Rs hes
  simp only [map_sub] at hv' hs'
  exact (congrArg norm hv').symm.trans_le
    (hd'.trans_eq (congrArg (fun f => Real.sqrt hest.choose * ‖f‖) hs'))

set_option maxHeartbeats 600000 in
-- Instantiates the actual source multipliers and previously constructed scalar/vector estimates.
open private selected_local_comparison from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentProperFamily in
open private selected_row_comparison actual_row_restriction from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily in
/-- The actual local vector row evolutions converge strongly along every proper exhaustion. -/
theorem exists_native_local_vector_row_limit
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (U : ℕ → TopologicalSpace.Opens M) [∀ n, SigmaCompactSpace (U n)]
    (hU : ∀ n, IsCompact (closure (U n : Set M))) (hmono : Monotone U)
    (hcover : (⋃ n, (U n : Set M)) = univ)
    (F : ∀ n, NativeSlabEvolution (c := c) (solutionOnRestrictOpen S (U n)) hT)
    (b : ∀ n, Lp ℝ 2 (riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))))
    (hb : ∀ n, b n =ᵐ[riemannianVolumeMeasure I (U n)
      ((S.family.metric c).restrictOpen (U n))] (fun x : U n => k c (x : M)))
    (A : TopologicalSpace.Opens M) [SigmaCompactSpace A]
    (hA : IsCompact (closure (A : Set M))) :
    nativeLocalVectorRowLimitContract (c := c) S hT U F b A := by
  classical
  unfold nativeLocalVectorRowLimitContract
  intro q Rv Rs L s
  have hest := exists_native_localized_vector_metric_norm S hS hT hKD A hA
  let B := hest.choose
  have hB : 1 ≤ B := hest.choose_spec.1
  obtain ⟨N, hN⟩ := hA.elim_directed_cover (fun n => (U n : Set M))
    (fun n => (U n).isOpen) (by rw [hcover]; exact subset_univ _)
    (Monotone.directed_le (fun i j hij => hmono hij))
  have hAU (n : ℕ) (hn : N ≤ n) : A ≤ U n :=
    (subset_closure.trans hN).trans (hmono hn)
  have hbn (n : ℕ) : ∀ᵐ x ∂riemannianVolumeMeasure I (U n) (q.restrictOpen (U n)),
      0 ≤ b n x := by
    filter_upwards [hb n] with x hx
    rw [hx]
    exact (hpos c (hKD ⟨sub_le_self c hT.le, le_rfl⟩) x).le
  obtain ⟨sw, hsw⟩ := exists_native_local_scalar_row_limit S hS k hk hpos hheat hT hKD
    U hU hmono F b hb A hA
  refine ⟨B, hB, N, ?_⟩
  intro Z hZ hunit Mult v
  have hord (t : Icc (0 : ℝ) T) (n m : ℕ) (hnm : n ≤ m) (hm : N ≤ m) :
      ‖v m t - v n t‖ ≤ Real.sqrt B * ‖s m t - s n t‖ := by
    have hcompat := actual_row_restriction q (k c) (hmono hnm)
      (b m) (b n) (hb m) (hb n)
    have hc := selected_local_comparison S hS hT hKD (hmono hnm) (F m) (F n)
    have hrow := selected_row_comparison S hT (hmono hnm) (F m) (F n)
      (b m) (b n) (hbn m) hc hcompat
    have hh := observed_row_difference S hT A hest (hmono hnm) (hAU m hm)
      (F m) (F n) (b m) (b n) hrow Z hZ hunit t
    exact hh
  have hpair (t : Icc (0 : ℝ) T) (n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      ‖v m t - v n t‖ ≤ Real.sqrt B * ‖s m t - s n t‖ := by
    rcases le_total n m with hnm | hmn
    · exact hord t n m hnm hm
    · simpa only [norm_sub_rev (v n t) (v m t), norm_sub_rev (s n t) (s m t)] using
        hord t m n hmn hn
  have hcauchy (t : Icc (0 : ℝ) T) : CauchySeq (fun n => v n t) :=
    cauchy_of_scalar_control (fun n => v n t) (fun n => s n t)
      (Real.sqrt_pos.mpr (zero_lt_one.trans_le hB)) N (hpair t) (hsw t).1.cauchySeq
  choose w hw using (fun t => cauchySeq_tendsto_of_complete (hcauchy t))
  exact ⟨w, fun t => ⟨hw t, hpair t⟩⟩

end DifferentialGeometry.PDE.RicciFlow
end
