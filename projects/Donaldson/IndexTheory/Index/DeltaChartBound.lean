import IndexTheory.Index.CoulombFourthJet
import Mathlib.Tactic.Linter

/-!
# P5a: third chart derivatives of the cut-off codifferential

For a chart `a`, a spin-frame point `b` and cutoffs `ρ`, `η` supported in both with `η = 1` on
`tsupport ρ`, each third ordered chart derivative of the pullback of `ρ δα` is bounded by the
ordered jets through order four of the spin-frame chart vector of `ρ α` and through order three
of that of `η α`, with one constant per word (`exists_delta_chart_bound`).

The pullback of `ρ δα` is the first component of the local chart operator applied to the chart
vector of `ρ α`, minus that of the symbol term (P7a, P7b); the operator is first order with
smooth compactly supported coefficients. The codifferential does not depend on the cover used to
define it (`delta0_cover_eq`).
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.DeltaChartBound
open ActualCoulombCoefficientRegularity4 ActualCoulombChartFormula4 ActualCoulombZeroChart4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4 Spin4.ChartCoefficients4
  CoulombCutoffSupport4 CoulombPrincipalSymbol4 FirstOrderGraphMollification
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent MeasureTheory
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open CovectorChartZeroExtension4 HermitianSectionChartL2 DifferentialGeometry.Analysis.Sobolev.Chart
open CovectorCoordinateNorm4 SmoothRealCodifferential4 SmoothDPlus4 HermitianSectionL2
open OrderedWordNorm ThirdOrderCommutator SmoothRealCovectorSharp4
open CoulombLocalOperator CoulombCutoffSplit CoulombFourthJet
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

section Euclidean
variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Ordered partials of a finite sum of smooth functions. -/
theorem orderedPartial_sum {κ : Type*} (s : Finset κ) (j : ℕ) (β : Fin j → Fin n)
    {f : κ → E → V} (hf : ∀ k, ContDiff ℝ ∞ (f k)) :
    orderedPartial j β (fun x => ∑ k ∈ s, f k x) =
      fun x => ∑ k ∈ s, orderedPartial j β (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := orderedPartial_clm (0 : V →L[ℝ] V) j β (f := fun _ => (0 : V)) contDiff_const
    simpa using h
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    rw [orderedPartial_add j β (hf k) (ContDiff.sum fun i _ => hf i), ih]

/-- The ordered jets through order three of a directional derivative are controlled by the
ordered jets through order four. -/
theorem orderedJetNorm_three_directional_le (v : E → V) (k : Fin n) :
    orderedJetNorm 3 (fun x => fderiv ℝ v x (EuclideanSpace.single k 1)) ≤
      (∑ j ∈ Finset.range 4, (Fintype.card (Fin j → Fin n) : ℝ≥0∞)) * orderedJetNorm 4 v := by
  unfold orderedJetNorm
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj4 : j < 4 := Finset.mem_range.mp hj
  calc ∑ β : Fin j → Fin n, eLpNorm (orderedPartial j β
        (fun x => fderiv ℝ v x (EuclideanSpace.single k 1))) 2 volume
      ≤ ∑ _β : Fin j → Fin n, ∑ i ∈ Finset.range (4 + 1), ∑ γ : Fin i → Fin n,
          eLpNorm (orderedPartial i γ v) 2 volume := by
        apply Finset.sum_le_sum
        intro β _
        have h := eLpNorm_orderedPartial_le_orderedJetNorm v (j := j + 1) (k := 4) (by omega)
          (Fin.cons k β)
        exact h
    _ = _ := by simp

end Euclidean

/-- The codifferential does not depend on the metric coframe cover used to define it. -/
theorem delta0_cover_eq {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : SmoothRiemannianMetric I M} {ι κ : Type*} (Q : MetricCoframeCover g ι)
    (Q' : MetricCoframeCover g κ) (α : SmoothRealOneForm (I := I) (M := M)) :
    delta0 Q α = delta0 Q' α := by
  have h : sharpSection Q α = sharpSection Q' α := ContMDiffSection.ext fun _ => rfl
  unfold delta0
  rw [h]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

include hm in
/-- **P5a.** Third ordered chart derivatives of the pullback of `ρ δα`, one constant per word. -/
theorem exists_delta_chart_bound (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hρb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hηa : tsupport (η : M → ℝ) ⊆ (chartAt H a).source)
    (hηb : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1)
    (u : Fin 3 → Fin (Module.finrank ℝ R4)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      (eLpNorm (orderedPartial 3 u
          (pushed I a (fun x => ρ x * delta0 (spinMetricCover C q hq) α x))) 2 volume).toReal ≤
        D * ((orderedJetNorm 4 (chartZeroVector (spinMetricCover C q hq) a b ρ hρb α)).toReal +
          (orderedJetNorm 3 (chartZeroVector (spinMetricCover C q hq) a b η hηb α)).toReal) := by
  classical
  let Qc := spinMetricCover C q hq
  have hρη : tsupport (ρ : M → ℝ) ⊆ tsupport (η : M → ℝ) := fun x hx =>
    subset_tsupport _ (by rw [Function.mem_support, hone x hx]; exact one_ne_zero)
  obtain ⟨P, Z, hP, hPc, hZ, hZc, hop⟩ := exists_local_operator C g q hm hq Qc a b η hηa hηb
  obtain ⟨hS, hSc⟩ := symbolField_regular C g q hq a b ρ η hηa hηb
  obtain ⟨K, hK, hprod⟩ := exists_third_product_jet_bound _ hS hSc u
  choose KP hKP hPprod using fun k => exists_third_product_jet_bound (P k) (hP k) (hPc k) u
  obtain ⟨KZ, hKZ, hZprod⟩ := exists_third_product_jet_bound Z hZ hZc u
  let c : ℝ := (∑ j ∈ Finset.range 4,
    (Fintype.card (Fin j → Fin (Module.finrank ℝ R4)) : ℝ≥0∞)).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨((∑ k, KP k) * c + KZ) + K, by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hKP k
    positivity, ?_⟩
  intro α
  let v := chartZeroVector Qc a b ρ hρb α
  let wv := chartZeroVector Qc a b η hηb α
  obtain ⟨hv, hvc, -⟩ := chartZeroVector_regular Qc a b ρ hρa hρb α
  obtain ⟨hwv, hwvc, -⟩ := chartZeroVector_regular Qc a b η hηa hηb α
  let f₁ : EuStd → ℝ := pushed I a (fun x => ρ x * delta0 Qc α x)
  let Sw : EuStd → ℝ × C6 := fun y =>
    symbolCLM (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y) (wv y)
  have hSw : ContDiff ℝ ∞ Sw := hS.clm_apply hwv
  have hf₁' : ContDiff ℝ ∞ f₁ :=
    contDiff_pushed I a (isClosed_tsupport _).isCompact hρa tsupport_mul_subset_left
      (ρ.contMDiff.mul (delta0_contMDiff Qc α))
  -- the first component of the operator identity
  have hPv : firstOrder P Z std v =
      fun y => (f₁ y, chartCoordinatesLinear I a b (ρ : M → ℝ) (dPlus C g q hm hq α) y) + Sw y :=
    (hop ρ hρη α).symm.trans (pushed_fixedValue_cutoff C g q hm hq Qc a b ρ η hρb hηb hone α)
  let terms : Fin (Module.finrank ℝ R4) → EuStd → ℝ × C6 := fun k y =>
    P k y (fderiv ℝ v y (EuclideanSpace.single k 1))
  have hterms : ∀ k, ContDiff ℝ ∞ (terms k) := fun k =>
    (hP k).clm_apply ((hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hZv : ContDiff ℝ ∞ (fun y => Z y (v y)) := hZ.clm_apply hv
  have hf₁ : f₁ = fun y => ContinuousLinearMap.fst ℝ ℝ C6 (∑ k, terms k y) +
      ContinuousLinearMap.fst ℝ ℝ C6 (Z y (v y)) +
      (-ContinuousLinearMap.fst ℝ ℝ C6) (Sw y) := by
    funext y
    have h := congrArg Prod.fst (congrFun hPv y)
    simp only [firstOrder, Prod.fst_add] at h
    change f₁ y = (∑ k, terms k y).1 + (Z y (v y)).1 + -(Sw y).1
    have hsum : (∑ k, P k y (fderiv ℝ v y (EuclideanSpace.single k 1))).1 =
        (∑ k, terms k y).1 := rfl
    rw [← hsum]
    linarith [h]
  have hd : orderedPartial 3 u f₁ = fun y =>
      ContinuousLinearMap.fst ℝ ℝ C6 (∑ k, orderedPartial 3 u (terms k) y) +
        ContinuousLinearMap.fst ℝ ℝ C6 (orderedPartial 3 u (fun y => Z y (v y)) y) +
        (-ContinuousLinearMap.fst ℝ ℝ C6) (orderedPartial 3 u Sw y) := by
    have hsum : ContDiff ℝ ∞ (fun y => ∑ k, terms k y) := ContDiff.sum fun k _ => hterms k
    have h1 : ContDiff ℝ ∞ (fun y => ContinuousLinearMap.fst ℝ ℝ C6 (∑ k, terms k y)) :=
      (ContinuousLinearMap.fst ℝ ℝ C6).contDiff.comp hsum
    have h2 : ContDiff ℝ ∞ (fun y => ContinuousLinearMap.fst ℝ ℝ C6 (Z y (v y))) :=
      (ContinuousLinearMap.fst ℝ ℝ C6).contDiff.comp hZv
    have h3 : ContDiff ℝ ∞ (fun y => (-ContinuousLinearMap.fst ℝ ℝ C6) (Sw y)) :=
      (-ContinuousLinearMap.fst ℝ ℝ C6).contDiff.comp hSw
    rw [hf₁, orderedPartial_add 3 u (h1.add h2) h3, orderedPartial_add 3 u h1 h2,
      orderedPartial_clm _ 3 u hsum, orderedPartial_clm _ 3 u hZv, orderedPartial_clm _ 3 u hSw,
      orderedPartial_sum Finset.univ 3 u hterms]
  -- the norms
  have hmt : ∀ k, MemLp (orderedPartial 3 u (terms k)) 2 volume := fun k =>
    memLp_orderedPartial 3 u (hterms k) ((hPc k).mono fun y hy h0 => hy (by
      change P k y _ = 0
      rw [h0]
      rfl))
  have hmZ : MemLp (orderedPartial 3 u (fun y => Z y (v y))) 2 volume :=
    memLp_orderedPartial 3 u hZv (hvc.mono fun y hy h0 => hy (by
      change Z y (chartZeroVector Qc a b ρ hρb α y) = 0
      rw [h0, map_zero]))
  have hmS : MemLp (orderedPartial 3 u Sw) 2 volume :=
    memLp_orderedPartial 3 u hSw (hwvc.mono fun y hy h0 => hy (by
      change symbolCLM (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y)
        (chartZeroVector Qc a b η hηb α y) = 0
      rw [h0, map_zero]))
  have hpt : ∀ y, ‖orderedPartial 3 u f₁ y‖ ≤
      ∑ k, ‖orderedPartial 3 u (terms k) y‖ + ‖orderedPartial 3 u (fun y => Z y (v y)) y‖ +
        ‖orderedPartial 3 u Sw y‖ := by
    intro y
    rw [hd]
    have hfst : ∀ z : ℝ × C6, ‖ContinuousLinearMap.fst ℝ ℝ C6 z‖ ≤ ‖z‖ := fun z => norm_fst_le z
    have hnfst : ∀ z : ℝ × C6, ‖(-ContinuousLinearMap.fst ℝ ℝ C6) z‖ ≤ ‖z‖ := fun z => by
      change ‖-(ContinuousLinearMap.fst ℝ ℝ C6 z)‖ ≤ ‖z‖
      rw [norm_neg]
      exact norm_fst_le z
    calc _ ≤ ‖ContinuousLinearMap.fst ℝ ℝ C6 (∑ k, orderedPartial 3 u (terms k) y)‖ +
          ‖ContinuousLinearMap.fst ℝ ℝ C6 (orderedPartial 3 u (fun y => Z y (v y)) y)‖ +
          ‖(-ContinuousLinearMap.fst ℝ ℝ C6) (orderedPartial 3 u Sw y)‖ := norm_add₃_le
      _ ≤ _ := by
        gcongr
        · exact (hfst _).trans (norm_sum_le _ _)
        · exact hfst _
        · exact hnfst _
  have hL := eLpNorm_mono_real (μ := volume) (p := 2)
    (contDiff_orderedPartial 3 u (hf₁' : ContDiff ℝ ∞ f₁)).continuous.aestronglyMeasurable hpt
  have hR : eLpNorm (fun y => ∑ k, ‖orderedPartial 3 u (terms k) y‖ +
        ‖orderedPartial 3 u (fun y => Z y (v y)) y‖ + ‖orderedPartial 3 u Sw y‖) 2 volume ≤
      (∑ k, eLpNorm (orderedPartial 3 u (terms k)) 2 volume) +
        eLpNorm (orderedPartial 3 u (fun y => Z y (v y))) 2 volume +
        eLpNorm (orderedPartial 3 u Sw) 2 volume := by
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    refine add_le_add ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)) ?_
    · have hs : eLpNorm (fun y => ∑ k, ‖orderedPartial 3 u (terms k) y‖) 2 volume ≤
          ∑ k, eLpNorm (fun y => ‖orderedPartial 3 u (terms k) y‖) 2 volume := by
        simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (μ := (volume : Measure EuStd)) (p := 2)
            (f := fun k y => ‖orderedPartial 3 u (terms k) y‖) (s := Finset.univ) (by norm_num))
      refine hs.trans ?_
      exact (Finset.sum_le_sum fun k _ =>
        (eLpNorm_norm _ (hmt k).aestronglyMeasurable).le)
    · exact (eLpNorm_norm _ hmZ.aestronglyMeasurable).le
    · exact (eLpNorm_norm _ hmS.aestronglyMeasurable).le
  have hfin : ∀ k, eLpNorm (orderedPartial 3 u (terms k)) 2 volume ≠ ⊤ := fun k =>
    (hmt k).eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono (by
      simp only [ne_eq, ENNReal.add_eq_top, ENNReal.sum_eq_top, not_or, not_exists, not_and]
      exact ⟨⟨fun k _ => hfin k, hmZ.eLpNorm_ne_top⟩, hmS.eLpNorm_ne_top⟩) (hL.trans hR)
  rw [ENNReal.toReal_add (by
      simp only [ne_eq, ENNReal.add_eq_top, ENNReal.sum_eq_top, not_or, not_exists, not_and]
      exact ⟨fun k _ => hfin k, hmZ.eLpNorm_ne_top⟩) hmS.eLpNorm_ne_top,
    ENNReal.toReal_add (by
      simp only [ne_eq, ENNReal.sum_eq_top, not_exists, not_and]
      exact fun k _ => hfin k) hmZ.eLpNorm_ne_top,
    ENNReal.toReal_sum (fun k _ => hfin k)] at hreal
  -- each term
  have hJ4 := orderedJetNorm_three_directional_le (V := R4) v
  have hJ4fin : orderedJetNorm 4 v ≠ ⊤ := by
    unfold orderedJetNorm
    refine (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.sum_lt_top.mpr fun β _ => ?_).ne
    exact (memLp_orderedPartial j β hv hvc).eLpNorm_lt_top
  have hcfin : (∑ j ∈ Finset.range 4,
      (Fintype.card (Fin j → Fin (Module.finrank ℝ R4)) : ℝ≥0∞)) ≠ ⊤ := by
    simp [ENNReal.sum_eq_top]
  have hterm : ∀ k, (eLpNorm (orderedPartial 3 u (terms k)) 2 volume).toReal ≤
      KP k * (c * (orderedJetNorm 4 v).toReal) := by
    intro k
    have hdk : ContDiff ℝ ∞ (fun y => fderiv ℝ v y (EuclideanSpace.single k 1)) :=
      (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have h1 := hPprod k _ hdk (hvc.fderiv_apply ℝ _)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hcfin hJ4fin) (hJ4 k)
    rw [ENNReal.toReal_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (hKP k))
  have hZt := hZprod v hv hvc
  have hJ34 : (orderedJetNorm 3 v).toReal ≤ (orderedJetNorm 4 v).toReal := by
    apply ENNReal.toReal_mono hJ4fin
    unfold orderedJetNorm
    exact Finset.sum_le_sum_of_subset (fun x hx =>
      Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
  have hSt := hprod wv hwv hwvc
  have hJv := ENNReal.toReal_nonneg (a := orderedJetNorm 4 v)
  have hJw := ENNReal.toReal_nonneg (a := orderedJetNorm 3 wv)
  have hsumt : ∑ k, (eLpNorm (orderedPartial 3 u (terms k)) 2 volume).toReal ≤
      (∑ k, KP k) * c * (orderedJetNorm 4 v).toReal := by
    calc _ ≤ ∑ k, KP k * (c * (orderedJetNorm 4 v).toReal) := Finset.sum_le_sum fun k _ => hterm k
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hKPs : 0 ≤ ∑ k, KP k := Finset.sum_nonneg fun k _ => hKP k
  calc _ ≤ _ := hreal
    _ ≤ (∑ k, KP k) * c * (orderedJetNorm 4 v).toReal + KZ * (orderedJetNorm 4 v).toReal +
        K * (orderedJetNorm 3 wv).toReal := by
      gcongr
      exact hZt.trans (mul_le_mul_of_nonneg_left hJ34 hKZ)
    _ ≤ _ := by
      nlinarith [mul_nonneg (mul_nonneg hKPs hc) hJv, mul_nonneg hKZ hJv, mul_nonneg hK hJw,
        mul_nonneg hK hJv, mul_nonneg (mul_nonneg hKPs hc) hJw, mul_nonneg hKZ hJw]

end IndexTheory.Index.DeltaChartBound
#lint- only unusedArguments simpNF checkType synTaut
