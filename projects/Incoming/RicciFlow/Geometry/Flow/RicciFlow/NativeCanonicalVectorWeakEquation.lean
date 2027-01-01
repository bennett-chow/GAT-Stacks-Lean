/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.CompactCutoff
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientH1
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactVectorTestLocality

/-! # Canonical density equation against actual compact vector tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The specified canonical density satisfies the actual compact-test moving weak equation. -/
def nativeCanonicalVectorWeakEquationContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∃ F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT,
      ∃ b : Lp ℝ 2 (riemannianVolumeMeasure I V.val qV),
        (b =ᵐ[riemannianVolumeMeasure I V.val qV] fun x : V.val => k c (x : M)) ∧
        ∀ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
          (_hcomp : HasCompactSupport χ) (_hsupp : tsupport χ ⊆ (V.val : Set M)),
          ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ ha : ∀ x, |χ x| ≤ A,
            ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ Z : Test,
              let u := (exists_unique_native_source_open_extension q V.val
                Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose b
              ∃! Y : timeL2 (TensorH1Compl qV 1 0) T,
                ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
                  fun r => vectorL2Mul qV (fun x : V.val => χ x)
                    (hχ.comp contMDiff_subtype_val) A hA (fun x => ha x)
                      (hc.choose V Z (pt r))) ∧ ‖Y‖ ^ 2 ≤ M₀ ∧
                ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
                  (∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ (y : M) = 1) →
                  let z := smoothToTensorH1Compl qV 1 0 ⟨compactTangentTensorEquiv qV X⟩
                  let jz := TensorH1ComplToTensorL2 qV 1 0 z
                  ∀ t : Icc (0 : ℝ) T,
                    IntervalIntegrable (fun r => vectorMetricFamilyFlux qV g
                      F.metricBound F.connectionBound F.ricciBound (pr r) (Y r) z) volume 0 t ∧
                    vectorL2FamilyMass qV g F.metricBound (pr t) (hc.choose V Z t) jz =
                      ⟪u, jz⟫_ℝ + ∫ r in (0 : ℝ)..t, vectorMetricFamilyFlux qV g
                        F.metricBound F.connectionBound F.ricciBound (pr r) (Y r) z


omit [I.Boundaryless] in
private lemma l2_multiplier_product
    (q : SmoothRiemannianMetric I M) (φ ψ χ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : ∀ x, |φ x| ≤ A) (hb : ∀ x, |ψ x| ≤ B) (hc : ∀ x, |χ x| ≤ C)
    (he : ∀ x, φ x * ψ x = χ x) (v : TensorL2 1 0 q) :
    vectorL2Mul q φ hφ A hA ha (vectorL2Mul q ψ hψ B hB hb v) =
      vectorL2Mul q χ hχ C hC hc v := by
  refine (denseRange_compactTangentTensorL2 q).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  rw [vectorL2Mul_core, vectorL2Mul_core, vectorL2Mul_core]
  have hU : compactTangentMul φ hφ (compactTangentMul ψ hψ U) =
      compactTangentMul χ hχ U := by
    ext x
    change φ x • (ψ x • U.val x) = χ x • U.val x
    rw [← mul_smul, he]
  rw [hU]

private lemma slab_weak_integral
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (u : TensorL2 1 0 (S.family.metric c))
    (z : TensorH1Compl (S.family.metric c) 1 0) :
    let q := S.family.metric c
    let g := S.family.metric
    let pt := projIcc 0 T hT.le
    let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
      sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
    ∀ t : Icc (0 : ℝ) T,
      IntervalIntegrable (fun r => vectorMetricFamilyFlux q g F.metricBound
        F.connectionBound F.ricciBound (pr r) (F.vectorH1 u r) z) volume 0 t ∧
      vectorL2FamilyMass q g F.metricBound (pr t) (F.vectorL2 u t)
          (TensorH1ComplToTensorL2 q 1 0 z) =
        ⟪u, TensorH1ComplToTensorL2 q 1 0 z⟫_ℝ + ∫ r in (0 : ℝ)..t,
          vectorMetricFamilyFlux q g F.metricBound F.connectionBound F.ricciBound
            (pr r) (F.vectorH1 u r) z := by
  intro q g pt pr t
  obtain ⟨p, _hp, hd, hi, _hv, htrace⟩ := F.vectorWeak u
  have hdi := p.intervalIntegrable_deriv (a := 0) ⟨le_rfl, hT.le⟩ t.property
  have hev : IntervalIntegrable (fun r => p.deriv r z) volume 0 t :=
    intervalIntegrable_iff.mpr
      ((ContinuousLinearMap.apply ℝ ℝ z).integrable_comp hdi.def')
  have he : (fun r => p.deriv r z) =ᵐ[timeMeasure T]
      fun r => vectorMetricFamilyFlux q g F.metricBound F.connectionBound F.ricciBound
        (pr r) (F.vectorH1 u r) z :=
    hd.mono fun r hr => congrArg (fun L => L z) hr
  have heI := ae_mono (Measure.restrict_mono
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ t.property)) le_rfl) he
  have htrace' : vectorL2FamilyMass q g F.metricBound (pr t) (F.vectorL2 u t)
      (TensorH1ComplToTensorL2 q 1 0 z) = p.toFun t z := by
    have hpt : pt (t : ℝ) = t := projIcc_val hT.le t
    have hpr : pr (t : ℝ) =
        ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩ := by
      apply Subtype.ext
      change c - (pt (t : ℝ) : ℝ) = c - t
      rw [hpt]
    rw [hpr]
    exact htrace t z
  refine ⟨hev.congr_ae heI, ?_⟩
  rw [htrace', timeH1.toFun_apply, add_apply, hi,
    ContinuousLinearMap.intervalIntegral_apply hdi]
  change ⟪u, TensorH1ComplToTensorL2 q 1 0 z⟫_ℝ + _ = _
  exact congrArg (fun a => ⟪u, TensorH1ComplToTensorL2 q 1 0 z⟫_ℝ + a)
    (intervalIntegral.integral_congr_ae_restrict heI)

open private l2_weight_restrict from
  RicciFlow.Analysis.Sobolev.VectorLocalL2WeightTime in
private lemma local_weight_time_action
    (q : SmoothRiemannianMetric I M) (V : TopologicalSpace.Opens M)
    [SigmaCompactSpace V] {J : Set ℝ} (hJ : IsOpen J) (φ : ℝ × M → ℝ)
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (hKV : K ⊆ (V : Set M))
    (hsupp : ∀ t ∈ J, tsupport (fun x => φ (t, x)) ⊆ K)
    {T : ℝ} (hT : 0 < T) (hTJ : Icc (0 : ℝ) T ⊆ J) :
    let qV := q.restrictOpen V
    let pt := projIcc 0 T hT.le
    ∃ A : ℝ, ∃ hA : 0 ≤ A,
      ∃ hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ) ∞ (fun x => φ (t, x)),
      ∃ ha : ∀ t : Icc (0 : ℝ) T, ∀ x, |φ (t, x)| ≤ A,
        ∃ C : ℝ, 0 ≤ C ∧
        ∃ Q : timeL2 (TensorH1Compl qV 1 0) T →L[ℝ] timeL2 (TensorH1Compl qV 1 0) T,
          ‖Q‖ ≤ C ∧ ∀ Y,
            (fun r => TensorH1ComplToTensorL2 qV 1 0 (Q Y r)) =ᵐ[timeMeasure T]
              fun r => vectorL2Mul qV (fun x : V => φ (pt r, (x : M)))
                ((hs (pt r)).comp contMDiff_subtype_val) A hA (fun x => ha (pt r) x)
                (TensorH1ComplToTensorL2 qV 1 0 (Y r)) := by
  intro qV pt
  obtain ⟨A, B, hA, hB, hs, ha, _hb, L, hL, _hLu⟩ :=
    exists_native_localized_vector_weight_time q V hJ φ hφ hK hKV hsupp hT hTJ
  let E₁ := vectorOpenH1Isometry q V
  let E₂ := (exists_unique_native_vector_open_extension q V).choose
  let R := (exists_unique_native_vector_open_L2_restriction q V).choose
  let N := Real.sqrt (2 * (A ^ 2 + B ^ 2))
  let Lop := fun t : Icc (0 : ℝ) T => (L t).comp E₁.toContinuousLinearMap
  have hLc : Continuous Lop := L.continuous.clm_comp continuous_const
  have hLb (t : Icc (0 : ℝ) T) : ‖Lop t‖ ≤ N := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro a
    change ‖L t (E₁ a)‖ ≤ N * ‖a‖
    exact ((L t).le_of_opNorm_le (hL.2.2.2.1 t) (E₁ a)).trans_eq
      (congrArg (fun b => N * b) (E₁.norm_map a))
  let C : NNReal := ⟨N, Real.sqrt_nonneg _⟩
  have hm : AEStronglyMeasurable (fun r => Lop (pt r)) (timeMeasure T) :=
    hLc.comp_aestronglyMeasurable continuous_projIcc.aestronglyMeasurable
  have hb : ∀ᵐ r ∂timeMeasure T, ‖Lop (pt r)‖ ≤ (C : ℝ) :=
    Eventually.of_forall fun r => hLb (pt r)
  let Q := timeOp (fun r => Lop (pt r)) hm C hb
  refine ⟨A, hA, hs, ha, N, Real.sqrt_nonneg _, Q,
    timeOp_norm_le _ hm C hb, ?_⟩
  intro Y
  have hforget := ((exists_unique_native_vector_open_H1_extension q V).choose_spec.1.2
    E₂ (exists_unique_native_vector_open_extension q V).choose_spec.1.1).1
  have hleft := (exists_unique_native_vector_open_L2_restriction q V).choose_spec.1.2.2.2.1
  filter_upwards [timeOp_apply_ae (fun r => Lop (pt r)) hm C hb Y] with r hr
  rw [hr]
  change TensorH1ComplToTensorL2 qV 1 0 (L (pt r) (E₁ (Y r))) = _
  let P := vectorL2Mul q (fun x => φ (pt r, x)) (hs (pt r)) A hA (ha (pt r))
  let PV := vectorL2Mul qV (fun x : V => φ (pt r, (x : M)))
    ((hs (pt r)).comp contMDiff_subtype_val) A hA (fun x => ha (pt r) x)
  have hf : TensorH1ComplToTensorL2 q 1 0 (E₁ (Y r)) =
      E₂ (TensorH1ComplToTensorL2 qV 1 0 (Y r)) := hforget (Y r)
  calc
    _ = R (P (TensorH1ComplToTensorL2 q 1 0 (E₁ (Y r)))) := hL.2.1 (pt r) (E₁ (Y r))
    _ = R (P (E₂ (TensorH1ComplToTensorL2 qV 1 0 (Y r)))) := congrArg (fun a => R (P a)) hf
    _ = PV (R (E₂ (TensorH1ComplToTensorL2 qV 1 0 (Y r)))) :=
      l2_weight_restrict q V _ (hs (pt r)) A hA (ha (pt r)) _
    _ = PV (TensorH1ComplToTensorL2 qV 1 0 (Y r)) := congrArg PV (hleft _)

private lemma quotient_to_density_time
    (q : SmoothRiemannianMetric I M) (V : TopologicalSpace.Opens M)
    [SigmaCompactSpace V] {J : Set ℝ} (hJ : IsOpen J)
    (ρ : ℝ × M → ℝ)
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ ρ (J ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ J, ∀ x, 0 < ρ (t, x))
    (χ η : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hcomp : HasCompactSupport χ) (hsupp : tsupport χ ⊆ (V : Set M))
    (hη : ∀ x, χ x * η x = χ x)
    {T : ℝ} (hT : 0 < T) (hTJ : Icc (0 : ℝ) T ⊆ J)
    (B₀ : ℝ) (hB₀ : 0 ≤ B₀)
    (hs : ∀ t : Icc (0 : ℝ) T, ContMDiff I 𝓘(ℝ) ∞ (fun x => η x / ρ (t, x)))
    (hb : ∀ t : Icc (0 : ℝ) T, ∀ x, |η x / ρ (t, x)| ≤ B₀) :
    let qV := q.restrictOpen V
    let pt := projIcc 0 T hT.le
    ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ ha : ∀ x, |χ x| ≤ A,
      ∃ C : ℝ, 0 ≤ C ∧
      ∃ Q : timeL2 (TensorH1Compl qV 1 0) T →L[ℝ] timeL2 (TensorH1Compl qV 1 0) T,
      ∃ B : timeL2 (TensorL2 1 0 qV) T →L[ℝ] timeL2 (TensorL2 1 0 qV) T,
        ‖Q‖ ≤ C ∧
        (∀ v, B v =ᵐ[timeMeasure T] fun r => vectorL2Mul qV (fun x : V => χ x)
          (hχ.comp contMDiff_subtype_val) A hA (fun x => ha x) (v r)) ∧
        ∀ (Y : timeL2 (TensorH1Compl qV 1 0) T) (f : ℝ → TensorL2 1 0 qV),
          ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
            fun r => vectorL2Mul qV (fun x : V => η x / ρ (pt r, (x : M)))
              ((hs (pt r)).comp contMDiff_subtype_val) B₀ hB₀ (fun x => hb (pt r) x)
              (f r)) →
          ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Q Y r)) =ᵐ[timeMeasure T]
            fun r => vectorL2Mul qV (fun x : V => χ x)
              (hχ.comp contMDiff_subtype_val) A hA (fun x => ha x) (f r)) := by
  intro qV pt
  let φ := fun p : ℝ × M => χ p.2 * ρ p
  have hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ (J ×ˢ (univ : Set M)) :=
    (hχ.comp contMDiff_snd).contMDiffOn.mul hρ
  have hsφ (t : ℝ) (_ht : t ∈ J) : tsupport (fun x => φ (t, x)) ⊆ tsupport χ :=
    tsupport_mul_subset_left
  obtain ⟨Aφ, hAφ, hsφ', haφ, C, hC, Q, hQ, hQae⟩ :=
    local_weight_time_action q V hJ φ hφ hcomp hsupp hsφ hT hTJ
  obtain ⟨A, hA, _hsχ, haχ, _hP, _hPU, _hres, B, hB, _hBu⟩ :=
    exists_native_vector_local_L2_weight_time q V hJ (fun p : ℝ × M => χ p.2)
      (hχ.comp contMDiff_snd).contMDiffOn hcomp (fun _ _ => Subset.rfl) hT hTJ
  let ha := haχ ⟨0, le_rfl, hT.le⟩
  refine ⟨A, hA, ha, C, hC, Q, B, hQ, ?_, ?_⟩
  · exact hB.1
  · intro Y f hf
    filter_upwards [hQae Y, hf] with r hQr hfr
    rw [hQr, hfr]
    apply l2_multiplier_product qV _ _ _ _ _ _ Aφ B₀ A hAφ hB₀ hA
      (fun x => haφ (pt r) x) (fun x => hb (pt r) x) (fun x => ha x)
    intro x
    change χ x * ρ (pt r, (x : M)) * (η x / ρ (pt r, (x : M))) = χ x
    have hn := (hpos (pt r) (hTJ (pt r).property) (x : M)).ne'
    rw [div_eq_mul_inv]
    calc
      _ = (χ x * η x) * (ρ (pt r, (x : M)) * (ρ (pt r, (x : M)))⁻¹) := by ring
      _ = χ x := by rw [mul_inv_cancel₀ hn, mul_one, hη]

private def uniformDensityTimeStatement
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T) (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) : Prop :=
    let q := S.family.metric c
    let qV := q.restrictOpen V
    let pt := projIcc 0 T hT.le
    let R := (exists_unique_native_vector_open_L2_restriction q V).choose
    ∃ A : ℝ, ∃ hA : 0 ≤ A, ∃ ha : ∀ x, |χ x| ≤ A,
      ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∃ B : timeL2 (TensorL2 1 0 qV) T →L[ℝ] timeL2 (TensorL2 1 0 qV) T,
        (∀ v, B v =ᵐ[timeMeasure T] fun r => vectorL2Mul qV (fun x : V => χ x)
          (hχ.comp contMDiff_subtype_val) A hA (fun x => ha x) (v r)) ∧
        ∀ (U : TopologicalSpace.Opens M) (_hVU : V ≤ U)
          (_hU : IsCompact (closure (U : Set M))),
          let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
            (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
          let qU := q.restrictOpen U
          let EU := (exists_unique_native_vector_open_extension q U).choose
          ∀ (F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
            (Z : ∀ x : M, TangentSpace I x)
            (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
              (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
            (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1),
            let Mult := (exists_unique_native_source_open_extension q U
              Z hZ hunit).choose_spec.1.2.choose
            ∀ (b : Lp ℝ 2 (riemannianVolumeMeasure I U qU))
              (_hb : b =ᵐ[riemannianVolumeMeasure I U qU] fun x : U => k c (x : M)),
              ∃ Y : timeL2 (TensorH1Compl qV 1 0) T,
                ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
                  fun r => vectorL2Mul qV (fun x : V => χ x)
                    (hχ.comp contMDiff_subtype_val) A hA (fun x => ha x)
                    (R (EU (F.vectorL2 (Mult b) (pt r))))) ∧ ‖Y‖ ^ 2 ≤ M₀

set_option maxHeartbeats 1200000 in
-- Assemble the dependent native quotient estimate and density multiplier after a default timeout.
open private l2_weight_restrict from RicciFlow.Analysis.Sobolev.VectorLocalL2WeightTime in
private lemma uniform_density_time
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    (hV : IsCompact (closure (V : Set M)))
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hcomp : HasCompactSupport χ) (hsupp : tsupport χ ⊆ (V : Set M))
    (hki : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hkm : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1) :
    uniformDensityTimeStatement (c := c) S k hT V χ hχ := by
  classical
  unfold uniformDensityTimeStatement
  intro q qV pt R
  obtain ⟨η, hη, hcη, hsη, _hbη, hnη⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I)
      hcomp V.isOpen hsupp
  have hχη (x : M) : χ x * η x = χ x := by
    by_cases hx : χ x = 0
    · rw [hx, zero_mul]
    · have he : η x = 1 :=
        ((eventually_nhdsSet_iff_forall.mp hnη) x (subset_tsupport χ hx)).self_of_nhds
      rw [he, mul_one]
  obtain ⟨Aη, _Bη, hAη, _hBη, hs, ha, _hb, Mη, hMη, hY⟩ :=
    native_uniform_local_quotient_time S hS k hk hpos hheat hT hKD
      V hV η hη hcη hsη hki hkm
  let J := {t : ℝ | c - t ∈ D.regular}
  have hJ : IsOpen J := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  let ρ := fun p : ℝ × M => k (c - p.1) p.2
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ ρ (J ×ˢ (univ : Set M)) :=
    hk.comp hm.contMDiffOn (fun p hp => ⟨hp.1, mem_univ p.2⟩)
  have hTJ : Icc (0 : ℝ) T ⊆ J := fun _ ht =>
    hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩
  obtain ⟨A, hA, haχ, C, hC, Q, B, hQ, hB, hQae⟩ :=
    quotient_to_density_time q V hJ ρ hρ (fun t ht x => hpos (c - t) ht x)
      χ η hχ hcomp hsupp hχη hT hTJ Aη hAη hs ha
  refine ⟨A, hA, haχ, C ^ 2 * Mη, mul_nonneg (sq_nonneg C) hMη, B, hB, ?_⟩
  intro U hVU hU _σU qU EU F Z hZ hunit Mult b hb
  obtain ⟨Y, hYspec, _hYuniq⟩ := hY U hVU hU F Z hZ hunit b hb
  have hYa : (fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
      fun r => vectorL2Mul qV (fun x : V => η x / k (c - pt r) x)
        ((hs (pt r)).comp contMDiff_subtype_val) Aη hAη (fun x => ha (pt r) x)
        (R (EU (F.vectorL2 (Mult b) (pt r)))) := by
    filter_upwards [hYspec.1] with r hr
    exact hr.trans (l2_weight_restrict q V _ (hs (pt r)) Aη hAη (ha (pt r)) _)
  refine ⟨Q Y, hQae Y _ hYa, ?_⟩
  calc
    ‖Q Y‖ ^ 2 ≤ (C * ‖Y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Q.le_of_opNorm_le hQ Y) 2
    _ = C ^ 2 * ‖Y‖ ^ 2 := mul_pow _ _ _
    _ ≤ C ^ 2 * Mη := mul_le_mul_of_nonneg_left hYspec.2 (sq_nonneg C)

private lemma density_weak_subsequence
    (q : SmoothRiemannianMetric I M) (T M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (s : ℕ → timeL2 (TensorH1Compl q 1 0) T)
    (u : timeL2 (TensorL2 1 0 q) T) (w : ℝ → TensorL2 1 0 q)
    (hu : u =ᵐ[timeMeasure T] w) (hs : ∀ n, ‖s n‖ ^ 2 ≤ M₀)
    (hlim : Tendsto (fun n => (TensorH1ComplToTensorL2 q 1 0).compLpL
      2 (timeMeasure T) (s n)) atTop (𝓝 u)) :
    ∃ (a : timeL2 (TensorH1Compl q 1 0) T) (ι : ℕ → ℕ),
      StrictMono ι ∧
      ((fun r => TensorH1ComplToTensorL2 q 1 0 (a r)) =ᵐ[timeMeasure T] w) ∧
      ‖a‖ ^ 2 ≤ M₀ ∧
      (∀ b : timeL2 (TensorH1Compl q 1 0) T,
        ((fun r => TensorH1ComplToTensorL2 q 1 0 (b r)) =ᵐ[timeMeasure T] w) → b = a) ∧
      ∀ l : timeL2 (TensorH1Compl q 1 0) T →L[ℝ] ℝ,
        Tendsto (fun n => l (s (ι n))) atTop (𝓝 (l a)) := by
  let j := TensorH1ComplToTensorL2 q 1 0
  let J := j.compLpL 2 (timeMeasure T)
  let R : NNReal := ⟨Real.sqrt M₀, Real.sqrt_nonneg M₀⟩
  obtain ⟨a, ι, hι, haJ, huniq, hweak, haR, _hl, _hg⟩ :=
    native_vector_time_H1_weak_compactness q T s u R
      (fun n => Real.le_sqrt_of_sq_le (hs n)) hlim
  have haid : (fun r => j (a r)) =ᵐ[timeMeasure T] w := by
    have he : J a =ᵐ[timeMeasure T] u :=
      Eventually.of_forall fun r => congrArg (fun f : timeL2 (TensorL2 1 0 q) T => f r) haJ
    exact (j.coeFn_compLpL a).symm.trans (he.trans hu)
  refine ⟨a, ι, hι, haid, (Real.le_sqrt (norm_nonneg a) hM₀).mp haR, ?_, hweak⟩
  intro b hb
  apply huniq
  exact (Lp.ext ((j.coeFn_compLpL b).trans
    (hb.trans (haid.symm.trans (j.coeFn_compLpL a).symm)))).trans haJ

private lemma l2_compact_test_locality
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B R : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ R * (g t).inner x v v)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (Aχ Bχ : ℝ) (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ)
    (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ Bχ)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hnear : ∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ y = 1)
    (t : K) (v : TensorL2 1 0 q) :
    let z := smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩
    let jz := TensorH1ComplToTensorL2 q 1 0 z
    vectorL2FamilyMass q g hb t (vectorL2Mul q χ hχ Aχ hAχ haχ v) jz =
      vectorL2FamilyMass q g hb t v jz := by
  intro z jz
  refine (denseRange_vectorH1ToTensorL2 q).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  have he := DFunLike.congr_fun (vectorH1Mul_toL2 q χ hχ Aχ Bχ hAχ hBχ haχ hbχ) a
  change TensorH1ComplToTensorL2 q 1 0 (vectorH1Mul q χ hχ Aχ Bχ hAχ hBχ haχ hbχ a) =
    vectorL2Mul q χ hχ Aχ hAχ haχ (TensorH1ComplToTensorL2 q 1 0 a) at he
  rw [← he]
  exact (vectorL2FamilyMass_h1 q g hb hA t _ z).trans
    (((vectorMetricFamily_compact_test_locality q g hb hA hR χ hχ Aχ Bχ hAχ hBχ
      haχ hbχ X hnear t a).1).trans (vectorL2FamilyMass_h1 q g hb hA t a z).symm)

private lemma supported_l2_multiplier
    (q : SmoothRiemannianMetric I M) (V : TopologicalSpace.Opens M)
    [SigmaCompactSpace V] (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ B)
    (hsupp : tsupport χ ⊆ (V : Set M)) (v : TensorL2 1 0 q) :
    let E₂ := (exists_unique_native_vector_open_extension q V).choose
    let R := (exists_unique_native_vector_open_L2_restriction q V).choose
    let P := vectorL2Mul q χ hχ A hA ha
    E₂ (R (P v)) = P v := by
  intro E₂ R P
  let L := (exists_unique_vectorH1_cutoff_localization q V χ hχ A B hA hB
    ha hb hsupp).choose
  have hL := (exists_unique_vectorH1_cutoff_localization q V χ hχ A B hA hB
    ha hb hsupp).choose_spec.1
  have hf := ((exists_unique_native_vector_open_H1_extension q V).choose_spec.1.2
    E₂ (exists_unique_native_vector_open_extension q V).choose_spec.1.1).1
  refine (denseRange_vectorH1ToTensorL2 q).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  calc
    E₂ (R (P (TensorH1ComplToTensorL2 q 1 0 a))) =
        E₂ (TensorH1ComplToTensorL2 (q.restrictOpen V) 1 0 (L a)) :=
      congrArg E₂ (hL.2.1 a).symm
    _ = TensorH1ComplToTensorL2 q 1 0 (vectorOpenH1Isometry q V (L a)) := (hf (L a)).symm
    _ = TensorH1ComplToTensorL2 q 1 0 (vectorH1Mul q χ hχ A B hA hB ha hb a) :=
      congrArg (TensorH1ComplToTensorL2 q 1 0) (hL.1 a)
    _ = P (TensorH1ComplToTensorL2 q 1 0 a) :=
      DFunLike.congr_fun (vectorH1Mul_toL2 q χ hχ A B hA hB ha hb) a

open private compactExtension extension_unique extension_off_support from
  RicciFlow.Analysis.Sobolev.VectorOpenH1Extension in
private lemma compact_extension_near
    (q : SmoothRiemannianMetric I M) (V : TopologicalSpace.Opens M)
    [SigmaCompactSpace V] (χ : M → ℝ)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := V))
    (hnear : ∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ (y : M) = 1) :
    ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
      vectorOpenH1Isometry q V
          (smoothToTensorH1Compl (q.restrictOpen V) 1 0
            ⟨compactTangentTensorEquiv (q.restrictOpen V) X⟩) =
        smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q Y⟩ ∧
      ∀ x ∈ tsupport Y.val, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨Y, hY, he⟩ := (exists_unique_native_vector_open_H1_extension q V).choose_spec.1.1 X
  refine ⟨Y, he, ?_⟩
  have hs : tsupport Y.val ⊆ (Subtype.val : V → M) '' tsupport X.val := by
    apply closure_minimal _ ((X.property.image continuous_subtype_val).isClosed)
    intro x hx
    by_contra hn
    apply hx
    rw [extension_unique q V X Y hY]
    exact extension_off_support q V X x hn
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hs hx
  exact hnear y hy

open private l2_weight_restrict from RicciFlow.Analysis.Sobolev.VectorLocalL2WeightTime in
private lemma open_cutoff_pairings
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B R CV BV RV : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ R * (g t).inner x v v)
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    (hbV : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set V)
      (q.restrictOpen V) ((g t).restrictOpen V) CV)
    (hAV : ∀ t ∈ K, VectorConnectionBound (q.restrictOpen V) ((g t).restrictOpen V) BV)
    (hRV : ∀ t ∈ K, ∀ (x : V) (v : TangentSpace I x),
      |ricciTensor ((g t).restrictOpen V) x v v| ≤ RV * ((g t).restrictOpen V).inner x v v)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (Aχ Bχ : ℝ) (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ) (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ Bχ)
    (hsupp : tsupport χ ⊆ (V : Set M)) :
    let qV := q.restrictOpen V
    let gV := fun t => (g t).restrictOpen V
    let E₁ := vectorOpenH1Isometry q V
    let E₂ := (exists_unique_native_vector_open_extension q V).choose
    let R₂ := (exists_unique_native_vector_open_L2_restriction q V).choose
    let L := (exists_unique_vectorH1_cutoff_localization q V χ hχ Aχ Bχ hAχ hBχ
      haχ hbχ hsupp).choose
    (∀ (t : K) (a b : TensorH1Compl qV 1 0),
      vectorMetricFamilyFlux q g hb hA hR t (E₁ a) (E₁ b) =
        vectorMetricFamilyFlux qV gV hbV hAV hRV t a b) →
    (∀ (t : K) (a b : TensorL2 1 0 qV),
      vectorL2FamilyMass q g hb t (E₂ a) (E₂ b) =
        vectorL2FamilyMass qV gV hbV t a b) →
    ∀ (X : compactlySupportedSmoothTangentSections (I := I) (M := V)),
      (∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ (y : M) = 1) →
      let z := smoothToTensorH1Compl qV 1 0 ⟨compactTangentTensorEquiv qV X⟩
      let jz := TensorH1ComplToTensorL2 qV 1 0 z
      ∀ t : K,
        (∀ a : TensorH1Compl q 1 0,
          vectorMetricFamilyFlux q g hb hA hR t a (E₁ z) =
            vectorMetricFamilyFlux qV gV hbV hAV hRV t (L a) z) ∧
        ∀ v : TensorL2 1 0 q,
          vectorL2FamilyMass q g hb t v (E₂ jz) =
            vectorL2FamilyMass qV gV hbV t (R₂ v) jz := by
  intro qV gV E₁ E₂ R₂ L hflux hmass X hnear z jz t
  have hnV (x : V) (hx : x ∈ tsupport X.val) :
      ∀ᶠ y : V in 𝓝 x, χ (y : M) = 1 :=
    continuous_subtype_val.continuousAt.tendsto.eventually (hnear x hx)
  obtain ⟨Y, heY, hnY⟩ := compact_extension_near q V χ X hnear
  have he : E₁ z = smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q Y⟩ := heY
  have hf := ((exists_unique_native_vector_open_H1_extension q V).choose_spec.1.2
    E₂ (exists_unique_native_vector_open_extension q V).choose_spec.1.1).1
  have he₂ : E₂ jz = TensorH1ComplToTensorL2 q 1 0
      (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q Y⟩) :=
    (hf z).symm.trans (congrArg (TensorH1ComplToTensorL2 q 1 0) he)
  have hbg : ∀ x : V, Real.sqrt (qV.inner x
      (gradFun qV (fun y : V => χ y) x) (gradFun qV (fun y : V => χ y) x)) ≤ Bχ := by
    intro x
    have hd := gradFun_restrictOpen q V χ x (hχ.mdifferentiable (by norm_num)).mdifferentiableAt
    rw [mfderiv_subtype_val_apply] at hd
    change Real.sqrt ((q.restrictOpen V).inner x _ _) ≤ Bχ
    rw [SmoothRiemannianMetric.restrictOpen_inner, hd]
    exact hbχ x
  refine ⟨?_, ?_⟩
  · intro a
    have hl := (vectorMetricFamily_compact_test_locality q g hb hA hR χ hχ
      Aχ Bχ hAχ hBχ haχ hbχ Y hnY t a).2.2.2
    rw [← he] at hl
    have hL := (exists_unique_vectorH1_cutoff_localization q V χ hχ Aχ Bχ hAχ hBχ
      haχ hbχ hsupp).choose_spec.1.1 a
    exact hl.symm.trans ((congrArg (fun v => vectorMetricFamilyFlux q g hb hA hR t v (E₁ z))
      hL.symm).trans (hflux t (L a) z))
  · intro v
    let P := vectorL2Mul q χ hχ Aχ hAχ haχ
    have hloc : vectorL2FamilyMass q g hb t (P v) (E₂ jz) =
        vectorL2FamilyMass q g hb t v (E₂ jz) := by
      rw [he₂]
      exact l2_compact_test_locality q g hb hA hR χ hχ Aχ Bχ hAχ hBχ haχ hbχ Y hnY t v
    calc
      _ = vectorL2FamilyMass q g hb t (P v) (E₂ jz) := hloc.symm
      _ = vectorL2FamilyMass q g hb t (E₂ (R₂ (P v))) (E₂ jz) :=
        congrArg (fun a => vectorL2FamilyMass q g hb t a (E₂ jz))
          (supported_l2_multiplier q V χ hχ Aχ Bχ hAχ hBχ haχ hbχ hsupp v).symm
      _ = vectorL2FamilyMass qV gV hbV t (R₂ (P v)) jz := hmass t _ _
      _ = vectorL2FamilyMass qV gV hbV t
          (vectorL2Mul qV (fun x : V => χ x) (hχ.comp contMDiff_subtype_val)
            Aχ hAχ (fun x => haχ x) (R₂ v)) jz :=
        congrArg (fun a => vectorL2FamilyMass qV gV hbV t a jz)
          (l2_weight_restrict q V χ hχ Aχ hAχ haχ v)
      _ = vectorL2FamilyMass qV gV hbV t (R₂ v) jz :=
        l2_compact_test_locality qV gV hbV hAV hRV (fun x : V => χ x)
          (hχ.comp contMDiff_subtype_val) Aχ Bχ hAχ hBχ (fun x => haχ x) hbg X hnV t _

open private h1_mul_extension from RicciFlow.Analysis.Sobolev.FixedLocalH1Comparison in
private lemma nested_cutoff_H1
    (q : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ B)
    (hsupp : tsupport χ ⊆ (V : Set M))
    (hbU : ∀ x : U, Real.sqrt ((q.restrictOpen U).inner x
      (gradFun (q.restrictOpen U) (fun y : U => χ y) x)
      (gradFun (q.restrictOpen U) (fun y : U => χ y) x)) ≤ B)
    (hsU : tsupport (fun x : U => χ (x : M)) ⊆ (nestedOpen (U := U) (V := V) : Set U)) :
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let L := (exists_unique_vectorH1_cutoff_localization q V χ hχ A B hA hB ha hb hsupp).choose
    let LW := (exists_unique_vectorH1_cutoff_localization (q.restrictOpen U) W
      (fun x : U => χ x) (hχ.comp contMDiff_subtype_val) A B hA hB
      (fun x => ha x) hbU hsU).choose
    let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
    ∀ a : TensorH1Compl (q.restrictOpen U) 1 0,
      L (vectorOpenH1Isometry q U a) = Kv (LW a) := by
  intro W _σW L LW Kv a
  apply (vectorOpenH1Isometry q V).injective
  have hL := (exists_unique_vectorH1_cutoff_localization q V χ hχ
    A B hA hB ha hb hsupp).choose_spec.1.1 (vectorOpenH1Isometry q U a)
  have hW := (exists_unique_vectorH1_cutoff_localization (q.restrictOpen U) W
    (fun x : U => χ x) (hχ.comp contMDiff_subtype_val) A B hA hB
    (fun x => ha x) hbU hsU).choose_spec.1.1 a
  have hn := (exists_unique_native_nested_vector_H1_transport q hVU).choose_spec.1.2.2.2.2.2
    (LW a)
  calc
    _ = vectorH1Mul q χ hχ A B hA hB ha hb (vectorOpenH1Isometry q U a) := hL
    _ = vectorOpenH1Isometry q U
        (vectorH1Mul (q.restrictOpen U) (fun x : U => χ x)
          (hχ.comp contMDiff_subtype_val) A B hA hB (fun x => ha x) hbU a) :=
      h1_mul_extension q U χ hχ A B hA hB ha hb hbU a
    _ = vectorOpenH1Isometry q U (vectorOpenH1Isometry (q.restrictOpen U) W (LW a)) :=
      congrArg (vectorOpenH1Isometry q U) hW.symm
    _ = vectorOpenH1Isometry q V (Kv (LW a)) := hn.symm

set_option maxHeartbeats 1200000 in
-- Reconcile dependent direct and nested moving forms after the default-budget timeout.
open private vector_nested_restrict_extension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalVectorRowLimit in
private lemma nested_test_pairings
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hb : ∀ x, Real.sqrt ((S.family.metric c).inner x
      (gradFun (S.family.metric c) χ x) (gradFun (S.family.metric c) χ x)) ≤ B)
    (hsupp : tsupport χ ⊆ (V : Set M)) :
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let qV := q.restrictOpen V
    let gU := fun r => (S.family.metric r).restrictOpen U
    let gV := fun r => (S.family.metric r).restrictOpen V
    let EU := (exists_unique_native_vector_open_extension q U).choose
    let RV := (exists_unique_native_vector_open_L2_restriction q V).choose
    let L := (exists_unique_vectorH1_cutoff_localization q V χ hχ A B hA hB ha hb hsupp).choose
    ∀ (X : compactlySupportedSmoothTangentSections (I := I) (M := V)),
      (∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ (y : M) = 1) →
      let z := smoothToTensorH1Compl qV 1 0 ⟨compactTangentTensorEquiv qV X⟩
      let jz := TensorH1ComplToTensorL2 qV 1 0 z
      ∃ zU : TensorH1Compl qU 1 0,
        (∀ u : TensorL2 1 0 qU,
          ⟪u, TensorH1ComplToTensorL2 qU 1 0 zU⟫_ℝ = ⟪RV (EU u), jz⟫_ℝ) ∧
        ∀ t : Icc (c - T) c,
          (∀ a : TensorH1Compl qU 1 0,
            vectorMetricFamilyFlux qU gU FU.metricBound FU.connectionBound FU.ricciBound t a zU =
              vectorMetricFamilyFlux qV gV FV.metricBound FV.connectionBound FV.ricciBound t
                (L (vectorOpenH1Isometry q U a)) z) ∧
          ∀ u : TensorL2 1 0 qU,
            vectorL2FamilyMass qU gU FU.metricBound t u
                (TensorH1ComplToTensorL2 qU 1 0 zU) =
              vectorL2FamilyMass qV gV FV.metricBound t (RV (EU u)) jz := by
  classical
  intro q qU qV gU gV EU RV L X hnear z jz
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let qW := qU.restrictOpen W
  let gW := fun r => (gU r).restrictOpen W
  let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
  let Kv := (exists_unique_native_nested_vector_H1_transport q hVU).choose
  let EW₁ := vectorOpenH1Isometry qU W
  let EW₂ := (exists_unique_native_vector_open_extension qU W).choose
  let RW := (exists_unique_native_vector_open_L2_restriction qU W).choose
  let F := flatNestedDiffeo (I := I) hVU
  obtain ⟨XW, hXW, heXW⟩ :=
    (exists_unique_native_nested_vector_H1_transport q hVU).choose_spec.1.2.2.2.1 X
  let zW := smoothToTensorH1Compl qW 1 0 ⟨compactTangentTensorEquiv qW XW⟩
  have hzW : Kv.symm z = zW := heXW
  have hKz : Kv zW = z := by rw [← hzW, Kv.apply_symm_apply]
  have hjW : TensorH1ComplToTensorL2 qW 1 0 zW = Jv.symm jz := by
    rw [← hzW]
    exact (exists_unique_native_nested_vector_H1_transport q hVU).choose_spec.1.2.1 z
  have hforget := ((exists_unique_native_vector_open_H1_extension qU W).choose_spec.1.2
    EW₂ (exists_unique_native_vector_open_extension qU W).choose_spec.1.1).1
  have he : TensorH1ComplToTensorL2 qU 1 0 (EW₁ zW) = EW₂ (Jv.symm jz) :=
    (hforget zW).trans (congrArg EW₂ hjW)
  have hres (u : TensorL2 1 0 qU) : Jv (RW u) = RV (EU u) :=
    vector_nested_restrict_extension q hVU u
  have hbg : ∀ x : U, Real.sqrt (qU.inner x
      (gradFun qU (fun y : U => χ y) x) (gradFun qU (fun y : U => χ y) x)) ≤ B := by
    intro x
    have hd := gradFun_restrictOpen q U χ x (hχ.mdifferentiable (by norm_num)).mdifferentiableAt
    rw [mfderiv_subtype_val_apply] at hd
    change Real.sqrt ((q.restrictOpen U).inner x _ _) ≤ B
    rw [SmoothRiemannianMetric.restrictOpen_inner, hd]
    exact hb x
  have hsu : tsupport (fun x : U => χ (x : M)) ⊆ (W : Set U) := by
    have hh := (continuous_subtype_val : Continuous (Subtype.val : U → M)).closure_preimage_subset
      (Function.support χ)
    intro x hx
    exact hsupp (hh hx)
  let LW := (exists_unique_vectorH1_cutoff_localization qU W
    (fun x : U => χ x) (hχ.comp contMDiff_subtype_val) A B hA hB
    (fun x => ha x) hbg hsu).choose
  have hloc (a : TensorH1Compl qU 1 0) : L (vectorOpenH1Isometry q U a) = Kv (LW a) :=
    nested_cutoff_H1 q hVU χ hχ A B hA hB ha hb hsupp hbg hsu a
  have hsp : tsupport XW.val ⊆ F.symm ⁻¹' tsupport X.val := by
    apply closure_minimal _ ((isClosed_tsupport X.val).preimage F.symm.continuous)
    intro x hx
    apply subset_tsupport X.val
    change X.val (F.symm x) ≠ 0
    rw [← hXW x]
    exact hx
  have hnW (x : W) (hx : x ∈ tsupport XW.val) :
      ∀ᶠ y : U in 𝓝 (x : U), χ (y : M) = 1 := by
    have hn := hnear (F.symm x) (hsp hx)
    change ∀ᶠ y : M in 𝓝 ((x : U) : M), χ y = 1 at hn
    exact continuous_subtype_val.continuousAt.tendsto.eventually hn
  obtain ⟨hbW, hAW, hRW, _hScW, hforms, _hscalar, _hscalarL2, hmass⟩ :=
    exists_native_open_family_forms qU gU FU.metricBound FU.connectionBound
      FU.ricciBound FU.scalarBound W
  have hpair := open_cutoff_pairings qU gU FU.metricBound FU.connectionBound FU.ricciBound
    W hbW hAW hRW (fun x : U => χ x) (hχ.comp contMDiff_subtype_val)
    A B hA hB (fun x => ha x) hbg hsu
    (fun t a b => (hforms t a b).2.2.2)
    (fun t a b => (hmass EW₂ (exists_unique_native_vector_open_extension qU W).choose_spec.1.1
      t a b).1) XW hnW
  have hnested := native_nested_local_family_forms q S.family.metric (Icc (c - T) c) hVU
    FV.metricBound hbW FV.connectionBound hAW FV.ricciBound hRW
  refine ⟨EW₁ zW, ?_, ?_⟩
  · intro u
    rw [he]
    calc
      _ = ⟪RW u, Jv.symm jz⟫_ℝ :=
        ((exists_unique_native_vector_open_L2_restriction qU W).choose_spec.1.2.2.1 u _).symm
      _ = ⟪Jv (RW u), jz⟫_ℝ := by
        simpa only [Jv.apply_symm_apply] using (Jv.inner_map_map (RW u) (Jv.symm jz)).symm
      _ = ⟪RV (EU u), jz⟫_ℝ := congrArg (fun v => ⟪v, jz⟫_ℝ) (hres u)
  · intro t
    refine ⟨?_, ?_⟩
    · intro a
      have hn := (hnested.1 t (LW a) zW).2.2.2
      change vectorMetricFamilyFlux qV gV FV.metricBound FV.connectionBound FV.ricciBound t
        (Kv (LW a)) (Kv zW) = _ at hn
      rw [hKz, ← hloc] at hn
      exact (hpair t).1 a |>.trans hn.symm
    · intro u
      have hn := hnested.2.2.1 t (RW u) (TensorH1ComplToTensorL2 qW 1 0 zW)
      change vectorL2FamilyMass qV gV FV.metricBound t
        (Jv (RW u)) (Jv (TensorH1ComplToTensorL2 qW 1 0 zW)) = _ at hn
      have hJj : Jv (TensorH1ComplToTensorL2 qW 1 0 zW) = jz := by
        rw [hjW, Jv.apply_symm_apply]
      rw [hJj, hres] at hn
      have hfz : TensorH1ComplToTensorL2 qU 1 0 (EW₁ zW) =
          EW₂ (TensorH1ComplToTensorL2 qW 1 0 zW) := hforget zW
      rw [hfz]
      exact (hpair t).2 u |>.trans hn.symm

set_option maxHeartbeats 1800000 in
-- Transfer both dependent native carriers after recorded default and 600000-heartbeat timeouts.
open private l2_weight_restrict from RicciFlow.Analysis.Sobolev.VectorLocalL2WeightTime in
private lemma localized_slab_integral
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (FU : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S U) hT)
    (FV : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V) hT)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |χ x| ≤ A)
    (hb : ∀ x, Real.sqrt ((S.family.metric c).inner x
      (gradFun (S.family.metric c) χ x) (gradFun (S.family.metric c) χ x)) ≤ B)
    (hsupp : tsupport χ ⊆ (V : Set M)) :
    let q := S.family.metric c
    let qU := q.restrictOpen U
    let qV := q.restrictOpen V
    let gV := fun r => (S.family.metric r).restrictOpen V
    let EU := (exists_unique_native_vector_open_extension q U).choose
    let RV := (exists_unique_native_vector_open_L2_restriction q V).choose
    let pt := projIcc 0 T hT.le
    let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
      sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
    ∀ (u : TensorL2 1 0 qU) (Y : timeL2 (TensorH1Compl qV 1 0) T),
      ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
        fun r => vectorL2Mul qV (fun x : V => χ x) (hχ.comp contMDiff_subtype_val)
          A hA (fun x => ha x) (RV (EU (FU.vectorL2 u (pt r))))) →
      ∀ (X : compactlySupportedSmoothTangentSections (I := I) (M := V)),
        (∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ (y : M) = 1) →
        let z := smoothToTensorH1Compl qV 1 0 ⟨compactTangentTensorEquiv qV X⟩
        let jz := TensorH1ComplToTensorL2 qV 1 0 z
        ∀ t : Icc (0 : ℝ) T,
          IntervalIntegrable (fun r => vectorMetricFamilyFlux qV gV
            FV.metricBound FV.connectionBound FV.ricciBound (pr r) (Y r) z) volume 0 t ∧
          vectorL2FamilyMass qV gV FV.metricBound (pr t)
              (RV (EU (FU.vectorL2 u t))) jz =
            ⟪RV (EU u), jz⟫_ℝ + ∫ r in (0 : ℝ)..t, vectorMetricFamilyFlux qV gV
              FV.metricBound FV.connectionBound FV.ricciBound (pr r) (Y r) z := by
  intro q qU qV gV EU RV pt pr u Y hY X hnear z jz t
  obtain ⟨zU, hsrc, hpair⟩ := nested_test_pairings S hT hVU FU FV χ hχ A B hA hB
    ha hb hsupp X hnear
  let L := (exists_unique_vectorH1_cutoff_localization q V χ hχ A B hA hB ha hb hsupp).choose
  let E₁ := vectorOpenH1Isometry q U
  let P := vectorL2Mul q χ hχ A hA ha
  let PV := vectorL2Mul qV (fun x : V => χ x) (hχ.comp contMDiff_subtype_val)
    A hA (fun x => ha x)
  have hL := (exists_unique_vectorH1_cutoff_localization q V χ hχ A B hA hB
    ha hb hsupp).choose_spec.1.2.1
  have hf := ((exists_unique_native_vector_open_H1_extension q U).choose_spec.1.2
    EU (exists_unique_native_vector_open_extension q U).choose_spec.1.1).1
  obtain ⟨_p, _hp, _hd, _hi, hFae, _htrace⟩ := FU.vectorWeak u
  have hYa : Y =ᵐ[timeMeasure T] fun r => L (E₁ (FU.vectorH1 u r)) := by
    filter_upwards [hY, hFae] with r hr hfr
    apply vectorH1ToTensorL2_injective qV
    calc
      TensorH1ComplToTensorL2 qV 1 0 (Y r) = PV (RV (EU (FU.vectorL2 u (pt r)))) := hr
      _ = PV (RV (EU (TensorH1ComplToTensorL2 qU 1 0 (FU.vectorH1 u r)))) :=
        congrArg (fun a => PV (RV (EU a))) hfr
      _ = RV (P (EU (TensorH1ComplToTensorL2 qU 1 0 (FU.vectorH1 u r)))) :=
        (l2_weight_restrict q V χ hχ A hA ha _).symm
      _ = RV (P (TensorH1ComplToTensorL2 q 1 0 (E₁ (FU.vectorH1 u r)))) :=
        congrArg (fun a => RV (P a)) (hf _).symm
      _ = TensorH1ComplToTensorL2 qV 1 0 (L (E₁ (FU.vectorH1 u r))) := (hL _).symm
  let f := fun r => vectorMetricFamilyFlux qV gV
    FV.metricBound FV.connectionBound FV.ricciBound (pr r) (Y r) z
  let fU := fun r => vectorMetricFamilyFlux qU (fun s => (S.family.metric s).restrictOpen U)
    FU.metricBound FU.connectionBound FU.ricciBound (pr r) (FU.vectorH1 u r) zU
  have hfe : fU =ᵐ[timeMeasure T] f := by
    filter_upwards [hYa] with r hr
    exact ((hpair (pr r)).1 (FU.vectorH1 u r)).trans
      (congrArg (fun a => vectorMetricFamilyFlux qV gV FV.metricBound FV.connectionBound
        FV.ricciBound (pr r) a z) hr.symm)
  have hfeI := ae_mono (Measure.restrict_mono
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ t.property)) le_rfl) hfe
  obtain ⟨hi, heq⟩ := slab_weak_integral (solutionOnRestrictOpen S U) hT FU u zU t
  refine ⟨hi.congr_ae hfeI, ?_⟩
  calc
    _ = vectorL2FamilyMass qU (fun s => (S.family.metric s).restrictOpen U)
        FU.metricBound (pr t) (FU.vectorL2 u t) (TensorH1ComplToTensorL2 qU 1 0 zU) :=
      ((hpair (pr t)).2 (FU.vectorL2 u t)).symm
    _ = ⟪u, TensorH1ComplToTensorL2 qU 1 0 zU⟫_ℝ + ∫ r in (0 : ℝ)..t, fU r := heq
    _ = ⟪RV (EU u), jz⟫_ℝ + ∫ r in (0 : ℝ)..t, f r :=
      congrArg₂ (· + ·) (hsrc u) (intervalIntegral.integral_congr_ae_restrict hfeI)

open private ae_open from RicciFlow.Analysis.Integration.L2.ScalarOpenRestriction in
private lemma dominated_source_restriction
    (q : SmoothRiemannianMetric I M) (V : TopologicalSpace.Opens M)
    [SigmaCompactSpace V]
    (A : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] TensorL2 1 0 q)
    (B : Lp ℝ 2 (riemannianVolumeMeasure I V (q.restrictOpen V)) →L[ℝ]
      TensorL2 1 0 (q.restrictOpen V)) :
    let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm q).choose
    let E₂ := (exists_unique_native_vector_open_extension q V).choose
    let R := (exists_unique_native_vector_open_L2_restriction q V).choose
    let Rs := (exists_unique_scalar_open_L2_restriction q V).choose
    (∀ b, ∀ᵐ x ∂riemannianVolumeMeasure I M q, N (A b) x ≤ |b x|) →
    (∀ b, E₂ (B b) = A (scalarOpenL2Isometry q V b)) →
    ∀ b, R (A b) = B (Rs b) := by
  intro N E₂ R Rs hbound hext b
  let qV := q.restrictOpen V
  let NV := (VectorPhysicalNorm.exists_unique_physical_vector_norm qV).choose
  have hN := (VectorPhysicalNorm.exists_unique_physical_vector_norm qV).choose_spec.1
  have hR := (exists_unique_native_vector_open_L2_restriction q V).choose_spec.1
  have hS := (exists_unique_scalar_open_L2_restriction q V).choose_spec.1
  let d := b - scalarOpenL2Isometry q V (Rs b)
  have hd : Rs d = 0 := by
    change Rs (b - scalarOpenL2Isometry q V (Rs b)) = 0
    rw [map_sub, hS.2.2.2.1, sub_self]
  have hd0 : (fun x : V => d (x : M)) =ᵐ[riemannianVolumeMeasure I V qV] 0 := by
    have hh := hS.1 d
    rw [hd] at hh
    exact hh.symm.trans (Lp.coeFn_zero ℝ 2 _)
  have hn : NV (R (A d)) = 0 := by
    apply Lp.ext
    have hr : NV (R (A d)) = Rs (N (A d)) := hR.2.2.2.2.1 (A d)
    have hval := hS.1 (N (A d))
    rw [← hr] at hval
    have hbd := ae_open q V _ (hbound d)
    filter_upwards [hval, hbd, hd0, (hN.2.2.1 (R (A d))).2,
      Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I V qV)]
      with x hx hb hd hn hz
    rw [hx] at hn ⊢
    rw [hd, Pi.zero_apply, abs_zero] at hb
    exact (le_antisymm hb hn).trans hz.symm
  have hv : R (A d) = 0 := by
    apply norm_eq_zero.mp
    calc
      ‖R (A d)‖ = ‖NV (R (A d))‖ := (hN.2.2.1 (R (A d))).1.symm
      _ = 0 := by rw [hn, norm_zero]
  have he : R (A d) = R (A b) - B (Rs b) := by
    change R (A (b - scalarOpenL2Isometry q V (Rs b))) = _
    rw [map_sub, map_sub, ← hext, hR.2.2.2.1]
  exact sub_eq_zero.mp (he.symm.trans hv)

set_option maxHeartbeats 600000 in
-- Nested chosen source and restriction maps exceed the default elaboration budget.
open private actual_row_restriction from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily in
open private vector_nested_restrict_extension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalVectorRowLimit in
private lemma original_source_restriction
    (q : SmoothRiemannianMetric I M) (f : M → ℝ)
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [SigmaCompactSpace V]
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1)
    (bU : Lp ℝ 2 (riemannianVolumeMeasure I U (q.restrictOpen U)))
    (bV : Lp ℝ 2 (riemannianVolumeMeasure I V (q.restrictOpen V)))
    (hbU : bU =ᵐ[riemannianVolumeMeasure I U (q.restrictOpen U)] fun x : U => f (x : M))
    (hbV : bV =ᵐ[riemannianVolumeMeasure I V (q.restrictOpen V)] fun x : V => f (x : M)) :
    let MU := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2.choose
    let MV := (exists_unique_native_source_open_extension q V Z hZ hunit).choose_spec.1.2.choose
    let EU := (exists_unique_native_vector_open_extension q U).choose
    let RV := (exists_unique_native_vector_open_L2_restriction q V).choose
    RV (EU (MU bU)) = MV bV := by
  intro MU MV EU RV
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let qU := q.restrictOpen U
  let Jv := (exists_unique_native_nested_vector_transport q hVU).choose
  let Js := (exists_unique_native_nested_scalar_transport q hVU).2.2.2.choose
  let RW := (exists_unique_native_vector_open_L2_restriction qU W).choose
  let Rs := (exists_unique_scalar_open_L2_restriction qU W).choose
  let N := (VectorPhysicalNorm.exists_unique_physical_vector_norm qU).choose
  have hN := (VectorPhysicalNorm.exists_unique_physical_vector_norm qU).choose_spec.1
  let MW := (exists_unique_native_nested_weighted_source q hVU Z hZ hunit).choose
  have hMW := (exists_unique_native_nested_weighted_source q hVU Z hZ hunit).choose_spec.1
  have hMU := (exists_unique_native_source_open_extension q U Z hZ hunit).choose_spec.1.2
    |>.choose_spec.1.1
  have hbound := (hMU.2.2 N hN.1 hN.2.1).1
  have hr : RW (MU bU) = MW (Rs bU) :=
    dominated_source_restriction qU W MU MW hbound hMW.2.2.1 bU
  calc
    RV (EU (MU bU)) = Jv (RW (MU bU)) := (vector_nested_restrict_extension q hVU _).symm
    _ = Jv (MW (Rs bU)) := congrArg Jv hr
    _ = MV (Js (Rs bU)) := hMW.2.1 _
    _ = MV bV := congrArg MV (actual_row_restriction q f hVU bU bV hbU hbV)

private lemma slab_flux_weak_limit
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT)
    (s : ℕ → timeL2 (TensorH1Compl (S.family.metric c) 1 0) T)
    (Y : timeL2 (TensorH1Compl (S.family.metric c) 1 0) T)
    (hweak : ∀ l : timeL2 (TensorH1Compl (S.family.metric c) 1 0) T →L[ℝ] ℝ,
      Tendsto (fun n => l (s n)) atTop (𝓝 (l Y)))
    (z : TensorH1Compl (S.family.metric c) 1 0) (t : Icc (0 : ℝ) T) :
    let q := S.family.metric c
    let pt := projIcc 0 T hT.le
    let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
      sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
    let f := fun A : timeL2 (TensorH1Compl q 1 0) T => fun r =>
      vectorMetricFamilyFlux q S.family.metric F.metricBound F.connectionBound F.ricciBound
        (pr r) (A r) z
    IntervalIntegrable (f Y) volume 0 t ∧
      (∀ n, IntervalIntegrable (f (s n)) volume 0 t) ∧
      Tendsto (fun n => ∫ r in (0 : ℝ)..t, f (s n) r) atTop
        (𝓝 (∫ r in (0 : ℝ)..t, f Y r)) := by
  classical
  intro q pt pr f
  have hp : Continuous pr := by
    apply Continuous.subtype_mk
    exact continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
  let zt : timeL2 (TensorH1Compl q 1 0) T :=
    indicatorConstLp 2 measurableSet_Ioc (measure_ne_top (timeMeasure T) (Ioc 0 (t : ℝ))) z
  have hpass := (vectorMetricFamilyFlux_weak_tests q S.family.metric F.metricBound
    F.connectionBound F.ricciBound hS.smoothMetric hKD
    (zero_le_one.trans F.curvatureConstant_ge_one) pr hp (timeMeasure T) s Y hweak).2.2 zt
  have he (A : timeL2 (TensorH1Compl q 1 0) T) :
      (fun r => vectorMetricFamilyFlux q S.family.metric F.metricBound F.connectionBound
        F.ricciBound (pr r) (A r) (zt r)) =ᵐ[timeMeasure T]
      (Ioc (0 : ℝ) (t : ℝ)).indicator (f A) := by
    filter_upwards [(@indicatorConstLp_coeFn ℝ (TensorH1Compl q 1 0) _ 2
      (timeMeasure T) _ (Ioc 0 (t : ℝ)) measurableSet_Ioc (measure_ne_top _ _) z)] with r hr
    change zt r = (Ioc (0 : ℝ) (t : ℝ)).indicator (fun _ => z) r at hr
    rw [hr]
    by_cases hx : r ∈ Ioc (0 : ℝ) (t : ℝ)
    · simp only [indicator_of_mem hx]
      rfl
    · simp only [indicator_of_notMem hx, map_zero]
  have hs : Ioc (0 : ℝ) (t : ℝ) ⊆ Icc (0 : ℝ) T :=
    fun _ hr => ⟨hr.1.le, hr.2.trans t.property.2⟩
  have hi (A : timeL2 (TensorH1Compl q 1 0) T)
      (h : Integrable (fun r => vectorMetricFamilyFlux q S.family.metric
        F.metricBound F.connectionBound F.ricciBound (pr r) (A r) (zt r)) (timeMeasure T)) :
      IntervalIntegrable (f A) volume 0 t := by
    have hw := (integrable_indicator_iff measurableSet_Ioc).mp (h.congr (he A))
    change Integrable (f A) ((volume.restrict (Icc (0 : ℝ) T)).restrict (Ioc 0 (t : ℝ))) at hw
    rw [Measure.restrict_restrict_of_subset hs] at hw
    exact intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1 |>.mpr hw
  have heq (A : timeL2 (TensorH1Compl q 1 0) T) :
      (∫ r, vectorMetricFamilyFlux q S.family.metric F.metricBound F.connectionBound
        F.ricciBound (pr r) (A r) (zt r) ∂timeMeasure T) = ∫ r in (0 : ℝ)..t, f A r := by
    rw [integral_congr_ae (he A), integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le t.property.1]
    change (∫ r, f A r ∂(volume.restrict (Icc (0 : ℝ) T)).restrict (Ioc 0 (t : ℝ))) = _
    rw [Measure.restrict_restrict_of_subset hs]
  refine ⟨hi Y hpass.1, fun n => hi (s n) (hpass.2.1 n), ?_⟩
  simpa only [heq] using hpass.2.2

set_option maxHeartbeats 12000000 in
-- Assemble dependent canonical witnesses after recorded default and 4800000-heartbeat timeouts.
/-- The original canonical density satisfies its moving compact-test weak equation. -/
theorem native_canonical_vector_weak_equation
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hki : Integrable (k c) (riemannianVolumeMeasure I M (S.family.metric c)))
    (hkm : (∫ x, k c x ∂riemannianVolumeMeasure I M (S.family.metric c)) ≤ 1)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) :
    nativeCanonicalVectorWeakEquationContract S k hT ht := by
  classical
  unfold nativeCanonicalVectorWeakEquationContract
  intro q O _σO Test hc pt pr V qV g
  obtain ⟨F₀, b₀, hb₀, _hcmp⟩ := exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  let FV := F₀ V
  let bV := b₀ V
  have hbV : bV =ᵐ[riemannianVolumeMeasure I V.val qV]
      fun x : V.val => k c (x : M) := (hb₀ V).1
  refine ⟨FV, bV, hbV, ?_⟩
  intro χ hχ hcomp hsupp
  obtain ⟨A, hA, ha, M₀, hM₀, Btime, hBtime, hUniform⟩ :=
    uniform_density_time S hS k hk hpos hheat hT hKD
      V.val V.property χ hχ hcomp hsupp hki hkm
  obtain ⟨_Aχ, Bχ, _hAχ, hBχ, _hsχ, _haχ, hbχ, _hcχ⟩ :=
    exists_vectorH1Weight_continuous q isOpen_univ
      (hχ.comp contMDiff_snd).contMDiffOn hcomp
      (fun _ _ => subset_rfl) (subset_univ (Icc (0 : ℝ) 1))
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hgrad := hbχ t₀
  refine ⟨A, hA, ha, M₀, hM₀, ?_⟩
  intro Z u
  obtain ⟨W, hW, hseq⟩ := ht.choose_spec V Z
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  let U : ℕ → TopologicalSpace.Opens M :=
    fun n => V.val ⊔ ⟨interior (K n), isOpen_interior⟩
  have hU (n : ℕ) : IsCompact (closure (U n : Set M)) := by
    change IsCompact (closure ((V.val : Set M) ∪ interior (K n)))
    rw [closure_union]
    exact V.property.union ((K.isCompact n).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact n).isClosed))
  have hmU : Monotone U := fun _ _ h => sup_le_sup_left (interior_mono (K.subset h)) V.val
  have hcU : (⋃ n, (U n : Set M)) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n + 1, Or.inr (K.subset_interior_succ n hn)⟩
  have hVU (n : ℕ) : V.val ≤ U n := le_sup_left
  let : ∀ n, SigmaCompactSpace (U n) := fun n => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (U n).isOpen)
  let F := fun n => F₀ ⟨U n, hU n⟩
  let b := fun n => b₀ ⟨U n, hU n⟩
  have hb (n) : b n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
      (fun x : U n => k c (x : M)) := (hb₀ ⟨U n, hU n⟩).1
  let R := (exists_unique_native_vector_open_L2_restriction q V.val).choose
  let E₂ := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
  let Mult := fun n => (exists_unique_native_source_open_extension q (U n)
    Z.val Z.property.1 Z.property.2).choose_spec.1.2.choose
  obtain ⟨v, hv, hvlim⟩ := hseq U hU hmU hcU F b hb
  have hy (n : ℕ) := hUniform (U n) (hVU n) (hU n) (F n)
    Z.val Z.property.1 Z.property.2 (b n) (hb n)
  let s : ℕ → timeL2 (TensorH1Compl qV 1 0) T := fun n => (hy n).choose
  have hsSpec (n : ℕ) := (hy n).choose_spec
  let j := TensorH1ComplToTensorL2 qV 1 0
  let J := j.compLpL 2 (timeMeasure T)
  let P := vectorL2Mul qV (fun x : V.val => χ x)
    (hχ.comp contMDiff_subtype_val) A hA (fun x => ha x)
  have hJs (n : ℕ) : J (s n) = Btime (v n) := by
    apply Lp.ext
    filter_upwards [j.coeFn_compLpL (s n), (hsSpec n).1, hv n, hBtime (v n)]
      with r hr hs hv hb
    exact hr.trans (hs.trans ((congrArg P hv).symm.trans hb.symm))
  have hslim : Tendsto (fun n => J (s n)) atTop (𝓝 (Btime W)) :=
    (Btime.continuous.tendsto W |>.comp hvlim).congr'
      (Eventually.of_forall fun n => (hJs n).symm)
  have hu : Btime W =ᵐ[timeMeasure T] fun r => P (hc.choose V Z (pt r)) :=
    (hBtime W).trans (hW.mono fun r hr => congrArg P hr)
  obtain ⟨Y, ι, hι, hYae, hYnorm, huniq, hweak⟩ :=
    density_weak_subsequence qV T M₀ hM₀ s (Btime W)
      (fun r => P (hc.choose V Z (pt r))) hu (fun n => (hsSpec n).2) hslim
  refine ⟨Y, ⟨hYae, hYnorm, ?_⟩, fun Y' hY' => huniq Y' hY'.1⟩
  intro X hnear z jz t
  have hpass := slab_flux_weak_limit (solutionOnRestrictOpen S V.val)
    (isSolutionOn_restrictOpen S hS V.val) hT hKD FV
    (fun n => s (ι n)) Y hweak z t
  refine ⟨hpass.1, ?_⟩
  let obs := fun n => R (E₂ n ((F n).vectorL2 (Mult n (b n)) t))
  let flux := fun a : timeL2 (TensorH1Compl qV 1 0) T =>
    ∫ r in (0 : ℝ)..t, vectorMetricFamilyFlux qV g
      FV.metricBound FV.connectionBound FV.ricciBound (pr r) (a r) z
  have heq (n : ℕ) : vectorL2FamilyMass qV g FV.metricBound (pr t) (obs n) jz =
      ⟪u, jz⟫_ℝ + flux (s n) := by
    have hh := localized_slab_integral S hT (hVU n) (F n) FV
      χ hχ A Bχ hA hBχ ha hgrad hsupp (Mult n (b n)) (s n) (hsSpec n).1 X hnear t
    have hi : R (E₂ n (Mult n (b n))) = u :=
      original_source_restriction q (k c) (hVU n) Z.val Z.property.1 Z.property.2
        (b n) bV (hb n) hbV
    exact hh.2.trans (congrArg (fun a => ⟪a, jz⟫_ℝ + flux (s n)) hi)
  have hobs : Tendsto obs atTop (𝓝 (hc.choose V Z t)) :=
    hc.choose_spec.1 V Z U hU hmU hcU F b hb t
  have hmass : Continuous (fun a : TensorL2 1 0 qV =>
      vectorL2FamilyMass qV g FV.metricBound (pr t) a jz) := by fun_prop
  have hl := hmass.tendsto _ |>.comp (hobs.comp hι.tendsto_atTop)
  have hr : Tendsto (fun n => ⟪u, jz⟫_ℝ + flux (s (ι n))) atTop
      (𝓝 (⟪u, jz⟫_ℝ + flux Y)) := tendsto_const_nhds.add hpass.2.2
  exact tendsto_nhds_unique hl (hr.congr'
    (Eventually.of_forall fun n => (heq (ι n)).symm))

end DifferentialGeometry.PDE.RicciFlow
end
