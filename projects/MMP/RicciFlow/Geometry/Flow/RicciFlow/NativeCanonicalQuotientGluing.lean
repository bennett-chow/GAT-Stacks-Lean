/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalQuotientAction
import RicciFlow.Analysis.Sobolev.VectorWeightedEnergyLocalCongruence

/-! # Actual cross-cutoff agreement of canonical local quotient fields -/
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

/-- Actual canonical quotient descriptions agree after cross localization in native H1. -/
def nativeCanonicalQuotientGluingContract
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let pt := projIcc 0 T hT.le
  ∀ (V₁ V₂ : O) (χ ψ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (_hcχ : HasCompactSupport χ) (_hcψ : HasCompactSupport ψ)
    (_hsχ : tsupport χ ⊆ (V₁.val : Set M)) (_hsψ : tsupport ψ ⊆ (V₂.val : Set M)),
    ∃ Aχ Bχ : ℝ, ∃ hAχ : 0 ≤ Aχ, ∃ hBχ : 0 ≤ Bχ,
      ∃ haχ : ∀ x, |χ x| ≤ Aχ,
      ∃ hbχ : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ Bχ,
      ∃ Aψ Bψ : ℝ, ∃ hAψ : 0 ≤ Aψ, ∃ hBψ : 0 ≤ Bψ,
      ∃ haψ : ∀ x, |ψ x| ≤ Aψ,
      ∃ hbψ : ∀ x, Real.sqrt (q.inner x (gradFun q ψ x) (gradFun q ψ x)) ≤ Bψ,
      let Wχ := vectorH1Mul q χ hχ Aχ Bχ hAχ hBχ haχ hbχ
      let Wψ := vectorH1Mul q ψ hψ Aψ Bψ hAψ hBψ haψ hbψ
      let q₁ := q.restrictOpen V₁.val
      let q₂ := q.restrictOpen V₂.val
      let E₁ := vectorOpenH1Isometry q V₁.val
      let E₂ := vectorOpenH1Isometry q V₂.val
      let f₁ := fun (t : Icc (0 : ℝ) T) (x : V₁.val) => χ x / k (c - t) x
      let f₂ := fun (t : Icc (0 : ℝ) T) (x : V₂.val) => ψ x / k (c - t) x
      ∀ (Z : Test) (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
        (hf₁ : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (f₁ t))
        (hf₂ : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (f₂ t))
        (ha₁ : ∀ t x, |f₁ t x| ≤ A₁) (ha₂ : ∀ t x, |f₂ t x| ≤ A₂)
        (Y₁ : timeL2 (TensorH1Compl q₁ 1 0) T)
        (Y₂ : timeL2 (TensorH1Compl q₂ 1 0) T),
        ((fun r => TensorH1ComplToTensorL2 q₁ 1 0 (Y₁ r)) =ᵐ[timeMeasure T]
          fun r => vectorL2Mul q₁ (f₁ (pt r)) (hf₁ (pt r)) A₁ hA₁ (ha₁ (pt r))
            (hc.choose V₁ Z (pt r))) →
        ((fun r => TensorH1ComplToTensorL2 q₂ 1 0 (Y₂ r)) =ᵐ[timeMeasure T]
          fun r => vectorL2Mul q₂ (f₂ (pt r)) (hf₂ (pt r)) A₂ hA₂ (ha₂ (pt r))
            (hc.choose V₂ Z (pt r))) →
        (fun r => Wψ (E₁ (Y₁ r))) =ᵐ[timeMeasure T] fun r => Wχ (E₂ (Y₂ r))

private lemma compact_weight_bounds (q : SmoothRiemannianMetric I M)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hcχ : HasCompactSupport χ) :
    ∃ A B : ℝ, ∃ _hA : 0 ≤ A, ∃ _hB : 0 ≤ B,
      (∀ x, |χ x| ≤ A) ∧
      ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ B := by
  obtain ⟨A, B, hA, hB, _hs, ha, hb, _hW⟩ :=
    exists_vectorH1Weight_continuous q isOpen_univ
      (hχ.comp contMDiff_snd).contMDiffOn hcχ
      (fun _ _ => subset_rfl) (a := (0 : ℝ)) (b := 0) (fun _ _ => mem_univ _)
  exact ⟨A, B, hA, hB, ha ⟨0, le_rfl, le_rfl⟩, hb ⟨0, le_rfl, le_rfl⟩⟩

open private core_in_range from RicciFlow.Analysis.Integration.L2.VectorOpenL2Support in
open private l2_weight_restrict from RicciFlow.Analysis.Sobolev.VectorLocalL2WeightTime in
private lemma supported_multiplier_extension (q : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |f x| ≤ A)
    (hs : tsupport f ⊆ (U : Set M)) :
    let E := (exists_unique_native_vector_open_extension q U).choose
    let R := (exists_unique_native_vector_open_L2_restriction q U).choose
    let P := vectorL2Mul q f hf A hA ha
    let PU := vectorL2Mul (q.restrictOpen U) (fun x : U => f x)
      (hf.comp contMDiff_subtype_val) A hA (fun x => ha x)
    ∀ a : TensorL2 1 0 q, E (PU (R a)) = P a := by
  intro E R P PU
  have hE := (exists_unique_native_vector_open_extension q U).choose_spec.1.1
  have hrange (a : TensorL2 1 0 q) : P a ∈ Set.range E := by
    refine (denseRange_compactTangentTensorL2 q).induction_on a
      (E.isometry.isClosedEmbedding.isClosed_range.preimage P.continuous) ?_
    intro X
    change vectorL2Mul q f hf A hA ha (compactTangentTensorEquiv q X) ∈ Set.range E
    rw [vectorL2Mul_core]
    apply core_in_range q U E hE
    exact (tsupport_smul_subset_left f (fun x => X.val x)).trans hs
  have hR := (exists_unique_native_vector_open_L2_restriction q U).choose_spec.1.2.2.2.1
  intro a
  have hp : R (P a) = PU (R a) := l2_weight_restrict q U f hf A hA ha a
  obtain ⟨b, hb⟩ := hrange a
  calc
    E (PU (R a)) = E (R (P a)) := congrArg E hp.symm
    _ = E (R (E b)) := congrArg (fun z => E (R z)) hb.symm
    _ = E b := congrArg E (hR b)
    _ = P a := hb

omit [I.Boundaryless] in
private lemma cross_multipliers (q : SmoothRiemannianMetric I M)
    (f₁ f₂ χ ψ : M → ℝ)
    (hf₁ : ContMDiff I 𝓘(ℝ) ∞ f₁) (hf₂ : ContMDiff I 𝓘(ℝ) ∞ f₂)
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (A₁ A₂ Aχ Aψ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hAχ : 0 ≤ Aχ) (hAψ : 0 ≤ Aψ)
    (ha₁ : ∀ x, |f₁ x| ≤ A₁) (ha₂ : ∀ x, |f₂ x| ≤ A₂)
    (haχ : ∀ x, |χ x| ≤ Aχ) (haψ : ∀ x, |ψ x| ≤ Aψ)
    (he : ∀ x, ψ x * f₁ x = χ x * f₂ x) (a : TensorL2 1 0 q) :
    vectorL2Mul q ψ hψ Aψ hAψ haψ (vectorL2Mul q f₁ hf₁ A₁ hA₁ ha₁ a) =
      vectorL2Mul q χ hχ Aχ hAχ haχ (vectorL2Mul q f₂ hf₂ A₂ hA₂ ha₂ a) := by
  refine (denseRange_compactTangentTensorL2 q).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  simp only [vectorL2Mul_core]
  congr 1
  apply congrArg (compactTangentTensorEquiv q)
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  change ψ x • (f₁ x • X.val x) = χ x • (f₂ x • X.val x)
  rw [smul_smul, smul_smul, he]

set_option maxHeartbeats 4800000 in
-- Elaborate one original solver family in both canonical local convergence statements.
private theorem canonical_cross_values
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT)
    (V₁ V₂ : TopologicalSpace.Opens M) [SigmaCompactSpace V₁] [SigmaCompactSpace V₂]
    (hV₁ : IsCompact (closure (V₁ : Set M))) (hV₂ : IsCompact (closure (V₂ : Set M)))
    (χ ψ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hsχ : tsupport χ ⊆ (V₁ : Set M)) (hsψ : tsupport ψ ⊆ (V₂ : Set M))
    (Aχ Aψ : ℝ) (hAχ : 0 ≤ Aχ) (hAψ : 0 ≤ Aψ)
    (haχ : ∀ x, |χ x| ≤ Aχ) (haψ : ∀ x, |ψ x| ≤ Aψ)
    (Z : ∀ x : M, TangentSpace I x)
    (hZ : @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)))
    (hunit : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c),
      (S.family.metric c).inner x (Z x) (Z x) ≤ 1)
    (t : Icc (0 : ℝ) T) (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hf₁ : ContMDiff I 𝓘(ℝ) ∞ (fun x : V₁ => χ x / k (c - t) x))
    (hf₂ : ContMDiff I 𝓘(ℝ) ∞ (fun x : V₂ => ψ x / k (c - t) x))
    (ha₁ : ∀ x : V₁, |χ x / k (c - t) x| ≤ A₁)
    (ha₂ : ∀ x : V₂, |ψ x / k (c - t) x| ≤ A₂) :
    let q := S.family.metric c
    let E₁ := (exists_unique_native_vector_open_extension q V₁).choose
    let E₂ := (exists_unique_native_vector_open_extension q V₂).choose
    let P₁ := vectorL2Mul (q.restrictOpen V₁)
      (fun x : V₁ => χ x / k (c - t) x) hf₁ A₁ hA₁ ha₁
    let P₂ := vectorL2Mul (q.restrictOpen V₂)
      (fun x : V₂ => ψ x / k (c - t) x) hf₂ A₂ hA₂ ha₂
    vectorL2Mul q ψ hψ Aψ hAψ haψ (E₁ (P₁ (hc.choose ⟨V₁, hV₁⟩ ⟨Z, hZ, hunit⟩ t))) =
      vectorL2Mul q χ hχ Aχ hAχ haχ (E₂ (P₂ (hc.choose ⟨V₂, hV₂⟩ ⟨Z, hZ, hunit⟩ t))) := by
  classical
  intro q E₁ E₂ P₁ P₂
  let R₁ := (exists_unique_native_vector_open_L2_restriction q V₁).choose
  let R₂ := (exists_unique_native_vector_open_L2_restriction q V₂).choose
  let Cχ := vectorL2Mul q χ hχ Aχ hAχ haχ
  let Cψ := vectorL2Mul q ψ hψ Aψ hAψ haψ
  let f₁ := fun x : M => χ x / k (c - t) x
  let f₂ := fun x : M => ψ x / k (c - t) x
  have ht : c - t ∈ D.regular :=
    hKD ⟨sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
  have hg₁ : ContMDiff I 𝓘(ℝ) ∞ f₁ :=
    hχ.div₀ (k (c - t)).contMDiff (fun x => (hpos (c - t) ht x).ne')
  have hg₂ : ContMDiff I 𝓘(ℝ) ∞ f₂ :=
    hψ.div₀ (k (c - t)).contMDiff (fun x => (hpos (c - t) ht x).ne')
  have hs₁ : tsupport f₁ ⊆ (V₁ : Set M) := by
    dsimp only [f₁]
    simp only [div_eq_mul_inv]
    exact tsupport_mul_subset_left.trans hsχ
  have hs₂ : tsupport f₂ ⊆ (V₂ : Set M) := by
    dsimp only [f₂]
    simp only [div_eq_mul_inv]
    exact tsupport_mul_subset_left.trans hsψ
  have hb₁ (x : M) : |f₁ x| ≤ A₁ := by
    by_cases hx : x ∈ V₁
    · exact ha₁ ⟨x, hx⟩
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs₁ h)), abs_zero]
      exact hA₁
  have hb₂ (x : M) : |f₂ x| ≤ A₂ := by
    by_cases hx : x ∈ V₂
    · exact ha₂ ⟨x, hx⟩
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs₂ h)), abs_zero]
      exact hA₂
  have he (v : TensorL2 1 0 q) : Cψ (E₁ (P₁ (R₁ v))) = Cχ (E₂ (P₂ (R₂ v))) := by
    have h₁ := supported_multiplier_extension q V₁ f₁ hg₁ A₁ hA₁ hb₁ hs₁ v
    have h₂ := supported_multiplier_extension q V₂ f₂ hg₂ A₂ hA₂ hb₂ hs₂ v
    exact (congrArg Cψ h₁).trans ((cross_multipliers q f₁ f₂ χ ψ hg₁ hg₂ hχ hψ
      A₁ A₂ Aχ Aψ hA₁ hA₂ hAχ hAψ hb₁ hb₂ haχ haψ (fun x => by
        dsimp only [f₁, f₂]
        ring) v).trans (congrArg Cχ h₂).symm)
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
  obtain ⟨F₀, b₀, hb₀, _hcmp⟩ := exists_native_coherent_row_family S hS k hk hpos hheat hT hKD
  let F := fun n => F₀ ⟨U n, hU n⟩
  let b := fun n => b₀ ⟨U n, hU n⟩
  have hb (n) : b n =ᵐ[riemannianVolumeMeasure I (U n) (q.restrictOpen (U n))]
      (fun x : U n => k c (x : M)) := (hb₀ ⟨U n, hU n⟩).1
  let L := fun n => (exists_unique_native_vector_open_extension q (U n)).choose
  let Mult := fun n => (exists_unique_native_source_open_extension q (U n)
    Z hZ hunit).choose_spec.1.2.choose
  let v := fun n => L n ((F n).vectorL2 (Mult n (b n)) t)
  have h₁ : Tendsto (fun n => R₁ (v n)) atTop
      (𝓝 (hc.choose ⟨V₁, hV₁⟩ ⟨Z, hZ, hunit⟩ t)) :=
    hc.choose_spec.1 ⟨V₁, hV₁⟩ ⟨Z, hZ, hunit⟩ U hU hmU hcU F b hb t
  have h₂ : Tendsto (fun n => R₂ (v n)) atTop
      (𝓝 (hc.choose ⟨V₂, hV₂⟩ ⟨Z, hZ, hunit⟩ t)) :=
    hc.choose_spec.1 ⟨V₂, hV₂⟩ ⟨Z, hZ, hunit⟩ U hU hmU hcU F b hb t
  have hl₁ := ((Cψ.continuous.comp (E₁.continuous.comp P₁.continuous)).tendsto _).comp h₁
  have hl₂ := ((Cχ.continuous.comp (E₂.continuous.comp P₂.continuous)).tendsto _).comp h₂
  exact tendsto_nhds_unique hl₁
    (hl₂.congr' (Eventually.of_forall fun n => (he (v n)).symm))

private lemma time_cross_h1 (q : SmoothRiemannianMetric I M)
    (V₁ V₂ : TopologicalSpace.Opens M) [SigmaCompactSpace V₁] [SigmaCompactSpace V₂]
    (χ ψ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (Aχ Bχ Aψ Bψ : ℝ) (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ)
    (hAψ : 0 ≤ Aψ) (hBψ : 0 ≤ Bψ)
    (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt (q.inner x (gradFun q χ x) (gradFun q χ x)) ≤ Bχ)
    (haψ : ∀ x, |ψ x| ≤ Aψ)
    (hbψ : ∀ x, Real.sqrt (q.inner x (gradFun q ψ x) (gradFun q ψ x)) ≤ Bψ)
    (T : ℝ) (w₁ : ℝ → TensorL2 1 0 (q.restrictOpen V₁))
    (w₂ : ℝ → TensorL2 1 0 (q.restrictOpen V₂))
    (Y₁ : timeL2 (TensorH1Compl (q.restrictOpen V₁) 1 0) T)
    (Y₂ : timeL2 (TensorH1Compl (q.restrictOpen V₂) 1 0) T)
    (hY₁ : (fun r => TensorH1ComplToTensorL2 (q.restrictOpen V₁) 1 0 (Y₁ r))
      =ᵐ[timeMeasure T] w₁)
    (hY₂ : (fun r => TensorH1ComplToTensorL2 (q.restrictOpen V₂) 1 0 (Y₂ r))
      =ᵐ[timeMeasure T] w₂)
    (he : ∀ r, vectorL2Mul q ψ hψ Aψ hAψ haψ
        ((exists_unique_native_vector_open_extension q V₁).choose (w₁ r)) =
      vectorL2Mul q χ hχ Aχ hAχ haχ
        ((exists_unique_native_vector_open_extension q V₂).choose (w₂ r))) :
    (fun r => vectorH1Mul q ψ hψ Aψ Bψ hAψ hBψ haψ hbψ
      (vectorOpenH1Isometry q V₁ (Y₁ r))) =ᵐ[timeMeasure T]
    fun r => vectorH1Mul q χ hχ Aχ Bχ hAχ hBχ haχ hbχ
      (vectorOpenH1Isometry q V₂ (Y₂ r)) := by
  let q₁ := q.restrictOpen V₁
  let q₂ := q.restrictOpen V₂
  let E₁ := vectorOpenH1Isometry q V₁
  let E₂ := vectorOpenH1Isometry q V₂
  let Wχ := vectorH1Mul q χ hχ Aχ Bχ hAχ hBχ haχ hbχ
  let Wψ := vectorH1Mul q ψ hψ Aψ Bψ hAψ hBψ haψ hbψ
  let L₁ := (exists_unique_native_vector_open_extension q V₁).choose
  let L₂ := (exists_unique_native_vector_open_extension q V₂).choose
  have hE₁ := ((exists_unique_native_vector_open_H1_extension q V₁).choose_spec.1.2
    L₁ (exists_unique_native_vector_open_extension q V₁).choose_spec.1.1).1
  have hE₂ := ((exists_unique_native_vector_open_H1_extension q V₂).choose_spec.1.2
    L₂ (exists_unique_native_vector_open_extension q V₂).choose_spec.1.1).1
  let j := TensorH1ComplToTensorL2 q 1 0
  let Cχ := vectorL2Mul q χ hχ Aχ hAχ haχ
  let Cψ := vectorL2Mul q ψ hψ Aψ hAψ haψ
  have hχL (a : TensorH1Compl q 1 0) : j (Wχ a) = Cχ (j a) :=
    DFunLike.congr_fun (vectorH1Mul_toL2 q χ hχ Aχ Bχ hAχ hBχ haχ hbχ) a
  have hψL (a : TensorH1Compl q 1 0) : j (Wψ a) = Cψ (j a) :=
    DFunLike.congr_fun (vectorH1Mul_toL2 q ψ hψ Aψ Bψ hAψ hBψ haψ hbψ) a
  filter_upwards [hY₁, hY₂] with r hr₁ hr₂
  apply vectorH1ToTensorL2_injective q
  calc
    j (Wψ (E₁ (Y₁ r))) = Cψ (j (E₁ (Y₁ r))) := hψL _
    _ = Cψ (L₁ (TensorH1ComplToTensorL2 q₁ 1 0 (Y₁ r))) := congrArg Cψ (hE₁ _)
    _ = Cψ (L₁ (w₁ r)) := congrArg (fun z => Cψ (L₁ z)) hr₁
    _ = Cχ (L₂ (w₂ r)) := he r
    _ = Cχ (L₂ (TensorH1ComplToTensorL2 q₂ 1 0 (Y₂ r))) :=
      congrArg (fun z => Cχ (L₂ z)) hr₂.symm
    _ = Cχ (j (E₂ (Y₂ r))) := congrArg Cχ (hE₂ _).symm
    _ = j (Wχ (E₂ (Y₂ r))) := (hχL _).symm

set_option maxHeartbeats 4800000 in
-- Instantiate the canonical density witness in the native H1 gluing identities.
/-- Local quotient fields of the same canonical density agree after cross localization. -/
theorem native_canonical_quotient_gluing
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun r => k r x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT) :
    nativeCanonicalQuotientGluingContract (c := c) S k hT hc := by
  unfold nativeCanonicalQuotientGluingContract
  intro q O _σO Test pt V₁ V₂ χ ψ hχ hψ hcχ hcψ hsχ hsψ
  obtain ⟨Aχ, Bχ, hAχ, hBχ, haχ, hbχ⟩ := compact_weight_bounds q χ hχ hcχ
  obtain ⟨Aψ, Bψ, hAψ, hBψ, haψ, hbψ⟩ := compact_weight_bounds q ψ hψ hcψ
  refine ⟨Aχ, Bχ, hAχ, hBχ, haχ, hbχ, Aψ, Bψ, hAψ, hBψ, haψ, hbψ, ?_⟩
  intro Wχ Wψ q₁ q₂ E₁ E₂ f₁ f₂ Z A₁ A₂ hA₁ hA₂ hf₁ hf₂ ha₁ ha₂ Y₁ Y₂ hY₁ hY₂
  exact time_cross_h1 q V₁.val V₂.val χ ψ hχ hψ
    Aχ Bχ Aψ Bψ hAχ hBχ hAψ hBψ haχ hbχ haψ hbψ T
    (fun r => vectorL2Mul q₁ (f₁ (pt r)) (hf₁ (pt r)) A₁ hA₁ (ha₁ (pt r))
      (hc.choose V₁ Z (pt r)))
    (fun r => vectorL2Mul q₂ (f₂ (pt r)) (hf₂ (pt r)) A₂ hA₂ (ha₂ (pt r))
      (hc.choose V₂ Z (pt r))) Y₁ Y₂ hY₁ hY₂ fun r =>
    canonical_cross_values S hS k hk hpos hheat hT hKD hc
      V₁.val V₂.val V₁.property V₂.property χ ψ hχ hψ hsχ hsψ
      Aχ Aψ hAχ hAψ haχ haψ Z.val Z.property.1 Z.property.2 (pt r)
      A₁ A₂ hA₁ hA₂ (hf₁ (pt r)) (hf₂ (pt r)) (ha₁ (pt r)) (ha₂ (pt r))

end DifferentialGeometry.PDE.RicciFlow
end
