import IndexTheory.Index.CoulombCutoffSplit
import IndexTheory.Index.ThirdOrderCommutator
import IndexTheory.Index.ActualCoulombOriginalCharts4
import IndexTheory.Index.ThirdMatrixProduct
import Mathlib.Tactic.Linter

/-!
# P7c: the fourth chart jets of a spin-frame piece

For a chart `a`, a spin-frame point `b`, and cutoffs `ρ`, `η` supported in both with `η = 1` on
`tsupport ρ`, every fourth ordered chart derivative of the spin-frame chart vector `v` of `ρ α` is
bounded by
* the third derivatives (same inner word) of the chart pullback of `ρ δα`,
* the third derivatives of the chart coordinates of `ρ d⁺α` in the `(complexCore C)`
  trivialization at `b`, and
* the ordered jets through order three of `v` and of the chart vector of `η α`,

with one constant per word (`exists_fourth_jet_bound`).

Proof: `∂^{(u,r)} v = ∂_r` of the chart vector of the jet lift `β` of `∂^u v` (P1). Codex's
arbitrary-chart H1 Coulomb estimate bounds that by `physicalSize β`, which P7a bounds by the
chart operator `P` applied to `∂^u v`. The third-order commutator (P2) moves `∂^u` past `P`, and
`P v` is the pulled-back fixed-frame Coulomb value of `ρ α`, which splits (P7b) into the `δ` part,
the `d⁺` part and the symbol of `dρ` applied to the chart vector of `η α`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombFourthJet
open ActualCoulombCoefficientRegularity4 ActualCoulombChartFormula4 ActualCoulombZeroChart4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4 Spin4.ChartCoefficients4
  CoulombCutoffSupport4 CoulombPrincipalSymbol4 FirstOrderGraphMollification
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent MeasureTheory
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4 Spin4.WeakLocalization4
open CovectorChartZeroExtension4 HermitianSectionChartL2 DifferentialGeometry.Analysis.Sobolev.Chart
open CovectorCoordinateNorm4 SmoothRealCodifferential4 SmoothDPlus4 HermitianSectionL2
open CovectorOriginalChartJets4 OrderedWordNorm ThirdOrderCommutator
open RealJetLift CoulombLocalOperator CoulombCutoffSplit ActualCoulombFinitePartition4
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

section Euclidean
variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Ordered partials are additive on smooth functions. -/
theorem orderedPartial_add : ∀ (j : ℕ) (β : Fin j → Fin n) {f h : E → V},
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
      orderedPartial j β (fun x => f x + h x) =
        fun x => orderedPartial j β f x + orderedPartial j β h x := by
  intro j
  induction j with
  | zero => intro β f h _ _; rfl
  | succ j ih =>
    intro β f h hf hh
    have hd : (fun x => fderiv ℝ (fun y => f y + h y) x (EuclideanSpace.single (β 0) 1)) =
        fun x => fderiv ℝ f x (EuclideanSpace.single (β 0) 1) +
          fderiv ℝ h x (EuclideanSpace.single (β 0) 1) := by
      funext x
      rw [fderiv_fun_add (hf.differentiable (by simp) x) (hh.differentiable (by simp) x)]
      rfl
    change orderedPartial j _ (fun x => fderiv ℝ (fun y => f y + h y) x _) = _
    rw [hd]
    exact ih _ ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      ((hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

/-- Ordered partials commute with a fixed continuous linear map. -/
theorem orderedPartial_clm (L : V →L[ℝ] W) : ∀ (j : ℕ) (β : Fin j → Fin n) {f : E → V},
    ContDiff ℝ ∞ f →
      orderedPartial j β (fun x => L (f x)) = fun x => L (orderedPartial j β f x) := by
  intro j
  induction j with
  | zero => intro β f _; rfl
  | succ j ih =>
    intro β f hf
    have hd : (fun x => fderiv ℝ (fun y => L (f y)) x (EuclideanSpace.single (β 0) 1)) =
        fun x => L (fderiv ℝ f x (EuclideanSpace.single (β 0) 1)) := by
      funext x
      change fderiv ℝ (⇑L ∘ f) x _ = _
      rw [(L.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)).fderiv]
      rfl
    change orderedPartial j _ (fun x => fderiv ℝ (fun y => L (f y)) x _) = _
    rw [hd]
    exact ih _ ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

/-- Each ordered partial of order at most `k` is bounded by the ordered jet norm of order `k`. -/
theorem eLpNorm_orderedPartial_le_orderedJetNorm (u : E → V) {j k : ℕ} (hj : j ≤ k)
    (β : Fin j → Fin n) :
    eLpNorm (orderedPartial j β u) 2 volume ≤ orderedJetNorm k u := by
  unfold orderedJetNorm
  calc eLpNorm (orderedPartial j β u) 2 volume
      ≤ ∑ γ : Fin j → Fin n, eLpNorm (orderedPartial j γ u) 2 volume :=
        Finset.single_le_sum (f := fun γ => eLpNorm (orderedPartial j γ u) 2 volume)
          (fun _ _ => bot_le) (Finset.mem_univ β)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ γ : Fin i → Fin n,
          eLpNorm (orderedPartial i γ u) 2 volume) (fun _ _ => bot_le)
          (Finset.mem_range.mpr (by omega))

/-- A smooth compactly supported matrix field multiplies third ordered partials into the ordered
jets through order three, with one constant per word. -/
theorem exists_third_product_jet_bound (S : E → V →L[ℝ] W) (hS : ContDiff ℝ ∞ S)
    (hSc : HasCompactSupport S) (β : Fin 3 → Fin n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : E → V, ContDiff ℝ ∞ u → HasCompactSupport u →
      (eLpNorm (orderedPartial 3 β (fun y => S y (u y))) 2 volume).toReal ≤
        K * (orderedJetNorm 3 u).toReal := by
  obtain ⟨K, hK, hb⟩ := ThirdMatrixProduct.exists_uniform_third_product_bound (μ := volume) S hS hSc
    (std (β 0)) (std (β 1)) (std (β 2))
  refine ⟨8 * K, by positivity, fun u hu huc => ?_⟩
  have hj := ThirdMatrixProduct.orderedJets_memLp (μ := volume) hu huc
    (std (β 0)) (std (β 1)) (std (β 2))
  have h := hb u hu hj
  rw [Lp.norm_toLp] at h
  simp only [Lp.norm_toLp] at h
  have hJ : ∀ i, (eLpNorm (ThirdMatrixProduct.orderedJets (std (β 0)) (std (β 1)) (std (β 2)) u i)
      2 volume).toReal ≤ (orderedJetNorm 3 u).toReal := by
    intro i
    apply ENNReal.toReal_mono (orderedJetNorm_three_ne_top hu huc)
    fin_cases i
    · exact eLpNorm_orderedPartial_le_orderedJetNorm u (j := 0) (by norm_num) ![]
    · exact eLpNorm_orderedPartial_le_orderedJetNorm u (j := 1) (by norm_num) ![β 0]
    · exact eLpNorm_orderedPartial_le_orderedJetNorm u (j := 1) (by norm_num) ![β 1]
    · exact eLpNorm_orderedPartial_le_orderedJetNorm u (j := 1) (by norm_num) ![β 2]
    · exact eLpNorm_orderedPartial_le_orderedJetNorm u (j := 2) (by norm_num) ![β 0, β 1]
    · exact eLpNorm_orderedPartial_le_orderedJetNorm u (j := 2) (by norm_num) ![β 0, β 2]
    · exact eLpNorm_orderedPartial_le_orderedJetNorm u (j := 2) (by norm_num) ![β 1, β 2]
    · exact eLpNorm_orderedPartial_le_orderedJetNorm u (j := 3) (by norm_num) β
  have hs : ∑ i : Fin 8, (eLpNorm (ThirdMatrixProduct.orderedJets (std (β 0)) (std (β 1))
      (std (β 2)) u i) 2 volume).toReal ≤ 8 * (orderedJetNorm 3 u).toReal := by
    calc _ ≤ ∑ _i : Fin 8, (orderedJetNorm 3 u).toReal := Finset.sum_le_sum fun i _ => hJ i
      _ = _ := by simp
  calc (eLpNorm (orderedPartial 3 β (fun y => S y (u y))) 2 volume).toReal
      ≤ K * ∑ i : Fin 8, (eLpNorm (ThirdMatrixProduct.orderedJets (std (β 0)) (std (β 1))
          (std (β 2)) u i) 2 volume).toReal := h
    _ ≤ K * (8 * (orderedJetNorm 3 u).toReal) := mul_le_mul_of_nonneg_left hs hK
    _ = _ := by ring

end Euclidean

/-- Complexification of real coordinate vectors. -/
def complexify : R4 →L[ℝ] C4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun j => ((v j : ℝ) : ℂ))
      map_add' := by intro u v; ext j; simp
      map_smul' := by intro c v; ext j; simp [Complex.real_smul] }

theorem norm_complexify (v : R4) : ‖complexify v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖((v j : ℝ) : ℂ)‖ ^ 2 = ‖v j‖ ^ 2
  rw [Complex.norm_real]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The complex chart coordinates of a real form are the complexified real chart vector. -/
theorem chartCoordinates_fromRealForm {κ : Type*} {g' : SmoothRiemannianMetric I M}
    (Q : MetricCoframeCover g' κ) (a b : M) (χ : C^∞⟮I,M;ℝ⟯)
    (hb : tsupport (χ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (β : SmoothRealOneForm (I := I) (M := M)) :
    chartCoordinatesLinear I a b (χ : M → ℝ) (Q.fromRealForm β) =
      fun y => complexify (chartZeroVector Q a b χ hb β y) := by
  funext y
  have hr := chart_real_part Q a b χ hb β y
  have hi := chart_imag_part Q a b χ hb β y
  ext j
  apply Complex.ext
  · have := congrArg (fun z : R4 => z j) hr
    simpa [MetricComplexCotangent.realPart, complexify] using this
  · have := congrArg (fun z : R4 => z j) hi
    simpa [MetricComplexCotangent.imagPart, complexify] using this

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **P7c.** The fourth chart jets of a spin-frame piece, one constant per word. -/
theorem exists_fourth_jet_bound (a b : M) (ρ η : C^∞⟮I,M;ℝ⟯)
    (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
    (hρb : tsupport (ρ : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hηa : tsupport (η : M → ℝ) ⊆ (chartAt H a).source)
    (hηb : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (hone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1)
    (w : Fin 4 → Fin (Module.finrank ℝ R4)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
      (eLpNorm (orderedPartial 4 w (chartZeroVector (spinMetricCover C q hq) a b ρ hρb α))
          2 volume).toReal ≤
        D * ((eLpNorm (orderedPartial 3 (fun i => w i.castSucc)
              (pushed I a (fun x => ρ x * delta0 (spinMetricCover C q hq) α x))) 2 volume).toReal +
          (eLpNorm (orderedPartial 3 (fun i => w i.castSucc)
              (chartCoordinatesLinear I a b (ρ : M → ℝ) (dPlus C g q hm hq α))) 2 volume).toReal +
          (orderedJetNorm 3 (chartZeroVector (spinMetricCover C q hq) a b ρ hρb α)).toReal +
          (orderedJetNorm 3 (chartZeroVector (spinMetricCover C q hq) a b η hηb α)).toReal) := by
  let Qc := spinMetricCover C q hq
  let u : Fin 3 → Fin (Module.finrank ℝ R4) := fun i => w i.castSucc
  have hρη : tsupport (ρ : M → ℝ) ⊆ tsupport (η : M → ℝ) := fun x hx =>
    subset_tsupport _ (by rw [Function.mem_support, hone x hx]; exact one_ne_zero)
  obtain ⟨D₁, hD₁, h₁⟩ :=
    ActualCoulombOriginalCharts4.exists_original_chart_jet_bound C g q hm hq Qc a b η hηa hηb
  obtain ⟨P, Z, hP, hPc, hZ, hZc, hop⟩ := exists_local_operator C g q hm hq Qc a b η hηa hηb
  obtain ⟨A, hA, hphys⟩ := exists_physicalSize_le C g q hm hq Qc a b η hηa hηb P Z
    (fun α => hop η subset_rfl α)
  obtain ⟨B, hB, hcomm⟩ := exists_thirdOrder_commutator_bound P Z hP hPc hZ hZc u
  obtain ⟨hS, hSc⟩ := symbolField_regular C g q hq a b ρ η hηa hηb
  obtain ⟨K, hK, hprod⟩ := exists_third_product_jet_bound _ hS hSc u
  refine ⟨D₁ * A * ((B + 1) * (K + 1)), by positivity, ?_⟩
  intro α
  -- the pieces
  let v := chartZeroVector Qc a b ρ hρb α
  let wv := chartZeroVector Qc a b η hηb α
  obtain ⟨hv, hvc, -⟩ := chartZeroVector_regular Qc a b ρ hρa hρb α
  obtain ⟨hwv, hwvc, -⟩ := chartZeroVector_regular Qc a b η hηa hηb α
  let β := jetLift Qc a b ρ hρa hρb α 3 u
  have hrec : chartZeroVector Qc a b η hηb β = orderedPartial 3 u v :=
    chartZeroVector_jetLift Qc a b ρ hρa hρb α 3 u η hηb hone
  have hβ : η • β = β := smul_jetLift Qc a b ρ hρa hρb α 3 u η hone
  -- step 1: the outer derivative through the H1 Coulomb estimate
  have h4 : orderedPartial 4 w v =
      orderedPartial 1 (fun _ => w 3) (orderedPartial 3 u v) := rfl
  have hcβ := (chartZeroVector_regular Qc a b η hηa hηb β).1
  have hstep1 : (eLpNorm (orderedPartial 4 w v) 2 volume).toReal ≤
      D₁ * physicalSize C g q hm hq Qc β := by
    rw [h4, ← hrec]
    have hcl := orderedPartial_clm complexify 1 (fun _ => w 3) hcβ
    rw [← chartCoordinates_fromRealForm Qc a b η hηb β] at hcl
    have heq : eLpNorm (orderedPartial 1 (fun _ => w 3) (chartZeroVector Qc a b η hηb β)) 2 volume =
        eLpNorm (orderedPartial 1 (fun _ => w 3)
          (chartCoordinatesLinear I a b (η : M → ℝ) (Qc.fromRealForm β))) 2 volume := by
      rw [hcl]
      have hc1 := (contDiff_orderedPartial 1 (fun _ => w 3) hcβ).continuous
      exact eLpNorm_congr_norm_ae hc1.aestronglyMeasurable
        (complexify.continuous.comp hc1).aestronglyMeasurable
        (Eventually.of_forall fun y => (norm_complexify _).symm)
    have hle := (eLpNorm_orderedPartial_le_orderedJetNorm
      (chartCoordinatesLinear I a b (η : M → ℝ) (Qc.fromRealForm β)) (j := 1) (k := 1) le_rfl
      (fun _ => w 3)).trans (h₁ β)
    rw [← heq] at hle
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD₁.le,
      ENNReal.toReal_ofReal (physicalSize_nonneg C g q hm hq Qc β)] at ht
  -- step 2: the physical size through the chart operator
  have hstep2 := hphys β hβ
  rw [hrec] at hstep2
  -- step 3: the commutator
  have hstep3 := hcomm v hv hvc
  have hlow := toReal_orderedPartial_le_jet hv hvc 3 le_rfl u
  -- step 4: the operator applied to v is the split Coulomb value of ρ α
  have hPv : firstOrder P Z std v =
      fun y => (pushed I a (fun x => ρ x * delta0 Qc α x) y,
          chartCoordinatesLinear I a b (ρ : M → ℝ) (dPlus C g q hm hq α) y) +
        symbolCLM (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y) (wv y) :=
    (hop ρ hρη α).symm.trans (pushed_fixedValue_cutoff C g q hm hq Qc a b ρ η hρb hηb hone α)
  let f₁ : EuStd → ℝ := pushed I a (fun x => ρ x * delta0 Qc α x)
  let f₂ : EuStd → C6 := chartCoordinatesLinear I a b (ρ : M → ℝ) (dPlus C g q hm hq α)
  have hf₁ : ContDiff ℝ ∞ f₁ :=
    contDiff_pushed I a (isClosed_tsupport _).isCompact hρa tsupport_mul_subset_left
      (ρ.contMDiff.mul (delta0_contMDiff Qc α))
  have hf₂ : ContDiff ℝ ∞ f₂ :=
    chartCoordinates_contDiff I a b ρ.contMDiff hρa hρb (dPlus C g q hm hq α)
  have hSw : ContDiff ℝ ∞ (fun y => symbolCLM
      (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y) (wv y)) :=
    hS.clm_apply hwv
  have hsplit : firstOrder P Z std v = fun y =>
      ((ContinuousLinearMap.inl ℝ ℝ C6 (f₁ y) + ContinuousLinearMap.inr ℝ ℝ C6 (f₂ y)) +
        symbolCLM (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y) (wv y)) := by
    rw [hPv]
    funext y
    congr 1
    ext <;> simp [f₁, f₂]
  have hd : orderedPartial 3 u (firstOrder P Z std v) = fun y =>
      ((ContinuousLinearMap.inl ℝ ℝ C6 (orderedPartial 3 u f₁ y) +
        ContinuousLinearMap.inr ℝ ℝ C6 (orderedPartial 3 u f₂ y)) +
        orderedPartial 3 u (fun y => symbolCLM
          (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y) (wv y)) y) := by
    have hc1 : ContDiff ℝ ∞ (fun y => ContinuousLinearMap.inl ℝ ℝ C6 (f₁ y)) :=
      (ContinuousLinearMap.inl ℝ ℝ C6).contDiff.comp hf₁
    have hc2 : ContDiff ℝ ∞ (fun y => ContinuousLinearMap.inr ℝ ℝ C6 (f₂ y)) :=
      (ContinuousLinearMap.inr ℝ ℝ C6).contDiff.comp hf₂
    have hc12 : ContDiff ℝ ∞ (fun y => ContinuousLinearMap.inl ℝ ℝ C6 (f₁ y) +
        ContinuousLinearMap.inr ℝ ℝ C6 (f₂ y)) := hc1.add hc2
    rw [hsplit, orderedPartial_add 3 u hc12 hSw, orderedPartial_add 3 u hc1 hc2,
      orderedPartial_clm (ContinuousLinearMap.inl ℝ ℝ C6) 3 u hf₁,
      orderedPartial_clm (ContinuousLinearMap.inr ℝ ℝ C6) 3 u hf₂]
  have hm₁ := memLp_orderedPartial 3 u hf₁
    (pushed_hasCompactSupport I a (isClosed_tsupport _).isCompact hρa tsupport_mul_subset_left)
  have hm₂ := memLp_orderedPartial 3 u hf₂
    (chartCoordinates_hasCompactSupport I a b hρa (dPlus C g q hm hq α))
  have hm₃c : HasCompactSupport (fun y => symbolCLM
      (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y) (wv y)) := by
    apply hwvc.mono
    intro y hy h0
    apply hy
    change symbolCLM (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y)
      (chartZeroVector Qc a b η hηb α y) = 0
    rw [h0]
    exact map_zero _
  have hm₃ := memLp_orderedPartial 3 u hSw hm₃c
  have hstep4 : (eLpNorm (orderedPartial 3 u (firstOrder P Z std v)) 2 volume).toReal ≤
      (eLpNorm (orderedPartial 3 u f₁) 2 volume).toReal +
        (eLpNorm (orderedPartial 3 u f₂) 2 volume).toReal +
        (eLpNorm (orderedPartial 3 u (fun y => symbolCLM
          (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y) (wv y))) 2 volume).toReal := by
    rw [hd]
    have ha₁ : MemLp (fun y => ContinuousLinearMap.inl ℝ ℝ C6 (orderedPartial 3 u f₁ y)) 2 volume :=
      (ContinuousLinearMap.inl ℝ ℝ C6).comp_memLp' hm₁
    have ha₂ : MemLp (fun y => ContinuousLinearMap.inr ℝ ℝ C6 (orderedPartial 3 u f₂ y)) 2 volume :=
      (ContinuousLinearMap.inr ℝ ℝ C6).comp_memLp' hm₂
    have hi₁ : eLpNorm (fun y => ContinuousLinearMap.inl ℝ ℝ C6 (orderedPartial 3 u f₁ y)) 2 volume =
        eLpNorm (orderedPartial 3 u f₁) 2 volume :=
      eLpNorm_congr_norm_ae ha₁.aestronglyMeasurable hm₁.aestronglyMeasurable
        (Eventually.of_forall fun y => by simp [Prod.norm_def])
    have hi₂ : eLpNorm (fun y => ContinuousLinearMap.inr ℝ ℝ C6 (orderedPartial 3 u f₂ y)) 2 volume =
        eLpNorm (orderedPartial 3 u f₂) 2 volume :=
      eLpNorm_congr_norm_ae ha₂.aestronglyMeasurable hm₂.aestronglyMeasurable
        (Eventually.of_forall fun y => by simp [Prod.norm_def])
    have hsum : eLpNorm (fun y => (ContinuousLinearMap.inl ℝ ℝ C6 (orderedPartial 3 u f₁ y) +
          ContinuousLinearMap.inr ℝ ℝ C6 (orderedPartial 3 u f₂ y)) +
          orderedPartial 3 u (fun y => symbolCLM
            (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y) (wv y)) y) 2 volume ≤
        eLpNorm (fun y => ContinuousLinearMap.inl ℝ ℝ C6 (orderedPartial 3 u f₁ y) +
          ContinuousLinearMap.inr ℝ ℝ C6 (orderedPartial 3 u f₂ y)) 2 volume +
        eLpNorm (orderedPartial 3 u (fun y => symbolCLM
            (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y) (wv y))) 2 volume :=
      eLpNorm_add_le (by norm_num)
    have hsum' : eLpNorm (fun y => ContinuousLinearMap.inl ℝ ℝ C6 (orderedPartial 3 u f₁ y) +
          ContinuousLinearMap.inr ℝ ℝ C6 (orderedPartial 3 u f₂ y)) 2 volume ≤
        eLpNorm (fun y => ContinuousLinearMap.inl ℝ ℝ C6 (orderedPartial 3 u f₁ y)) 2 volume +
        eLpNorm (fun y => ContinuousLinearMap.inr ℝ ℝ C6 (orderedPartial 3 u f₂ y)) 2 volume :=
      eLpNorm_add_le (by norm_num)
    rw [hi₁, hi₂] at hsum'
    have hfin₁ := hm₁.eLpNorm_ne_top
    have hfin₂ := hm₂.eLpNorm_ne_top
    have hfin₃ := hm₃.eLpNorm_ne_top
    have htot := hsum.trans (add_le_add hsum' le_rfl)
    have ht := ENNReal.toReal_mono (by simp [hfin₁, hfin₂, hfin₃]) htot
    rwa [ENNReal.toReal_add (by simp [hfin₁, hfin₂]) hfin₃,
      ENNReal.toReal_add hfin₁ hfin₂] at ht
  have hstep5 := hprod wv hwv hwvc
  -- assemble
  have hN₁ := ENNReal.toReal_nonneg (a := eLpNorm (orderedPartial 3 u f₁) 2 volume)
  have hN₂ := ENNReal.toReal_nonneg (a := eLpNorm (orderedPartial 3 u f₂) 2 volume)
  have hJv := ENNReal.toReal_nonneg (a := orderedJetNorm 3 v)
  have hJw := ENNReal.toReal_nonneg (a := orderedJetNorm 3 wv)
  have hX := ENNReal.toReal_nonneg (a := eLpNorm (firstOrder P Z std (orderedPartial 3 u v)) 2 volume)
  have hY := ENNReal.toReal_nonneg (a := eLpNorm (orderedPartial 3 u (fun y => symbolCLM
          (chartZeroVector Qc a b η hηb (cutoffDifferential ρ.contMDiff) y) (wv y))) 2 volume)
  have hps := physicalSize_nonneg C g q hm hq Qc β
  set N₁ := (eLpNorm (orderedPartial 3 u f₁) 2 volume).toReal
  set N₂ := (eLpNorm (orderedPartial 3 u f₂) 2 volume).toReal
  set Jv := (orderedJetNorm 3 v).toReal
  set Jw := (orderedJetNorm 3 wv).toReal
  have hinner : physicalSize C g q hm hq Qc β ≤ A * ((B + 1) * (K + 1)) * (N₁ + N₂ + Jv + Jw) := by
    have h3 : (eLpNorm (firstOrder P Z std (orderedPartial 3 u v)) 2 volume).toReal ≤
        B * (N₁ + N₂ + K * Jw + Jv) := by
      calc _ ≤ B * ((eLpNorm (orderedPartial 3 u (firstOrder P Z std v)) 2 volume).toReal + Jv) :=
            hstep3
        _ ≤ B * ((N₁ + N₂ + K * Jw) + Jv) := by
            apply mul_le_mul_of_nonneg_left _ hB
            linarith [hstep4, hstep5]
        _ = _ := by ring
    calc physicalSize C g q hm hq Qc β
        ≤ A * ((eLpNorm (firstOrder P Z std (orderedPartial 3 u v)) 2 volume).toReal +
          (eLpNorm (orderedPartial 3 u v) 2 volume).toReal) := hstep2
      _ ≤ A * (B * (N₁ + N₂ + K * Jw + Jv) + Jv) :=
          mul_le_mul_of_nonneg_left (add_le_add h3 hlow) hA
      _ ≤ _ := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hA
          nlinarith [mul_nonneg hB hK, mul_nonneg hB hN₁, mul_nonneg hB hN₂, mul_nonneg hB hJv,
            mul_nonneg hB hJw, mul_nonneg hK hN₁, mul_nonneg hK hN₂, mul_nonneg hK hJv,
            mul_nonneg hK hJw, mul_nonneg (mul_nonneg hB hK) hN₁,
            mul_nonneg (mul_nonneg hB hK) hN₂, mul_nonneg (mul_nonneg hB hK) hJv]
  calc (eLpNorm (orderedPartial 4 w v) 2 volume).toReal
      ≤ D₁ * physicalSize C g q hm hq Qc β := hstep1
    _ ≤ D₁ * (A * ((B + 1) * (K + 1)) * (N₁ + N₂ + Jv + Jw)) :=
        mul_le_mul_of_nonneg_left hinner hD₁.le
    _ = _ := by ring

end IndexTheory.Index.CoulombFourthJet
#lint- only unusedArguments simpNF checkType synTaut
