import IndexTheory.Index.MetricExteriorLocalFormula4
import IndexTheory.Index.FixedGeometryWordProducts
import IndexTheory.Index.FiniteMixedProducts
import IndexTheory.Index.SpinorChartCoefficientExtension4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ExteriorFrameWordBound
variable {d : ℕ}
open MeasureTheory Set OrderedWordNorm FiniteWordEmbeddings FiniteMixedProducts
open scoped ContDiff ENNReal
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "A1" => E [⋀^Fin 1]→L[ℝ] ℝ
local notation "A2" => E [⋀^Fin 2]→L[ℝ] ℝ

/-- Fixed real first-order coefficient of the actual exterior derivative.
The alternating-map operator norm here is only a coordinate norm, not a
replacement for the metric C6 bundle norm. -/
private def exteriorCoefficient (i : Fin d) : A1 →L[ℝ] A2 :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).comp
    (ContinuousLinearMap.smulRightL ℝ E A1 (EuclideanSpace.proj i))

/-- The actual derivative is the finite sum in the four coordinate directions.
This equality is valid even at points where the function is not differentiable,
using exactly mathlib's total fderiv and extDeriv. -/
private theorem extDeriv_eq_sum (f : E → A1) (x : E) :
    extDeriv f x = ∑ i : Fin d,
      exteriorCoefficient i (fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  have hv (v : E) : v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  have h : fderiv ℝ f x = ∑ i : Fin d,
      (EuclideanSpace.proj i).smulRight (fderiv ℝ f x (EuclideanSpace.single i 1)) := by
    ext v w
    have hh := congrArg (fun z => fderiv ℝ f x z w) (hv v)
    have hp (i : Fin d) : (EuclideanSpace.proj i) v = v i := rfl
    simpa only [map_sum,map_smul,ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply,sum_apply,
      ContinuousLinearMap.smulRight_apply,hp] using hh
  change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) (fderiv ℝ f x) = _
  exact (congrArg (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) h).trans
    (map_sum _ _ _)

private theorem ordered_sum {T F : Type*} [Fintype T]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : T → E → F) (hf : ∀ t, ContDiff ℝ ∞ (f t)) :
    ∀ k (α : Fin k → Fin d),
      orderedPartial k α (fun x => ∑ t, f t x) =
        fun x => ∑ t, orderedPartial k α (f t) x := by
  intro k
  induction k generalizing f with
  | zero => intros; rfl
  | succ k ih =>
    intro α
    have he : (fun x => fderiv ℝ (fun y => ∑ t, f t y) x
        (EuclideanSpace.single (α 0) 1)) =
        fun x => ∑ t, fderiv ℝ (f t) x (EuclideanSpace.single (α 0) 1) := by
      funext x
      simpa only [sum_apply] using congrArg
        (fun L : E →L[ℝ] F => L (EuclideanSpace.single (α 0) 1))
        (fderiv_fun_sum (fun t _ => (hf t).differentiable (by simp) x))
    change orderedPartial k _ _ = _
    rw [he]
    exact ih _ (fun t => ((hf t).fderiv_right (by simp)).clm_apply contDiff_const) _

/-- Exact ordered output words use one more input word, with no mixed-order
permutation. The coordinate-direction index is the innermost derivative. -/
private theorem ordered_extDeriv (f : E → A1) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (α : Fin k → Fin d) :
    orderedPartial k α (extDeriv f) = fun x => ∑ i : Fin d,
      exteriorCoefficient i (orderedPartial (k+1) (Fin.cons i α) f x) := by
  have he : extDeriv f = fun x => ∑ i : Fin d,
      exteriorCoefficient i (fderiv ℝ f x (EuclideanSpace.single i 1)) :=
    funext (extDeriv_eq_sum f)
  rw [he]
  have hs (i : Fin d) : ContDiff ℝ ∞ (fun x =>
      exteriorCoefficient i (fderiv ℝ f x (EuclideanSpace.single i 1))) :=
    (exteriorCoefficient i).contDiff.comp
      ((hf.fderiv_right (by simp)).clm_apply contDiff_const)
  rw [ordered_sum _ hs]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  rw [orderedPartial_clm _ _ _ ((hf.fderiv_right (by simp)).clm_apply contDiff_const)]
  rfl

private theorem finite_l2_bound {T F : Type*} [Fintype T]
    [NormedAddCommGroup F]
    (v : T → E → F) (hv : ∀ t, MemLp (v t) 2 volume)
    (N : T → ℝ) (hN : ∀ t, l2Size (v t) ≤ N t) :
    MemLp (fun x => ∑ t, v t x) 2 volume ∧
      l2Size (fun x => ∑ t, v t x) ≤ ∑ t, N t := by
  have hm : MemLp (fun x => ∑ t, v t x) 2 volume :=
    memLp_finsetSum Finset.univ (fun t _ => hv t)
  refine ⟨hm, ?_⟩
  have he : eLpNorm (∑ t, v t) 2 volume ≤ ∑ t, eLpNorm (v t) 2 volume :=
    eLpNorm_sum_le (by norm_num)
  have hn := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr (fun t _ => (hv t).ne)) he
  have hs : (∑ t, eLpNorm (v t) 2 volume).toReal =
      ∑ t, (eLpNorm (v t) 2 volume).toReal :=
    ENNReal.toReal_sum (fun t _ => (hv t).ne)
  rw [hs] at hn
  have heq : (∑ t, v t) = (fun x => ∑ t, v t x) := by
    funext x
    exact Finset.sum_apply x Finset.univ v
  rw [heq] at hn
  have hn' : l2Size (fun x => ∑ t, v t x) ≤ ∑ t, l2Size (v t) := by
    exact hn
  exact hn'.trans (Finset.sum_le_sum (fun t _ => hN t))

/-- A single fixed constant controls every genuine exterior output word
through order three from the same input words through order four. Ordinary
L2 membership is produced. This is a coordinate estimate, not yet a comparison
of the original metric bundle graph norms. -/
private theorem exists_uniform_exterior_word_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → A1), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ N : ℝ, WordL2Bound 4 f N → ∀ k, k ≤ 3 → ∀ α : Fin k → Fin d,
        MemLp (orderedPartial k α (extDeriv f)) 2 volume ∧
        l2Size (orderedPartial k α (extDeriv f)) ≤ C*N := by
  refine ⟨∑ i : Fin d, ‖exteriorCoefficient i‖,
    Finset.sum_nonneg (fun i _ => (exteriorCoefficient i).opNorm_nonneg), ?_⟩
  intro f hf hc N hN k hk α
  rw [ordered_extDeriv f hf k α]
  have hm i := memLp_orderedPartial (k+1) (Fin.cons i α) hf hc
  have h i := apply_sup_L2_bound
    (aestronglyMeasurable_const (b := exteriorCoefficient i))
    (hm i) (norm_nonneg _) (fun _ => le_rfl)
  have hb i : l2Size (fun x => exteriorCoefficient i
      (orderedPartial (k+1) (Fin.cons i α) f x)) ≤ ‖exteriorCoefficient i‖*N :=
    (h i).2.trans (mul_le_mul_of_nonneg_left (hN (k+1) (by omega) _) (norm_nonneg _))
  have hs := finite_l2_bound _ (fun i => (h i).1) _ hb
  exact ⟨hs.1, hs.2.trans_eq (Finset.sum_mul _ _ _).symm⟩

/-- Every finite ordinary output word is genuinely L2 for smooth compact
input. No integrability of the differentiated output is a premise. -/
private theorem memLp_ordered_extDeriv (f : E → A1) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) (α : Fin k → Fin d) :
    MemLp (orderedPartial k α (extDeriv f)) 2 volume := by
  rw [ordered_extDeriv f hf k α]
  apply memLp_finsetSum
  intro i _
  exact (apply_sup_L2_bound
    (aestronglyMeasurable_const (b := exteriorCoefficient i))
    (memLp_orderedPartial (k+1) (Fin.cons i α) hf hc)
    (exteriorCoefficient i).opNorm_nonneg (fun _ => le_rfl)).1


/-- A fixed finite family of smooth compact coframes gives one bound before all
scalar components. Exactly four input orders give three exterior output orders. -/
theorem exists_uniform_fixed_frame_exterior_bound {T : Type*} [Fintype T]
    (θ : T → E → A1) (hθ : ∀ t, ContDiff ℝ ∞ (θ t))
    (hθc : ∀ t, HasCompactSupport (θ t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : T → E → ℝ),
      (∀ t, ContDiff ℝ ∞ (u t)) → (∀ t, HasCompactSupport (u t)) →
      ∀ N : ℝ, 0 ≤ N → (∀ t, WordL2Bound 4 (u t) N) →
      (∀ k, k ≤ 3 → ∀ α : Fin k → Fin d,
        MemLp (orderedPartial k α (extDeriv (fun x => ∑ t, u t x • θ t x))) 2 volume) ∧
      WordL2Bound 3 (extDeriv (fun x => ∑ t, u t x • θ t x)) (C*N) := by
  classical
  let B (t : T) (x : E) : ℝ →L[ℝ] A1 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (θ t x)
  have hB t : ContDiff ℝ ∞ (B t) :=
    contDiff_const.smulRight (hθ t)
  have hBc t : HasCompactSupport (B t) := (hθc t).mono (by
    intro x hx hz
    exact hx (by change (ContinuousLinearMap.id ℝ ℝ).smulRight (θ t x) = 0; rw [hz]; ext; simp))
  have hfixed t := FixedGeometryWordProducts.exists_uniform_fixed_word_bound (B t) (hB t) (hBc t)
  choose K hK hbound using hfixed
  obtain ⟨L,hL,hout⟩ := exists_uniform_exterior_word_bound (d := d)
  refine ⟨L*(∑ t, K t),mul_nonneg hL (Finset.sum_nonneg (fun t _ => hK t)),?_⟩
  intro u hu hc N hN hb
  have hs : ContDiff ℝ ∞ (fun x => ∑ t, u t x • θ t x) :=
    ContDiff.sum (fun t _ => (hu t).smul (hθ t))
  have hsc : HasCompactSupport (fun x => ∑ t, u t x • θ t x) := by
    have hsum := HasCompactSupport.finset_sum (s := Finset.univ)
      (f := fun t x => u t x • θ t x) (fun t _ => (hc t).smul_right)
    have he : (∑ t, fun x => u t x • θ t x) = (fun x => ∑ t, u t x • θ t x) := by
      funext x
      exact Finset.sum_apply x Finset.univ _
    exact he ▸ hsum
  have hin : WordL2Bound 4 (fun x => ∑ t, u t x • θ t x) ((∑ t, K t)*N) := by
    intro k hk α
    rw [ordered_sum (fun t x => u t x • θ t x) (fun t => (hu t).smul (hθ t))]
    have hmem t := memLp_orderedPartial k α ((hu t).smul (hθ t)) (hc t).smul_right
    have hh t : l2Size (orderedPartial k α (fun x => u t x • θ t x)) ≤ K t*N :=
      hbound t (u t) (hu t) (hc t) N hN (hb t) k hk α
    exact (finite_l2_bound _ hmem _ hh).2.trans_eq (Finset.sum_mul _ _ _).symm
  have ho := hout _ hs hsc ((∑ t, K t)*N) hin
  exact ⟨fun k hk α => (ho k hk α).1,fun k hk α =>
    (ho k hk α).2.trans_eq (by ring)⟩

private theorem extDeriv_equiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) (f : Y → Y [⋀^Fin 1]→L[ℝ] ℝ) (x : X)
    (hf : DifferentiableAt ℝ f (e x)) :
    extDeriv (fun y => (f (e y)).compContinuousLinearMap e.toContinuousLinearMap) x =
      (extDeriv f (e x)).compContinuousLinearMap e.toContinuousLinearMap := by
  simpa only [ContinuousLinearEquiv.fderiv] using
    (extDeriv_pullback (r := ∞) hf e.contDiff.contDiffAt (by simp))

section ActualChart
open Bundle Filter DifferentialGeometry MetricComplexCotangent
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionChartL2 SmoothDPlus4 MetricExteriorLocalFormula4
open ExteriorCoordinateBound Spin4.VariationWeitzenbock4
open scoped Manifold Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
local notation "U1" => EuStd [⋀^Fin 1]→L[ℝ] ℝ
local notation "R2" => R4 [⋀^Fin 2]→L[ℝ] ℝ
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]

/-- Actual tangent covector coordinates pulled back by the same toEuclidean
map used by every original defining Sobolev chart. -/
def euclideanOneForm (c : M) (α : SmoothRealOneForm (I := I) (M := M)) : EuStd → U1 :=
  fun y => (coordinateOneForm c α (toEuclidean.symm y)).compContinuousLinearMap
    toEuclidean.symm.toContinuousLinearMap

omit [IsManifold I ∞ M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem inverse_mem_target (c : M) {y : EuStd}
    (hy : y ∈ chartTargetEuclid (I := I) c) :
    toEuclidean.symm y ∈ (extChartAt I c).target := by
  obtain ⟨z,hz,rfl⟩ := hy
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hz

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem euclideanOneForm_contDiffOn (c : M)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    ContDiffOn ℝ ∞ (euclideanOneForm c α) (chartTargetEuclid (I := I) c) := by
  have h := (DifferentialForm.localRep_contDiffOn
    (DifferentialForm.ofCotangent (fun x => α x) α.contMDiff) c).comp
      toEuclidean.symm.contDiff.contDiffOn (fun y hy => inverse_mem_target c hy)
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
    toEuclidean.symm.toContinuousLinearMap).contDiff.comp_contDiffOn h

/-- Actual exterior derivative commutes with the explicit coordinate
pullback; the metric frame is not silently identified with this coordinate norm. -/
theorem realExterior_euclidean (c : M)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M)
    (hx : x ∈ (extChartAt I c).source) :
    ((trivializationAt R2
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) c ⟨x, realExterior α x⟩).2).compContinuousLinearMap
        toEuclidean.symm.toContinuousLinearMap =
      extDeriv (euclideanOneForm c α) (toEuclidean ((extChartAt I c) x)) := by
  have ho := (DifferentialForm.localRep_contDiffOn
    (DifferentialForm.ofCotangent (fun z => α z) α.contMDiff) c).contDiffAt
      ((isOpen_extChartAt_target c).mem_nhds ((extChartAt I c).map_source hx))
  have hω : DifferentiableAt ℝ (coordinateOneForm c α) ((extChartAt I c) x) := by
    exact ho.differentiableAt (by simp)
  have he := extDeriv_equiv (toEuclidean : R4 ≃L[ℝ] EuStd).symm
    (coordinateOneForm c α) (toEuclidean ((extChartAt I c) x))
    (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hω)
  have hg := realExterior_chart α c x hx
  change (trivializationAt R2
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) c ⟨x, realExterior α x⟩).2 =
      extDeriv (coordinateOneForm c α) ((extChartAt I c) x) at hg
  rw [hg]
  unfold euclideanOneForm
  exact (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using he.symm)

variable {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem euclidean_cutoff_decomposition (c b : M) (ρ η : C^∞⟮I, M; ℝ⟯)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet)
    (hη : tsupport (η : M → ℝ) ⊆ Q.baseSet (Q.indexAt b))
    (hηone : ∀ x ∈ tsupport (ρ : M → ℝ), η x = 1)
    (α : SmoothRealOneForm (I := I) (M := M)) (y : EuStd) :
    euclideanOneForm c (ρ • α) y = ∑ r : Fin 4,
      scalarComponent Q b ρ α r ((extChartAt I c).symm (toEuclidean.symm y)) •
        euclideanOneForm c (extendedCoframe Q b η hη r) y := by
  let L : (R4 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] U1 := ContinuousAlternatingMap.compContinuousLinearMapCLM
    (toEuclidean : R4 ≃L[ℝ] EuStd).symm.toContinuousLinearMap
  change L (coordinateOneForm c (ρ • α) (toEuclidean.symm y)) = _
  rw [coordinate_cutoff_decomposition Q c b ρ η hb hη hηone α]
  rw [map_sum]
  simp only [map_smul]
  rfl

/-- A fixed supported Euclidean one-form model of the actual cutoff exterior
has all three output word bounds from the literal original coefficient H4.
The compact coframe fields and constant precede the variable original form.
This is a coordinate output bound, not a metric C6 graph-norm replacement. -/
theorem exists_actual_supported_exterior_bound [T2Space M] [CompactSpace M]
    [SigmaCompactSpace M] {J : Type*} [Fintype J]
    (σ : SmoothPartitionOfUnity J I M Set.univ) (a b₀ : J → M)
    (ha : ∀ j, tsupport (σ j) ⊆ (chartAt H (a j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    (c b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (ρ : M → ℝ) ⊆ (chartAt H c).source)
    (hb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C4 Q.complexCore.Fiber b).baseSet) :
    ∃ θ : Fin 4 → EuStd → U1,
      (∀ r, ContDiff ℝ ∞ (θ r)) ∧ (∀ r, HasCompactSupport (θ r)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ α : SmoothRealOneForm (I := I) (M := M),
        let f := fun y => ∑ r : Fin 4, pushed I c (scalarComponent Q b ρ α r) y • θ r y
        (∀ k, k ≤ 3 → ∀ w : Fin k → Fin (Module.finrank ℝ R4),
          MemLp (orderedPartial k w (extDeriv f)) 2 volume) ∧
        WordL2Bound 3 (extDeriv f)
          (C * MetricCotangentFiniteWordBounds.originalSmoothH4Size Q σ a b₀ ha hb₀
            (Q.fromRealForm α)) ∧
        ∀ x ∈ tsupport (ρ : M → ℝ),
          ((trivializationAt R2
            (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
              (Bundle.Trivial M ℝ)) c ⟨x, realExterior (ρ • α) x⟩).2).compContinuousLinearMap
                toEuclidean.symm.toContinuousLinearMap =
          extDeriv f (toEuclidean ((extChartAt I c) x)) := by
  classical
  obtain ⟨η,hη,hηone⟩ := exists_coframe_buffer Q b ρ hb
  let K : Set EuStd := (fun x => toEuclidean ((extChartAt I c) x)) '' tsupport (ρ : M → ℝ)
  let Ω : Set EuStd := chartTargetEuclid (I := I) c
  have hK : IsCompact K := by
    have h := (image_extChartAt_compact_subset_target_of_subset (I := I)
      (isClosed_tsupport (ρ : M → ℝ)).isCompact hc).1
    simpa only [K,Set.image_image] using h.image toEuclidean.continuous
  have hΩ : IsOpen Ω := chartTargetEuclid_isOpen (I := I) c
  have hKΩ : K ⊆ Ω := by
    rintro y ⟨x,hx,rfl⟩
    exact ⟨(extChartAt I c) x,(extChartAt I c).map_source (by simpa only [extChartAt_source] using hc hx),rfl⟩
  let θ : Fin 4 → EuStd → U1 := fun r => CoefficientExtension.compactExtension hK hΩ hKΩ
    (euclideanOneForm c (extendedCoframe Q b η hη r))
  have hθ r : ContDiff ℝ ∞ (θ r) := CoefficientExtension.contDiff_compactExtension hK hΩ hKΩ
    (euclideanOneForm_contDiffOn c (extendedCoframe Q b η hη r))
  have hθc r : HasCompactSupport (θ r) :=
    CoefficientExtension.hasCompactSupport_compactExtension hK hΩ hKΩ _
  have hθeq : ∀ᶠ y in 𝓝ˢ K, ∀ r, θ r y = euclideanOneForm c (extendedCoframe Q b η hη r) y :=
    Filter.eventually_all.mpr (fun r =>
      CoefficientExtension.compactExtension_eventuallyEq hK hΩ hKΩ _)
  obtain ⟨L,hL,hout⟩ := exists_uniform_fixed_frame_exterior_bound θ hθ hθc
  obtain ⟨A,hA,hin⟩ := exists_scalarComponent_H4_word_bound Q σ a b₀ ha hb₀ c b ρ hc hb
  refine ⟨θ,hθ,hθc,L*A,mul_nonneg hL hA,?_⟩
  intro α
  let u (r : Fin 4) := pushed I c (scalarComponent Q b ρ α r)
  have hu r : ContDiff ℝ ∞ (u r) := by
    dsimp only [u]
    rw [scalarComponent_pushed Q c b ρ α r]
    exact (realComponent r).contDiff.comp
      (chartCoordinates_contDiff I c b ρ.contMDiff hc hb (Q.fromRealForm α))
  have huc r : HasCompactSupport (u r) := by
    dsimp only [u]
    rw [scalarComponent_pushed Q c b ρ α r]
    exact (chartCoordinates_hasCompactSupport I c b hc (Q.fromRealForm α)).comp_left
      (map_zero (realComponent r))
  have hsize : 0 ≤ A * MetricCotangentFiniteWordBounds.originalSmoothH4Size Q σ a b₀ ha hb₀
      (Q.fromRealForm α) := ENNReal.toReal_nonneg.trans (hin α 0 0 (by omega) ![])
  have h := hout u hu huc _ hsize (hin α)
  refine ⟨h.1,fun k hk w => (h.2 k hk w).trans_eq (by ring),?_⟩
  intro x hx
  have he : (fun y => ∑ r : Fin 4, u r y • θ r y) =ᶠ[𝓝ˢ K] euclideanOneForm c (ρ • α) := by
    filter_upwards [hθeq,hΩ.mem_nhdsSet.mpr hKΩ] with y hy hyt
    rw [euclidean_cutoff_decomposition Q c b ρ η hb hη hηone α y]
    apply Finset.sum_congr rfl
    intro r _
    rw [hy r]
    change pushed I c (scalarComponent Q b ρ α r) y • _ = _
    rw [pushed_apply_of_mem I c _ hyt]
  have hxK : toEuclidean ((extChartAt I c) x) ∈ K := ⟨x,hx,rfl⟩
  have hxs : x ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hc hx
  exact (realExterior_euclidean c (ρ • α) x hxs).trans
    ((he.filter_mono (nhds_le_nhdsSet hxK)).extDeriv_eq).symm

end ActualChart
end IndexTheory.Index.ExteriorFrameWordBound
