import IndexTheory.Index.SmoothDPlus4
import IndexTheory.Index.FiniteMixedProducts
import IndexTheory.Index.SpinorChartCoefficientExtension4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ExteriorCoordinateBound
open MeasureTheory Set OrderedWordNorm FiniteWordEmbeddings FiniteMixedProducts
open scoped ContDiff ENNReal
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "A1" => E [⋀^Fin 1]→L[ℝ] ℝ
local notation "A2" => E [⋀^Fin 2]→L[ℝ] ℝ

/-- Fixed real first-order coefficient of the actual exterior derivative.
The alternating-map operator norm here is only a coordinate norm, not a
replacement for the metric C6 bundle norm. -/
def exteriorCoefficient (i : Fin 4) : A1 →L[ℝ] A2 :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).comp
    (ContinuousLinearMap.smulRightL ℝ E A1 (EuclideanSpace.proj i))

/-- The actual derivative is the finite sum in the four coordinate directions.
This equality is valid even at points where the function is not differentiable,
using exactly mathlib's total fderiv and extDeriv. -/
theorem extDeriv_eq_sum (f : E → A1) (x : E) :
    extDeriv f x = ∑ i : Fin 4,
      exteriorCoefficient i (fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  have hv (v : E) : v = ∑ i : Fin 4, v i • EuclideanSpace.single i 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v).symm
  have h : fderiv ℝ f x = ∑ i : Fin 4,
      (EuclideanSpace.proj i).smulRight (fderiv ℝ f x (EuclideanSpace.single i 1)) := by
    ext v w
    have hh := congrArg (fun z => fderiv ℝ f x z w) (hv v)
    have hp (i : Fin 4) : (EuclideanSpace.proj i) v = v i := rfl
    simpa only [map_sum,map_smul,ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply,sum_apply,
      ContinuousLinearMap.smulRight_apply,hp] using hh
  change (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) (fderiv ℝ f x) = _
  exact (congrArg (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) h).trans
    (map_sum _ _ _)

private theorem ordered_sum {T F : Type*} [Fintype T]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : T → E → F) (hf : ∀ t, ContDiff ℝ ∞ (f t)) :
    ∀ k (α : Fin k → Fin 4),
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
theorem ordered_extDeriv (f : E → A1) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (α : Fin k → Fin 4) :
    orderedPartial k α (extDeriv f) = fun x => ∑ i : Fin 4,
      exteriorCoefficient i (orderedPartial (k+1) (Fin.cons i α) f x) := by
  have he : extDeriv f = fun x => ∑ i : Fin 4,
      exteriorCoefficient i (fderiv ℝ f x (EuclideanSpace.single i 1)) :=
    funext (extDeriv_eq_sum f)
  rw [he]
  have hs (i : Fin 4) : ContDiff ℝ ∞ (fun x =>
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
theorem exists_uniform_exterior_word_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → A1), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ N : ℝ, WordL2Bound 4 f N → ∀ k, k ≤ 3 → ∀ α : Fin k → Fin 4,
        MemLp (orderedPartial k α (extDeriv f)) 2 volume ∧
        l2Size (orderedPartial k α (extDeriv f)) ≤ C*N := by
  refine ⟨∑ i : Fin 4, ‖exteriorCoefficient i‖,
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
theorem memLp_ordered_extDeriv (f : E → A1) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) (α : Fin k → Fin 4) :
    MemLp (orderedPartial k α (extDeriv f)) 2 volume := by
  rw [ordered_extDeriv f hf k α]
  apply memLp_finsetSum
  intro i _
  exact (apply_sup_L2_bound
    (aestronglyMeasurable_const (b := exteriorCoefficient i))
    (memLp_orderedPartial (k+1) (Fin.cons i α) hf hc)
    (exteriorCoefficient i).opNorm_nonneg (fun _ => le_rfl)).1

section ActualChart
open Bundle DifferentialGeometry Spin4.VariationWeitzenbock4 SmoothDPlus4 Filter
open scoped Manifold Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- The original real covector in the actual tangent coordinate chart. -/
def coordinateOneForm (c : M) (α : SmoothRealOneForm (I := I) (M := M)) : E → A1 :=
  fun y => (trivializationAt A1
    (Bundle.continuousAlternatingMap ℝ (Fin 1) E (TangentSpace I) ℝ
      (Bundle.Trivial M ℝ)) c
    ⟨(extChartAt I c).symm y, DifferentialForm.ofCotangent (fun z => α z) α.contMDiff
      ((extChartAt I c).symm y)⟩).2

/-- The finite real-linear coordinate formula is the genuine pinned DG
exterior derivative of the original smooth covector. -/
theorem realExterior_chart_finite (c : M)
    (α : SmoothRealOneForm (I := I) (M := M)) (x : M)
    (hx : x ∈ (extChartAt I c).source) :
    (trivializationAt A2
      (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) c ⟨x, realExterior α x⟩).2 =
      ∑ i : Fin 4, exteriorCoefficient i
        (fderiv ℝ (coordinateOneForm c α) ((extChartAt I c) x)
          (EuclideanSpace.single i 1)) :=
  (realExterior_chart α c x hx).trans (extDeriv_eq_sum (coordinateOneForm c α) _)

/-- A genuine compact extension of the actual coordinate covector agrees
near the chosen compact set, so its exterior derivative has the same actual
geometric values there and all its finite output words are L2. This is a
local coordinate producer; no original bundle H4 bound is asserted here. -/
theorem exists_supported_coordinate_exterior [I.Boundaryless]
    (c : M) {K : Set E} (hK : IsCompact K) (hKc : K ⊆ (extChartAt I c).target)
    (α : SmoothRealOneForm (I := I) (M := M)) :
    ∃ f : E → A1, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      f =ᶠ[𝓝ˢ K] coordinateOneForm c α ∧
      (∀ x : M, (extChartAt I c) x ∈ K → x ∈ (extChartAt I c).source →
        (trivializationAt A2
          (Bundle.continuousAlternatingMap ℝ (Fin 2) E (TangentSpace I) ℝ
            (Bundle.Trivial M ℝ)) c ⟨x, realExterior α x⟩).2 =
          extDeriv f ((extChartAt I c) x)) ∧
      ∀ k (w : Fin k → Fin 4), MemLp (orderedPartial k w (extDeriv f)) 2 volume := by
  let f := CoefficientExtension.compactExtension hK (isOpen_extChartAt_target c) hKc
    (coordinateOneForm c α)
  have hf : ContDiff ℝ ∞ f := CoefficientExtension.contDiff_compactExtension hK
    (isOpen_extChartAt_target c) hKc
    (DifferentialForm.localRep_contDiffOn
      (DifferentialForm.ofCotangent (fun z => α z) α.contMDiff) c)
  have hc : HasCompactSupport f := CoefficientExtension.hasCompactSupport_compactExtension
    hK (isOpen_extChartAt_target c) hKc _
  have he : f =ᶠ[𝓝ˢ K] coordinateOneForm c α :=
    CoefficientExtension.compactExtension_eventuallyEq hK (isOpen_extChartAt_target c) hKc _
  refine ⟨f,hf,hc,he,?_,fun k w => memLp_ordered_extDeriv f hf hc k w⟩
  intro x hx hxc
  exact (realExterior_chart α c x hxc).trans
    ((he.filter_mono (nhds_le_nhdsSet hx)).extDeriv_eq).symm
end ActualChart

end IndexTheory.Index.ExteriorCoordinateBound
