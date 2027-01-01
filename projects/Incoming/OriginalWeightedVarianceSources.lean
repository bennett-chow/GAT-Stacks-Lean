/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedVariance
import OriginalProfileCostSources

/-! # Second moments at a common physical clock -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

/-- The two centered observables use the same completed row. No unweighted
gradient bound on the transverse observable is supplied. -/
def nativePairMomentsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (ι : G → M) : Prop :=
  IsSolutionOn S → Dense G → ∀ s T : ℝ,
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure II M g
    ∀ k : X → Lp ℝ 2 μ, nativeRegularClock S G ι s T k →
    CanonicalKahlerPotential.IsKahler g →
    ∀ z : X, let ν := nativeRowMeasure μ (k z)
    ∀ (f v : Sc) (B : ℝ),
    0 ≤ B → (∀ x, |f x| ≤ B ∧ normGradSqFun g f x ≤ 1) →
    (∃ L : ℝ, 0 ≤ L ∧ ∀ x, |v x| ≤ L) → (∫ x, v x ∂ν) = 0 →
    let D₀ := fun x => gradFun g v x - ComplexManifold.canonicalRealTangentJ x (gradFun g f x)
    let err := fun x => g.inner x (D₀ x) (D₀ x)
    Integrable err ν →
    let q := T - s
    let X₀ := fun x => (f x - (∫ a, f a ∂ν)) / Real.sqrt q
    let Y := fun x => v x / Real.sqrt q
    Integrable (normGradSqFun g f) ν ∧ Integrable (normGradSqFun g v) ν ∧
    Integrable (fun x => X₀ x ^ 2) ν ∧ Integrable (fun x => Y x ^ 2) ν ∧
    (∫ x, X₀ x ^ 2 ∂ν) ≤ 2 * (∫ x, normGradSqFun g f x ∂ν) ∧
    (∫ x, normGradSqFun g f x ∂ν) ≤ 1 ∧
    (∫ x, Y x ^ 2 ∂ν) ≤ 2 * (∫ x, normGradSqFun g v x ∂ν) ∧
    (∫ x, normGradSqFun g v x ∂ν) ≤ 2 * ((∫ x, err x ∂ν) + 1)

open private diff_bound from OriginalDualContractionSources
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private lemma centered_square {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsProbabilityMeasure ν] (f : U → ℝ) (B c q : ℝ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hm : (∫ x, f x ∂ν) = c) (hq : 0 < q) :
    let X := fun x => (f x - c) / Real.sqrt q
    Integrable (fun x => X x ^ 2) ν ∧
      (∫ x, X x ^ 2 ∂ν) =
        2 * (((∫ x, f x ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2) / (2 * q)) := by
  intro X
  have hi : MemLp f 2 ν := MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have h₁ := hi.integrable (by norm_num)
  have h₂ : Integrable (fun x => f x ^ 2) ν := hi.integrable_sq
  have h₃ : Integrable (fun x => f x ^ 2 - 2 * c * f x) ν := h₂.sub (h₁.const_mul _)
  have he (x) : X x ^ 2 = (f x ^ 2 - 2 * c * f x + c ^ 2) / q := by
    unfold X
    rw [div_pow, Real.sq_sqrt hq.le, sub_sq]
    ring
  simp_rw [he]
  refine ⟨(h₃.add (integrable_const _)).div_const _, ?_⟩
  rw [integral_div, integral_add h₃ (integrable_const _), integral_sub h₂ (h₁.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, hm]
  ring

/-- Use the physical row at this single clock for both coordinates.
The transverse error itself supplies its weighted gradient energy. -/
theorem native_pair_moments {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (ι : G → M) : nativePairMomentsContract S G ι := by
  intro hS hG s T g μ k hc hk z ν f v B hB hf hv hm D₀ err hi q X₀ Y
  obtain ⟨hs, hr, hg, hl, hμ, C, L, u, hL, hu, he, hj, F, K, ht, hrow⟩ := hc
  let : IsFiniteMeasure μ := hμ
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace II M
  have hq : 0 < q := sub_pos.mpr hs
  obtain ⟨hν, _, hcap, _, _⟩ := native_row_measure μ (Subtype.val : G → X) K q F k hrow z
  let : IsProbabilityMeasure ν := hν
  obtain ⟨b, hsb, hbt⟩ := exists_between hs
  have hcore := native_smooth_slope S s b hsb (hl b ⟨hsb, hbt⟩).1 hμ f B hB hf
  have hp := native_pointed_compact S ι (Subtype.val : G → X) hS hG.denseRange_val
    s T hs hr hg hl hμ C L u hL hu he hj F K k ht hrow
  have hfv := native_cutoff_variance g ν K q inferInstance hcap (fun h hh => hp h hh z)
    f _ hcore
  obtain ⟨_, _, χ, hχ, htχ, heχ, _⟩ := hcore
  have hif : Integrable (normGradSqFun g f) ν := by
    refine (integrable_const (1 : ℝ)).mono'
      (normGradSqFun_contMDiff _ f.contMDiff).continuous.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (normGradSqFun_nonneg _ _ _)]
    exact (hf x).2
  have hle (x) : normGradSqFun g v x ≤ 2 * (err x + 1) := by
    let R := ComplexManifold.canonicalRealTangentJ x (gradFun g f x)
    have hR : g.inner x (-R) (-R) ≤ 1 := by
      simp only [map_neg, neg_apply, neg_neg]
      exact (hk.1 x _ _).le.trans (hf x).2
    have h := diff_bound g x (D₀ x) (-R) (err x) 1 le_rfl hR
    rw [show D₀ x - -R = gradFun g v x by
      change gradFun g v x - R - -R = _
      rw [sub_neg_eq_add, sub_add_cancel]] at h
    exact h
  have hi' : Integrable (fun x => 2 * (err x + 1)) ν :=
    (hi.add (integrable_const _)).const_mul _
  have hiv : Integrable (normGradSqFun g v) ν := by
    refine hi'.mono' (normGradSqFun_contMDiff _ v.contMDiff).continuous.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (normGradSqFun_nonneg _ _ _)]
    exact hle x
  obtain ⟨N, hN, hnv⟩ := hv
  have hvv := native_weighted_variance g ν K q inferInstance hcap (fun h hh => hp h hh z)
    χ hχ htχ heχ v N hN hnv hiv
  obtain ⟨hx, hx'⟩ := centered_square ν f B _ q f.contMDiff.continuous.measurable
    (fun x => (hf x).1) rfl hq
  have hy := centered_square ν v N 0 q v.contMDiff.continuous.measurable hnv hm hq
  simp only [sub_zero] at hy
  refine ⟨hif, hiv, hx, hy.1, hx'.le.trans (mul_le_mul_of_nonneg_left hfv zero_le_two),
    ?_, hy.2.le.trans (mul_le_mul_of_nonneg_left hvv zero_le_two), ?_⟩
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono hif (integrable_const (1 : ℝ)) (fun x => (hf x).2)
  · have h := integral_mono hiv hi' hle
    rw [integral_const_mul, integral_add hi (integrable_const _), integral_const,
      probReal_univ, one_smul] at h
    exact h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_pair_moments))

end DifferentialGeometry.PDE.RicciFlow
end
