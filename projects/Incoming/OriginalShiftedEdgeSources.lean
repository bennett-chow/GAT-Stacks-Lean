/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedEdge
import OriginalSourceOffsetSources
import OriginalShiftedHeatSources

/-! # Shift the physical rows along the lifted segment -/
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

/-- The same centered observable is used for all intermediate spatial poles.
The cap is fixed by the length before choosing an observable. -/
def nativeOffsetComparisonContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (ι : G → M) (p : X → Q) : Prop :=
  IsSolutionOn S → Dense G → Continuous p → ∀ s T : ℝ,
    let μ := riemannianVolumeMeasure II M (S.family.metric s)
    ∀ k : X → Lp ℝ 2 μ, nativeRegularClock S G ι s T k →
    (∀ x y : G, Tendsto (fun t => riemannianEDistOf (S.family.metric t) (ι x) (ι y))
      (𝓝[<] T) (𝓝 (edist (p x) (p y)))) →
    let q := T - s
    ∀ (γ : ℝ → X) (l y j L : ℝ) (f : Sc) (B : ℝ) (w : ℝ → ℝ),
    let ν := fun b => nativeRowMeasure μ (k (γ b))
    (∀ b, IsProbabilityMeasure (ν b)) →
    (∀ b ∈ Icc 0 l, ∀ c ∈ Icc 0 l, dist (p (γ b)) (p (γ c)) = |b - c|) →
    0 ≤ y → 0 ≤ j → j ≤ L → y + j * Real.sqrt q ≤ l →
    0 ≤ B → (∀ x, |f x| ≤ B ∧ normGradSqFun (S.family.metric s) f x ≤ 1) →
    LipschitzOnWith 1 w (Icc 0 l) → (∀ b, (∫ x, f x ∂ν b) = w b) →
    let X₀ := fun x => (f x - w y) / Real.sqrt q
    let α := fun t => ν (y + t * j * Real.sqrt q)
    let e := j * (j - ∫ x, X₀ x ∂α 1)
    shiftedRowInputs α j (fun x => j * X₀ x) ∧ 0 ≤ e ∧
      ∀ (Z : M → ℝ) (N : ℝ), Measurable Z → 0 ≤ N →
        (∀ x, 0 ≤ Z x) → (∀ x, Z x ≤ N) →
        let C := Real.exp (L ^ 2 / 4 + 3 * L)
        let E' := fun x => Real.exp (j * X₀ x / 2 - j ^ 2 / 4)
        let cost := 2 * (∫ x, Z x ∂α 1) + N * C * e
        (∫ x, min (E' x) C * Z x ∂α 0) ≤ cost ∧
        ((∀ x, j + 6 < X₀ x → Z x = 0) → (∫ x, E' x * Z x ∂α 0) ≤ cost)

private lemma affine_variance {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsProbabilityMeasure ν] (f : U → ℝ) (c j q B : ℝ) (hq : 0 < q)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (hv : ((∫ x, f x ^ 2 ∂ν) - (∫ x, f x ∂ν) ^ 2) / (2 * q) ≤ 1) :
    let V := fun x => j * ((f x - c) / Real.sqrt q)
    (∫ x, V x ^ 2 ∂ν) - (∫ x, V x ∂ν) ^ 2 ≤ 2 * j ^ 2 := by
  intro V
  have hi : MemLp f 2 ν := MemLp.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hi₁ := hi.integrable (by norm_num)
  have hi₂ : Integrable (fun x => f x ^ 2) ν := hi.integrable_sq
  have hm : (∫ x, V x ∂ν) = j * (((∫ x, f x ∂ν) - c) / Real.sqrt q) := by
    unfold V
    rw [integral_const_mul, integral_div, integral_sub hi₁ (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hs : (∫ x, V x ^ 2 ∂ν) =
      j ^ 2 * (((∫ x, f x ^ 2 ∂ν) - 2 * c * (∫ x, f x ∂ν) + c ^ 2) / q) := by
    have hfun (x) : V x ^ 2 = j ^ 2 * ((f x ^ 2 - 2 * c * f x + c ^ 2) / q) := by
      unfold V
      rw [mul_pow, div_pow, Real.sq_sqrt hq.le, sub_sq]
      ring
    have hsub : Integrable (fun x => f x ^ 2 - 2 * c * f x) ν :=
      hi₂.sub (hi₁.const_mul _)
    simp_rw [hfun]
    rw [integral_const_mul, integral_div, integral_add hsub (integrable_const _),
      integral_sub hi₂ (hi₁.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  rw [hs, hm, mul_pow, div_pow, Real.sq_sqrt hq.le]
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hv) (sq_nonneg j)
  field_simp
  linarith only [h]

/-- Apply the fixed cap to all bounded observables on the same completed
rows. The parameter of the variance is the later spatial parameter. -/
theorem native_offset_comparison {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (ι : G → M) (p : X → Q) :
    nativeOffsetComparisonContract S G ι p := by
  intro hS hG hp s T μ k hc hd q γ l y j L f B w ν hn hγ hy hj hjL hyl hB hf hw hw'
    X₀ α e
  have hq : 0 < q := sub_pos.mpr hc.1
  have hroot := Real.sqrt_pos.mpr hq
  let b := fun t : ℝ => y + t * j * Real.sqrt q
  have hy' : y ∈ Icc 0 l := ⟨hy, by linarith only [hyl, mul_nonneg hj hroot.le]⟩
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : b t ∈ Icc 0 l := by
    have hn' := mul_nonneg (mul_nonneg ht.1 hj) hroot.le
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hj) hroot.le
    unfold b
    exact ⟨add_nonneg hy hn', by linarith only [hyl, hu]⟩
  have hdist (r t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ 1) :
      dist (p (γ (b t))) (p (γ (b r))) = j * (t - r) * Real.sqrt q := by
    rw [hγ _ (hmem t ⟨hr.trans hrt, ht⟩) _ (hmem r ⟨hr, hrt.trans ht⟩),
      show b t - b r = j * (t - r) * Real.sqrt q by unfold b; ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg hj (sub_nonneg.mpr hrt)) hroot.le)]
  obtain ⟨hedge, hvar⟩ := native_gradient_edge S G ι p hS hG hp s T k hc hd
  have hmeas := f.contMDiff.continuous.measurable
  have hmean (t : ℝ) : (∫ x, j * X₀ x ∂α t) = j * ((w (b t) - w y) / Real.sqrt q) := by
    have h := (native_source_offset (ν y) (ν (b t)) (hn y) (hn (b t)) f B (w y) q
      hmeas (fun x => (hf x).1) (hw' y) hq).2.2.2.2
    rw [hw' (b t)] at h
    rw [integral_const_mul]
    exact congrArg (j * ·) h
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ x, j * X₀ x ∂α t) ≤ j ^ 2 * t := by
    have h := hw.dist_le_mul (b t) (hmem t ht) y hy'
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show b t - y = t * j * Real.sqrt q by unfold b; ring,
      abs_of_nonneg (mul_nonneg (mul_nonneg ht.1 hj) hroot.le)] at h
    rw [hmean]
    exact (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hroot).mpr ((le_abs_self _).trans h)) hj).trans_eq (by ring)
  have hinput : shiftedRowInputs α j (fun x => j * X₀ x) := by
    refine ⟨hj, measurable_const.mul ((hmeas.sub_const _).div_const _), ?_,
      fun t _ => hn (b t), ?_, ?_, ?_⟩
    · have h := (native_source_offset (ν y) (ν y) (hn y) (hn y) f B (w y) q
        hmeas (fun x => (hf x).1) (hw' y) hq).2.2.1
      refine ⟨j * ((B + |w y|) / Real.sqrt q), by positivity, fun x => ?_⟩
      rw [abs_mul, abs_of_nonneg hj]
      exact mul_le_mul_of_nonneg_left (h x) hj
    · rw [hmean]
      simp [b]
    · intro t ht
      have : IsProbabilityMeasure (α t) := hn (b t)
      have h := (hvar f B hB hf).1 (γ (b t))
      exact ⟨hu t ht, affine_variance (α t) f (w y) j q B hq hmeas
        (fun x => (hf x).1) (h.2.trans h.1.2)⟩
    · exact native_shifted_edge μ p q k (fun t => γ (b t)) j hq hj hedge hdist
  refine ⟨hinput, ?_, shifted_heat_profile α X₀ j L hinput hjL⟩
  have h := hu 1 (right_mem_Icc.mpr zero_le_one)
  rw [integral_const_mul] at h
  unfold e
  linarith only [h]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_offset_comparison))

end DifferentialGeometry.PDE.RicciFlow
end
