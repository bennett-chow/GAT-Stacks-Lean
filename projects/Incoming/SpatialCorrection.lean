/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialCorrectionInputs

/-! # Logarithmic corrections with one uniform Hessian floor -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℝ, ℂ)

variable [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


local notation "Sc" => C^∞⟮I, G; ℝ⟯

variable {ι : Type*} [Fintype ι]



omit [T2Space G] in
private theorem correction_values (Ω : TopologicalSpace.Opens G)
    (D : ι → Sc) (a : ι → ℝ) (q : Sc) (δ : ℕ → ℝ)
    (hn : ∀ i x, 0 ≤ D i x) (pos : ∀ x : Ω, ∀ i, 0 < D i x.val)
    (small : ∀ j, δ j ∈ Ioo (0 : ℝ) 1) :
    (∃ M, ∀ j x, spatialCorrection D a q (δ j) x ≤ M) ∧
    (∀ x : Ω, ∃ Z ∈ 𝓝 x, ∃ m : ℝ, ∀ j, ∀ y ∈ Z, m ≤ spatialCorrection D a q (δ j) y.val) := by
  have mono (x : G) {s t : ℝ} (hs : ∀ i, 0 < s + D i x) (le : s ≤ t) :
      spatialCorrection D a q s x ≤ spatialCorrection D a q t x := by
    unfold spatialCorrection smoothExponent
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hs i) (add_le_add_left le _))
      (abs_nonneg _)
  constructor
  · have cont : Continuous (spatialCorrection D a q 1) :=
      (smooth_exponent_ddc D (fun i => |a i|) 1 0 q 0 0 one_pos hn).1.continuous
    obtain ⟨M, hm⟩ := (isCompact_range cont).bddAbove
    exact ⟨M, fun j x => (mono x (fun i => add_pos_of_pos_of_nonneg (small j).1 (hn i x))
      (small j).2.le).trans (hm (mem_range_self x))⟩
  intro x
  let f := fun y : Ω => spatialCorrection D a q 0 y.val
  have cont : Continuous f := by
    have term (i : ι) : Continuous (fun y : Ω => |a i| * Real.log (D i y.val)) :=
      continuous_const.mul (((D i).contMDiff.continuous.comp continuous_subtype_val).log
        (fun y => (pos y i).ne'))
    simp only [f, spatialCorrection, smoothExponent, zero_mul, zero_add]
    exact (q.contMDiff.continuous.comp continuous_subtype_val).add
      (continuous_finsetSum _ fun i _ => term i)
  let m := f x - 1
  have lt : m < f x := sub_lt_self _ one_pos
  refine ⟨{y | m < f y}, cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds lt),
    m, fun j y hy => le_trans (show m ≤ f y from (show m < f y from hy).le) ?_⟩
  exact mono _ (fun i => by simpa only [zero_add] using pos y i) (small j).1.le

open private invariant_ddc from SectionBounds

omit [T2Space G] in
private theorem log_floor (h : SmoothRiemannianMetric I G)
    (kh : CanonicalKahlerPotential.IsKahler h) (t : Sc) (χ : Form E G 2)
    (law : SectionLaw t χ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ ε : ℝ, 0 < ε → ∀ x v,
      -(b * h.inner x v v) ≤ localDdc (fun y => Real.log (ε + t y)) x v (J x v) := by
  obtain ⟨b, hb, -, up⟩ := CompactFormDomination.exists_uniform_real11_domination
    h kh.1 χ law.1.2
  refine ⟨b, hb.le, ?_⟩
  intro ε hε x v
  have top := up.2 x v
  erw [form_sub_apply, form_smul_apply, canonicalFundamentalForm_apply h kh.1, kh.1] at top
  have e := section_regularization t χ law ε hε x v
  have pos := law.2.1 x
  have frac := div_le_one_of_le₀ (le_add_of_nonneg_right pos)
    (add_pos_of_pos_of_nonneg hε pos).le
  have scaled := mul_le_mul_of_nonneg_left (sub_nonneg.mp top) (sub_nonneg.mpr frac)
  have part := mul_nonneg (div_nonneg hε.le (add_nonneg hε.le pos))
    (mul_nonneg hb.le (metric_inner_self_nonneg h x v))
  linarith only [e, scaled, part]

omit [T2Space G] in
/-- One lower bound for the absolute-coefficient correction and its
difference from the prescribed exponent. Only the upper value bound
is uniform across the divisor. -/
theorem spatial_correction (Ω : TopologicalSpace.Opens G) (h : SmoothRiemannianMetric I G)
    (D : ι → Sc) (a : ι → ℝ) (q : Sc) (δ : ℕ → ℝ) :
    SpatialCorrection Ω h D a q δ := by
  unfold SpatialCorrection
  intro p z kh laws pos small
  choose χ law using laws
  have nn (i : ι) := (law i).2.1
  have hp (j) := smooth_exponent_ddc D (fun i => |a i|) (δ j) 0 q 0 0 (small j).1 nn
  obtain ⟨upper, lower⟩ := correction_values Ω D a q δ nn pos small
  refine ⟨fun j => (hp j).1, upper, lower, ?_⟩
  choose b hb bd using fun i => log_floor h kh (D i) (χ i) (law i)
  obtain ⟨C, hc, low, -⟩ := CompactFormDomination.exists_uniform_real11_domination h kh.1 _
    (invariant_ddc q.contMDiff)
  let B := ∑ i, 2 * |a i| * b i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (hb i)
  refine ⟨C + B, add_nonneg hc.le hB, ?_⟩
  intro j x v
  have lo := low.2 x v
  erw [form_add_apply, form_smul_apply, canonicalFundamentalForm_apply h kh.1, kh.1,
    manifoldDdc_eq_localDdc] at lo
  let T := fun i => localDdc (fun y => Real.log (δ j + D i y)) x v (J x v)
  have sum (w : ι → ℝ) (hw : ∀ i, w i ∈ Icc 0 (2 * |a i|)) :
      0 ≤ B * h.inner x v v + ∑ i, w i * T i := by
    unfold B
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    have ht : -(b i * h.inner x v v) ≤ T i := bd i (δ j) (small j).1 x v
    have major := mul_le_mul_of_nonneg_right (hw i).2
      (mul_nonneg (hb i) (metric_inner_self_nonneg h x v))
    linarith only [major, mul_le_mul_of_nonneg_left ht (hw i).1]
  have first := sum (fun i => |a i|) (fun i => ⟨abs_nonneg _, by linarith [abs_nonneg (a i)]⟩)
  have second := sum (fun i => |a i| - a i) (fun i =>
    ⟨sub_nonneg.mpr (le_abs_self _), by linarith only [neg_le_abs (a i)]⟩)
  simp only [sub_mul, Finset.sum_sub_distrib] at second
  have hz := (smooth_exponent_ddc D a (δ j) 0 q 0 0 (small j).1 nn).2 x v (J x v)
  unfold p z spatialCorrection
  rw [(hp j).2, hz]
  simp only [zero_mul, zero_add]
  unfold T at first second
  constructor
  · linarith only [lo, first]
  · linarith only [second, mul_nonneg hc.le (metric_inner_self_nonneg h x v)]

end MMPCheck.Projective
end
