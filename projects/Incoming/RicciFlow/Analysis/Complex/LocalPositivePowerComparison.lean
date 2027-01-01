/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.NativeMixedPositivity
import RicciFlow.Analysis.Complex.CanonicalHermitianMetric
import RicciFlow.Analysis.Complex.PositiveReal11Metric
import DifferentialGeometry.Geometry.Metric.RiemannianMetricTensor
import DifferentialGeometry.Geometry.Metric.Tensor.CompactBounds
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-!
# Local positive-power comparison in the original complex manifold

The domination constant is constructed on a compact subset. The terminal
form and the ambient regular manifold need not extend or be compact.
-/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace ComplexManifold.LocalPositivePowerComparison
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open PotentialCurrent PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm MixedPowerTranspose

universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private def twoFormTensor (R : Form E M 2) :
    Tensor0SField (I := 𝓘(ℝ, E)) (M := M) ∞ 2 := by
  refine ⟨fun x => (((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap.comp
    (R.toBilinear x)).uncurryLeft), ?_⟩
  have h := joint_to02 (I := 𝓘(ℝ, E)) (M := M) (S := (univ : Set ℝ))
    (fun p => R.toBilinear p.1)
    ((R.contMDiff_toBilinear.comp contMDiff_fst).contMDiffOn)
  rw [univ_prod_univ, contMDiffOn_univ] at h
  exact h.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))

private theorem twoFormTensor_apply (R : Form E M 2) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) : twoFormTensor R x ![v, w] = R x ![v, w] := by
  change R.toBilinear x v w = R x ![v, w]
  exact R.toBilinear_apply x v w


omit [FiniteDimensional ℂ E] in
private theorem cast_assoc {a b c N : ℕ} (h : a + b + c = N)
    (A : Form E M a) (B : Form E M b) (T : Form E M c) :
    castForm h (wedge (wedge A B) T) =
      castForm (by omega) (wedge A (wedge B T)) := by
  have he := wedge_assoc A B T
  change castForm (by omega : a + (b + c) = a + b + c)
    (wedge A (wedge B T)) = wedge (wedge A B) T at he
  rw [← he, castForm_castForm]

omit [FiniteDimensional ℂ E] in
private theorem one_wedge {q : ℕ} (T : Form E M q) :
    wedge (oneForm E M) T = castForm (by omega : q = 0 + q) T := by
  have h := wedge_comm (oneForm E M) T
  simp only [zero_mul, pow_zero, one_smul, wedge_oneForm] at h
  exact h

omit [FiniteDimensional ℂ E] in
private theorem strong_cast {p q : ℕ} (h : p = q) (T : Form E M (2 * p))
    (hT : IsStronglyPositive T) :
    IsStronglyPositive (castForm (congrArg (fun r => 2 * r) h) T) := by
  subst q
  simpa only [castForm_rfl] using hT

/-- Actual powers of a positive form preserve the closed strongly positive
cone when wedged with an arbitrary strongly positive tail. -/
theorem isStronglyPositive_power_wedge (A : Form E M 2)
    (hA : ∀ x v w, A x ![J x v, J x w] = A x ![v, w])
    (hAp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < A x ![v, J x v])
    {p : ℕ} (T : Form E M (2 * p)) (hT : IsStronglyPositive T) (k : ℕ) :
    IsStronglyPositive (castForm (by omega : 2 * k + 2 * p = 2 * (k + p))
      (wedge (formWedgePow A k) T)) := by
  induction k with
  | zero =>
    have ht := strong_cast (Nat.zero_add p).symm T hT
    simpa only [formWedgePow, castForm_rfl, one_wedge, castForm_castForm] using ht
  | succ k ih =>
    have hp := NativeMixedPositivity.isStronglyPositive_wedge A hA hAp _ ih
    have he : castForm (by omega : 2 * (k + 1) + 2 * p = 2 * (k + 1 + p))
        (wedge (formWedgePow A (k + 1)) T) =
        castForm (by omega : 2 + 2 * (k + p) = 2 * (k + 1 + p))
          (wedge A (castForm (by omega) (wedge (formWedgePow A k) T))) := by
      rw [formWedgePow, castForm_wedge_left, castForm_castForm, cast_assoc,
        castForm_wedge_right, castForm_castForm]
    rw [he]
    have hc := strong_cast (by omega : k + p + 1 = k + 1 + p) _ hp
    simpa only [castForm_castForm] using hc

/-- The actual mixed sum preserves the original cone under wedge with a
strongly positive tail. -/
theorem isStronglyPositive_mixed_sum_wedge (S W : Form E M 2)
    (hS : ∀ x v w, S x ![J x v, J x w] = S x ![v, w])
    (hW : ∀ x v w, W x ![J x v, J x w] = W x ![v, w])
    (hSp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S x ![v, J x v])
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    {p : ℕ} (T : Form E M (2 * p)) (hT : IsStronglyPositive T) (k : ℕ) :
    IsStronglyPositive (castForm (by omega : 2 * k + 2 * p = 2 * (k + p))
      (wedge (mixedPowerSum S W k) T)) := by
  induction k with
  | zero =>
    have ht := strong_cast (Nat.zero_add p).symm T hT
    simpa only [mixedPowerSum, castForm_rfl, one_wedge, castForm_castForm] using ht
  | succ k ih =>
    have h₁ := isStronglyPositive_power_wedge W hW hWp T hT (k + 1)
    have h₂ := NativeMixedPositivity.isStronglyPositive_wedge S hS hSp _ ih
    have he : castForm (by omega : 2 * (k + 1) + 2 * p = 2 * (k + 1 + p))
        (wedge (mixedPowerSum S W (k + 1)) T) =
        castForm (by omega) (wedge (formWedgePow W (k + 1)) T) +
        castForm (by omega : 2 + 2 * (k + p) = 2 * (k + 1 + p))
          (wedge S (castForm (by omega) (wedge (mixedPowerSum S W k) T))) := by
      rw [mixedPowerSum, add_wedge, castForm_add, castForm_wedge_left,
        castForm_castForm, cast_assoc, castForm_wedge_right, castForm_castForm]
    rw [he]
    have h₂' : IsStronglyPositive (castForm (by omega : 2 + 2 * (k + p) = 2 * (k + 1 + p))
        (wedge S (castForm (by omega) (wedge (mixedPowerSum S W k) T)))) := by
      have hc := strong_cast (by omega : k + p + 1 = k + 1 + p) _ h₂
      simpa only [castForm_castForm] using hc
    intro x
    exact (PointedCone.hull ℝ (Set.range fun a : Fin (k + 1 + p) →
      (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) =>
        wedgePow (k + 1 + p) (fun i => elementaryPositive (J x) (a i)))).closure.add_mem
      (h₁ x) (h₂' x)

omit [FiniteDimensional ℂ E] in
private theorem power_smul (c : ℝ) (B : Form E M 2) (k : ℕ) :
    formWedgePow (c • B) k = c^k • formWedgePow B k := by
  induction k with
  | zero => simp only [pow_zero, one_smul, formWedgePow]
  | succ k ih =>
    rw [formWedgePow, ih, smul_wedge, wedge_smul, castForm_smul, castForm_smul,
      smul_smul, pow_succ, mul_comm c]
    rfl

/-- Domination only at x implies domination of every native power paired
with a strongly positive tail at that same point. -/
theorem power_wedge_apply_le {n k p : ℕ} (hdeg : 2 * k + 2 * p = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (B W : Form E M 2)
    (hB : ∀ x v w, B x ![J x v, J x w] = B x ![v, w])
    (hW : ∀ x v w, W x ![J x v, J x w] = W x ![v, w])
    (hBp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < B x ![v, J x v])
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    (T : Form E M (2 * p)) (hT : IsStronglyPositive T) {c : ℝ} (hc : 0 < c)
    (x : M) (hWB : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      W x ![v, J x v] ≤ c * B x ![v, J x v]) :
    castForm hdeg (wedge (formWedgePow W k) T) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) ≤
    c^k * castForm hdeg (wedge (formWedgePow B k) T) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
  cases k with
  | zero => simp only [formWedgePow, pow_zero, one_mul, le_refl]
  | succ k =>
    have hcB : ∀ y v w, (c • B) y ![J y v, J y w] = (c • B) y ![v, w] := by
      intro y v w
      change c * B y ![J y v, J y w] = c * B y ![v, w]
      rw [hB]
    have hcBp : ∀ y (v : TangentSpace 𝓘(ℝ, E) y), v ≠ 0 → 0 < (c • B) y ![v, J y v] :=
      fun y v hv => mul_pos hc (hBp y v hv)
    have htail := isStronglyPositive_mixed_sum_wedge (c • B) W hcB hW hcBp hWp T hT k
    have hpos := PositiveCone.wedge_apply_nonneg_of_cast_mem_stronglyPositiveCone (E := E)
      (J x : E →L[ℝ] E) (fun v => canonicalJ_isComplexI x v)
      (by omega : 2 * k + 2 * p = 2 * (k + p))
      (by omega : 2 + (2 * k + 2 * p) = n * 2) b hb
      ((c • B - W) x) (fun v => by
        change 0 ≤ c * B x ![v, J x v] + (-1) * W x ![v, J x v]
        linarith [hWB v]) (htail x)
    have he : castForm hdeg (wedge (formWedgePow (c • B) (k + 1) - formWedgePow W (k + 1)) T) =
        castForm (by omega) (wedge (c • B - W) (wedge (mixedPowerSum (c • B) W k) T)) := by
      rw [formWedgePow_sub, castForm_wedge_left, castForm_castForm, cast_assoc]
    have hv : 0 ≤ castForm hdeg
        (wedge (formWedgePow (c • B) (k + 1) - formWedgePow W (k + 1)) T) x
        (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
      rw [he]
      exact hpos
    rw [power_smul, sub_eq_add_neg] at hv
    change 0 ≤ castForm hdeg (wedge (c^(k + 1) • formWedgePow B (k + 1) +
      (-1 : ℝ) • formWedgePow W (k + 1)) T) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) at hv
    rw [add_wedge, smul_wedge, smul_wedge, castForm_add, castForm_smul, castForm_smul] at hv
    change 0 ≤ c^(k + 1) * castForm hdeg (wedge (formWedgePow B (k + 1)) T) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) +
      (-1) * castForm hdeg (wedge (formWedgePow W (k + 1)) T) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) at hv
    linarith

/-- The actual metric and compact set produce a local comparison constant
before all powers and positive tails, even on a noncompact regular manifold. -/
theorem exists_local_power_domination (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (W : Form E M 2)
    (hW : ∀ x v w, W x ![J x v, J x w] = W x ![v, w])
    (hWp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < W x ![v, J x v])
    {K : Set M} (hK : IsCompact K) :
    ∃ c : ℝ, And (0 < c) (∀ (n k p : ℕ) (hdeg : 2 * k + 2 * p = n * 2)
      (b : Module.Basis (Fin (n * 2)) ℝ E) (_hb : IsComplexOriented b)
      (T : Form E M (2 * p)) (_hT : IsStronglyPositive T) (x : M) (_hx : x ∈ K),
      castForm hdeg (wedge (formWedgePow W k) T) x
        (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) ≤
      c^k * castForm hdeg (wedge (formWedgePow (canonicalFundamentalForm g) k) T) x
        (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))) := by
  obtain ⟨c, hc, hbound⟩ := Geometry.Tensor.exists_pos_bound_norm_on_compact g
    (twoFormTensor W) hK
  have hB : ∀ x v w, canonicalFundamentalForm g x ![J x v, J x w] =
      canonicalFundamentalForm g x ![v, w] := by
    intro x v w
    simp only [canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w
  have hBp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 →
      0 < canonicalFundamentalForm g x ![v, J x v] := by
    intro x v hv
    rw [canonicalFundamentalForm_apply g hg, hg]
    exact g.pos x v hv
  refine ⟨c, hc, fun n k p hdeg b hb T hT x hx => ?_⟩
  apply power_wedge_apply_le hdeg b hb _ W hB hW hBp hWp T hT hc x
  intro v
  have h := abs_apply_le_norm0S g x 2 (twoFormTensor W x) ![v, J x v]
  rw [twoFormTensor_apply] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hg,
    Real.mul_self_sqrt (metric_inner_self_nonneg g x v)] at h
  have he := (le_abs_self (W x ![v, J x v])).trans (h.trans
    (mul_le_mul_of_nonneg_right (hbound x hx) (metric_inner_self_nonneg g x v)))
  rwa [canonicalFundamentalForm_apply g hg, hg]

end ComplexManifold.LocalPositivePowerComparison
