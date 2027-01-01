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
# Compactly supported mixed-square bounds on the original manifold

Compact support, rather than compact ambient space, produces the constant.
Positive envelopes control both signs of the actual square and its weighted integral.
-/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace ComplexManifold.CompactMixedSquareBound
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open PotentialCurrent DifferentialGeometry.DifferentialForm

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

/-- Two-sided domination by the actual Hermitian fundamental form, with a
constant derived from compactness rather than assumed as curvature data. -/
theorem exists_compact_real11_domination (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (R : Form E M 2) (hR : ∀ x v w, R x ![J x v, J x w] = R x ![v, w])
    {K : Set M} (hK : IsCompact K) (hRK : VanishesOff R K) :
    ∃ C : ℝ, And (0 < C)
      (And (IsSemipositive11 (C • canonicalFundamentalForm g + R))
        (IsSemipositive11 (C • canonicalFundamentalForm g - R))) := by
  obtain ⟨C, hC, hb⟩ := Geometry.Tensor.exists_pos_bound_norm_on_compact g
    (twoFormTensor R) hK
  have hdiag (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
      |R x ![v, J x v]| ≤ C * g.inner x v v := by
    by_cases hx : x ∈ K
    · have h := abs_apply_le_norm0S g x 2 (twoFormTensor R x) ![v, J x v]
      rw [twoFormTensor_apply] at h
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hg,
        Real.mul_self_sqrt (metric_inner_self_nonneg g x v)] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hb x hx)
        (metric_inner_self_nonneg g x v))
    · rw [hRK x hx]
      change |(0 : ℝ)| ≤ _
      rw [abs_zero]
      exact mul_nonneg hC.le (metric_inner_self_nonneg g x v)
  have hω (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
      canonicalFundamentalForm g x ![J x v, J x w] =
        canonicalFundamentalForm g x ![v, w] := by
    simp only [canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w
  refine ⟨C, hC, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x v w
    change C * canonicalFundamentalForm g x ![J x v, J x w] + R x ![J x v, J x w] =
      C * canonicalFundamentalForm g x ![v, w] + R x ![v, w]
    rw [hω, hR]
  · intro x v
    change 0 ≤ C * canonicalFundamentalForm g x ![v, J x v] + R x ![v, J x v]
    rw [canonicalFundamentalForm_apply g hg, hg]
    linarith [(abs_le.mp (hdiag x v)).1]
  · intro x v w
    simp only [sub_eq_add_neg]
    change C * canonicalFundamentalForm g x ![J x v, J x w] + (-1 : ℝ) * R x ![J x v, J x w] =
      C * canonicalFundamentalForm g x ![v, w] + (-1 : ℝ) * R x ![v, w]
    rw [hω, hR]
  · intro x v
    simp only [sub_eq_add_neg]
    change 0 ≤ C * canonicalFundamentalForm g x ![v, J x v] + (-1 : ℝ) * R x ![v, J x v]
    rw [canonicalFundamentalForm_apply g hg, hg]
    linarith [(abs_le.mp (hdiag x v)).2]


omit [FiniteDimensional ℂ E] in
private theorem semipositive_of_positive (A : Form E M 2)
    (hA : ∀ x v w, A x ![J x v, J x w] = A x ![v, w])
    (hp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < A x ![v, J x v]) :
    IsSemipositive11 A := by
  refine ⟨hA, fun x v => ?_⟩
  by_cases hv : v = 0
  · subst v
    have hz : A x ![0, J x 0] = 0 := by
      exact (A x).map_coord_zero 0 (by simp)
    rw [hz]
  · exact (hp x v hv).le

private theorem two_wedge_nonneg {n p : ℕ} (hdeg : 2 + (2 + 2 * p) = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (A B : Form E M 2) (hA : IsSemipositive11 A)
    (hB : ∀ x v w, B x ![J x v, J x w] = B x ![v, w])
    (hp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < B x ![v, J x v])
    (T : Form E M (2 * p)) (hT : IsStronglyPositive T) (x : M) :
    0 ≤ castForm hdeg (wedge A (wedge B T)) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
  have hn : n = p + 2 := by omega
  subst n
  exact PositiveCone.wedge_apply_nonneg_of_isSemipositive11
    (by omega) b hb hA (by omega)
    (NativeMixedPositivity.isStronglyPositive_wedge B hB hp T hT) x

/-- Both signs of the actual mixed square are controlled by the background
square. Positivity of the signed two-form is not assumed. -/
theorem abs_square_wedge_apply_le {n p : ℕ} (hdeg : 2 + (2 + 2 * p) = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (B R : Form E M 2)
    (hB : ∀ x v w, B x ![J x v, J x w] = B x ![v, w])
    (hBp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < B x ![v, J x v])
    {c : ℝ} (hplus : IsSemipositive11 (c • B + R))
    (hminus : IsSemipositive11 (c • B - R))
    (T : Form E M (2 * p)) (hT : IsStronglyPositive T) (x : M) :
    |castForm hdeg (wedge R (wedge R T)) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))| ≤
    (c + 1)^2 * castForm hdeg (wedge B (wedge B T)) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
  let F : Form E M 2 := (c + 1) • B + R
  let G : Form E M 2 := (c + 1) • B + (-1 : ℝ) • R
  have hR (y : M) (v w : TangentSpace 𝓘(ℝ, E) y) :
      R y ![J y v, J y w] = R y ![v, w] := by
    have h := hplus.1 y v w
    change c * B y ![J y v, J y w] + R y ![J y v, J y w] =
      c * B y ![v, w] + R y ![v, w] at h
    rw [hB] at h
    linarith
  have hF : ∀ y v w, F y ![J y v, J y w] = F y ![v, w] := by
    intro y v w
    change (c + 1) * B y ![J y v, J y w] + R y ![J y v, J y w] =
      (c + 1) * B y ![v, w] + R y ![v, w]
    rw [hB, hR]
  have hG : ∀ y v w, G y ![J y v, J y w] = G y ![v, w] := by
    intro y v w
    change (c + 1) * B y ![J y v, J y w] + (-1) * R y ![J y v, J y w] =
      (c + 1) * B y ![v, w] + (-1) * R y ![v, w]
    rw [hB, hR]
  have hFp : ∀ y (v : TangentSpace 𝓘(ℝ, E) y), v ≠ 0 → 0 < F y ![v, J y v] := by
    intro y v hv
    have h := hplus.2 y v
    change 0 ≤ c * B y ![v, J y v] + R y ![v, J y v] at h
    change 0 < (c + 1) * B y ![v, J y v] + R y ![v, J y v]
    linarith [hBp y v hv]
  have hGp : ∀ y (v : TangentSpace 𝓘(ℝ, E) y), v ≠ 0 → 0 < G y ![v, J y v] := by
    intro y v hv
    have h := hminus.2 y v
    change 0 ≤ c * B y ![v, J y v] + (-1) * R y ![v, J y v] at h
    change 0 < (c + 1) * B y ![v, J y v] + (-1) * R y ![v, J y v]
    linarith [hBp y v hv]
  have hFF := two_wedge_nonneg hdeg b hb F F (semipositive_of_positive F hF hFp)
    hF hFp T hT x
  have hGG := two_wedge_nonneg hdeg b hb G G (semipositive_of_positive G hG hGp)
    hG hGp T hT x
  have hFG := two_wedge_nonneg hdeg b hb F G (semipositive_of_positive F hF hFp)
    hG hGp T hT x
  have hGF := two_wedge_nonneg hdeg b hb G F (semipositive_of_positive G hG hGp)
    hF hFp T hT x
  simp only [F, G, add_wedge, wedge_add, smul_wedge, wedge_smul,
    castForm_add, castForm_smul] at hFF hGG hFG hGF
  let Q (A D : Form E M 2) : ℝ := castForm hdeg (wedge A (wedge D T)) x
    (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
  change 0 ≤ (c + 1) * ((c + 1) * Q B B + Q R B) + ((c + 1) * Q B R + Q R R) at hFF
  change 0 ≤ (c + 1) * ((c + 1) * Q B B + (-1) * Q R B) +
    (-1) * ((c + 1) * Q B R + (-1) * Q R R) at hGG
  change 0 ≤ (c + 1) * ((c + 1) * Q B B + Q R B) +
    (-1) * ((c + 1) * Q B R + Q R R) at hFG
  change 0 ≤ (c + 1) * ((c + 1) * Q B B + (-1) * Q R B) +
    ((c + 1) * Q B R + (-1) * Q R R) at hGF
  change |Q R R| ≤ (c + 1)^2 * Q B B
  exact abs_le.mpr ⟨by nlinarith [hFF, hGG], by nlinarith [hFG, hGF]⟩

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [SecondCountableTopology M]

/-- One constant before all mixed tails and potential errors. Only the scalar
error on the compact support of the signed form enters the original integral. -/
theorem exists_uniform_weighted_square_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (R : Form E M 2) (hR : ∀ x v w, R x ![J x v, J x w] = R x ![v, w])
    {K : Set M} (hK : IsCompact K) (hRK : VanishesOff R K) :
    ∃ C : ℝ, And (0 < C) (∀ (n p : ℕ) (hdeg : 2 + (2 + 2 * p) = n * 2)
      (b : Module.Basis (Fin (n * 2)) ℝ E) (_hb : IsComplexOriented b)
      (T : Form E M (2 * p)) (_hT : IsStronglyPositive T)
      (u χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (_ha : 0 ≤ a)
      (_hχ : ∀ x, 0 ≤ χ x) (_hχc : HasCompactSupport (χ : M → ℝ))
      (_hu : ∀ x ∈ K, |u x| ≤ a * χ x),
      |topIntegral b (castForm hdeg (u • wedge R (wedge R T)))| ≤
        a * C * topIntegral b (castForm hdeg
          (χ • wedge (canonicalFundamentalForm g) (wedge (canonicalFundamentalForm g) T)))) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨c, hc, hplus, hminus⟩ := exists_compact_real11_domination g hg R hR hK hRK
  let C : ℝ := (c + 1)^2
  have hC : 0 < C := sq_pos_of_pos (by linarith)
  refine ⟨C, hC, ?_⟩
  intro n p hdeg b hb T hT u χ a ha hχ hχc hu
  let B := canonicalFundamentalForm g
  have hB : ∀ x v w, B x ![J x v, J x w] = B x ![v, w] := by
    intro x v w
    simp only [B, canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w
  have hBp : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < B x ![v, J x v] := by
    intro x v hv
    rw [show B = canonicalFundamentalForm g from rfl, canonicalFundamentalForm_apply g hg, hg]
    exact g.pos x v hv
  let A := castForm hdeg (u • wedge R (wedge R T))
  let H := castForm hdeg (χ • wedge B (wedge B T))
  have hAK : VanishesOff A K := by
    intro x hx
    have hzero := PositivityStokes.vanishesOff_wedge_left hRK (wedge R T) x hx
    apply ContinuousAlternatingMap.ext
    intro v
    change u x * (wedge R (wedge R T) x) (v ∘ (finCongr hdeg)) = 0
    rw [hzero]
    simp
  have hHK : VanishesOff H (tsupport (χ : M → ℝ)) := by
    intro x hx
    apply ContinuousAlternatingMap.ext
    intro v
    change χ x * (wedge B (wedge B T) x) (v ∘ (finCongr hdeg)) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hBB (x : M) : 0 ≤ castForm hdeg (wedge B (wedge B T)) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) :=
    two_wedge_nonneg hdeg b hb B B (semipositive_of_positive B hB hBp) hB hBp T hT x
  have habs (x : M) : |A x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))| ≤
      a * C * H x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
    let r := castForm hdeg (wedge R (wedge R T)) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
    let q := castForm hdeg (wedge B (wedge B T)) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
    by_cases hx : x ∈ K
    · have hr : |r| ≤ C * q := abs_square_wedge_apply_le hdeg b hb B R hB hBp
        hplus hminus T hT x
      change |u x * r| ≤ a * C * (χ x * q)
      rw [abs_mul]
      calc
        _ ≤ |u x| * (C * q) := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
        _ ≤ (a * χ x) * (C * q) := mul_le_mul_of_nonneg_right (hu x hx)
          (mul_nonneg hC.le (hBB x))
        _ = _ := by ring
    · rw [hAK x hx]
      change |(0 : ℝ)| ≤ a * C * (χ x * q)
      rw [abs_zero]
      exact mul_nonneg (mul_nonneg ha hC.le) (mul_nonneg (hχ x) (hBB x))
  have hp := PositiveIntegral.topIntegral_nonneg_of_apply_nonneg b ((a * C) • H + A)
    (fun x => by
      change 0 ≤ (a * C) * H x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) +
        A x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
      linarith [(abs_le.mp (habs x)).1])
  have hm := PositiveIntegral.topIntegral_nonneg_of_apply_nonneg b ((a * C) • H + -A)
    (fun x => by
      change 0 ≤ (a * C) * H x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) +
        (-1) * A x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
      linarith [(abs_le.mp (habs x)).2])
  rw [topIntegral_add b _ _ hχc hK (hHK.smul (a * C)) hAK, topIntegral_smul] at hp
  rw [topIntegral_add b _ _ hχc hK (hHK.smul (a * C)) hAK.neg, topIntegral_smul,
    topIntegral_neg_form] at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ComplexManifold.CompactMixedSquareBound
