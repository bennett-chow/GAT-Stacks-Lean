/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CompactMixedSquareBound
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compact signed mixed tests and smooth localization

The original signed leading form is controlled by actual metric envelopes.
Compact support justifies integration and a smooth localization is produced.
-/
noncomputable section
open Bundle Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open ComplexManifold.PotentialCurrent
open scoped Manifold ContDiff Topology
namespace ComplexManifold.CompactMixedLinearBound
universe uE uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
attribute [local instance] ComplexManifold.realIsManifold

/-- A genuine compact smooth localization on the original manifold. -/
theorem exists_compact_cutoff {K : Set M} (hK : IsCompact K) :
    ∃ χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, And (HasCompactSupport (χ : M → ℝ))
      (And (∀ x, χ x ∈ Icc (0 : ℝ) 1) (EqOn (χ : M → ℝ) (fun _ => 1) K)) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨χ, hχone, hχzero, hχ⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) hK.isClosed hKL (n := (⊤ : ℕ∞))
  refine ⟨χ, hL.of_isClosed_subset (isClosed_tsupport _) ?_, hχ, ?_⟩
  · apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra hxL
    exact hx (hχzero x hxL)
  · intro x hx
    exact hχone.self_of_nhdsSet x hx

omit [FiniteDimensional ℂ E] [T2Space M] [SecondCountableTopology M] in
private theorem strong_cast {p q : ℕ} (h : p = q) (T : Form E M (2 * p))
    (hT : IsStronglyPositive T) :
    IsStronglyPositive (castForm (congrArg (fun r => 2 * r) h) T) := by
  subst q
  simpa only [castForm_rfl] using hT

omit [T2Space M] [SecondCountableTopology M] in
private theorem wedge_nonneg {n p : ℕ} (hdeg : 2 + 2 * p = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (A : Form E M 2) (hA : IsSemipositive11 A)
    (T : Form E M (2 * p)) (hT : IsStronglyPositive T) (x : M) :
    0 ≤ castForm hdeg (wedge A T) x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
  exact PositiveCone.wedge_apply_nonneg_of_isSemipositive11 (m := 2 * p) (by omega)
    b hb hA (by omega) (strong_cast (by omega : p = n - 1) T hT) x

omit [T2Space M] [SecondCountableTopology M] in
private theorem abs_wedge_le {n p : ℕ} (hdeg : 2 + 2 * p = n * 2)
    (b : Module.Basis (Fin (n * 2)) ℝ E) (hb : IsComplexOriented b)
    (B R : Form E M 2) {c : ℝ}
    (hplus : IsSemipositive11 (c • B + R)) (hminus : IsSemipositive11 (c • B - R))
    (T : Form E M (2 * p)) (hT : IsStronglyPositive T) (x : M) :
    |castForm hdeg (wedge R T) x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))| ≤
      c * castForm hdeg (wedge B T) x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
  have hp := wedge_nonneg hdeg b hb _ hplus T hT x
  have hm := wedge_nonneg hdeg b hb _ hminus T hT x
  rw [add_wedge, castForm_add, smul_wedge, castForm_smul] at hp
  rw [sub_eq_add_neg] at hm
  change 0 ≤ castForm hdeg (wedge (c • B + (-1 : ℝ) • R) T) x _ at hm
  rw [add_wedge, castForm_add, smul_wedge, smul_wedge, castForm_smul, castForm_smul] at hm
  change 0 ≤ c * castForm hdeg (wedge B T) x _ + castForm hdeg (wedge R T) x _ at hp
  change 0 ≤ c * castForm hdeg (wedge B T) x _ + (-1) * castForm hdeg (wedge R T) x _ at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [MeasurableSpace E] [BorelSpace E]
/-- One constant before all mixed tails and potential errors. Only the scalar
error on the compact support of the signed form enters the original integral. -/
theorem exists_uniform_weighted_linear_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (R : Form E M 2) (hR : ∀ x v w, R x ![J x v, J x w] = R x ![v, w])
    {K : Set M} (hK : IsCompact K) (hRK : VanishesOff R K) :
    ∃ C : ℝ, And (0 < C) (∀ (n p : ℕ) (hdeg : 2 + 2 * p = n * 2)
      (b : Module.Basis (Fin (n * 2)) ℝ E) (_hb : IsComplexOriented b)
      (T : Form E M (2 * p)) (_hT : IsStronglyPositive T)
      (u χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (a : ℝ) (_ha : 0 ≤ a)
      (_hχ : ∀ x, 0 ≤ χ x) (_hχc : HasCompactSupport (χ : M → ℝ))
      (_hu : ∀ x ∈ K, |u x| ≤ a * χ x),
      |topIntegral b (castForm hdeg (u • wedge R T))| ≤
        a * C * topIntegral b (castForm hdeg
          (χ • wedge (canonicalFundamentalForm g) T))) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  obtain ⟨c, hc, hplus, hminus⟩ :=
    CompactMixedSquareBound.exists_compact_real11_domination g hg R hR hK hRK
  let C : ℝ := c
  have hC : 0 < C := hc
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
  let A := castForm hdeg (u • wedge R T)
  let H := castForm hdeg (χ • wedge B T)
  have hAK : VanishesOff A K := by
    intro x hx
    have hzero := PositivityStokes.vanishesOff_wedge_left hRK T x hx
    apply ContinuousAlternatingMap.ext
    intro v
    change u x * (wedge R T x) (v ∘ (finCongr hdeg)) = 0
    rw [hzero]
    simp
  have hHK : VanishesOff H (tsupport (χ : M → ℝ)) := by
    intro x hx
    apply ContinuousAlternatingMap.ext
    intro v
    change χ x * (wedge B T x) (v ∘ (finCongr hdeg)) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hsemi : IsSemipositive11 B := ⟨hB, fun x v => by
    by_cases hv : v = 0
    · subst v
      rw [(B x).map_coord_zero 0 (by simp)]
    · exact (hBp x v hv).le⟩
  have hBB (x : M) : 0 ≤ castForm hdeg (wedge B T) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := wedge_nonneg hdeg b hb B hsemi T hT x
  have habs (x : M) : |A x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))| ≤
      a * C * H x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) := by
    let r := castForm hdeg (wedge R T) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
    let q := castForm hdeg (wedge B T) x
      (fun i => (b i : TangentSpace 𝓘(ℝ, E) x))
    by_cases hx : x ∈ K
    · have hr : |r| ≤ C * q := abs_wedge_le hdeg b hb B R hplus hminus T hT x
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

end ComplexManifold.CompactMixedLinearBound
