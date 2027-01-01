/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.WeakDirichlet
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Truncating and comparing decaying vector forcing

For a forcing with exponent `e`, differences of cutoffs at levels `s ≤ t`
vanish on the lower sublevel. In every weaker weighted norm with exponent
`j < e`, the size of the difference decreases like `(a + s)^(j - e)`.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (h : NormalizedSmoothSoliton g f)
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (Set.univ : Set M)

/-- A forcing whose support on each lower potential sublevel is contained in a
compact set. This condition also holds on the punctured regular locus for
forces supported away from all singularities. -/
structure PowerSource (f : C^∞⟮I₄, M; ℝ⟯) where
  /-- The actual smooth tangent forcing. -/
  field : Vec
  /-- Compactness is required only on the support of this forcing. -/
  compactBelow : ∀ t : ℝ, ∃ K : Set M, IsCompact K ∧ ∀ x, f x ≤ t → x ∉ K → field x = 0

namespace PowerSource

instance : CoeFun (PowerSource f) (fun _ => (x : M) → TangentSpace I₄ x) := ⟨fun Q => Q.field⟩

/-- On a normalized complete soliton every smooth forcing is compactly
supported after cutting at any upper potential level. -/
def ofNormalized (Q : Vec) : PowerSource f :=
  ⟨Q, fun t => ⟨{x | f x ≤ t}, h.compact_sublevels t, fun _ ht hx => (hx ht).elim⟩⟩

/-- The compactly supported forcing agreeing with `Q` up to the stated level. -/
def cutoff (Q : PowerSource f) (t : ℝ) : D := by
  let χ := fun x => Real.smoothTransition (t + 1 - f x)
  have hχ : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ χ :=
    Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_const.sub f.contMDiff)
  refine ⟨smoothSmul χ hχ Q.field, ?_⟩
  obtain ⟨K, hK, hsupport⟩ := Q.compactBelow (t + 1)
  refine ⟨K, hK, subset_univ _, ?_⟩
  intro x hx
  change χ x • Q x = 0
  by_cases ht : f x ≤ t + 1
  · rw [hsupport x ht hx, smul_zero]
  · rw [show χ x = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

omit [T3Space M] [SigmaCompactSpace M] in
@[simp] theorem cutoff_apply (Q : PowerSource f) (t : ℝ) (x : M) :
    (cutoff Q t).val x = Real.smoothTransition (t + 1 - f x) • Q x := rfl

omit [T3Space M] [SigmaCompactSpace M] in
theorem cutoff_agrees (Q : PowerSource f) {t : ℝ} {x : M} (hx : f x ≤ t) :
    (cutoff Q t).val x = Q x := by
  rw [cutoff_apply, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

omit [T3Space M] [SigmaCompactSpace M] in
theorem cutoff_norm_le (Q : PowerSource f) (t : ℝ) (x : M) :
    Real.sqrt (g.inner x ((cutoff Q t).val x) ((cutoff Q t).val x)) ≤
      Real.sqrt (g.inner x (Q x) (Q x)) := by
  rw [cutoff_apply, Riemannian.sqrt_inner_smul,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.smoothTransition.le_one _)

omit [T3Space M] [SigmaCompactSpace M] in
/-- Quantitative difference estimate at every pair of cutoff levels. -/
theorem cutoff_difference_decay (Q : PowerSource f) {a B e j s t : ℝ} (hB : 0 ≤ B)
    (hjs : j < e) (hs : 0 < a + s) (hbase : ∀ x, 0 < a + f x) (hst : s ≤ t)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) (x : M) :
    let P := cutoff Q t - cutoff Q s
    Real.sqrt (g.inner x (P.val x) (P.val x)) ≤
      (B * (a + s) ^ (j - e)) * (a + f x) ^ (-j - 1) := by
  have hh : 0 ≤ (B * (a + s) ^ (j - e)) * (a + f x) ^ (-j - 1) :=
    mul_nonneg (mul_nonneg hB (Real.rpow_pos_of_pos hs _).le) (Real.rpow_pos_of_pos (hbase x) _).le
  change Real.sqrt (g.inner x ((cutoff Q t).val x - (cutoff Q s).val x)
    ((cutoff Q t).val x - (cutoff Q s).val x)) ≤ _
  by_cases hx : f x ≤ s
  · rw [cutoff_agrees Q hx, cutoff_agrees Q (hx.trans hst), sub_self]
    simpa using hh
  let χ := fun n : ℝ => Real.smoothTransition (n + 1 - f x)
  have heq : (cutoff Q t).val x - (cutoff Q s).val x = (χ t - χ s) • Q x := by
    rw [cutoff_apply, cutoff_apply, sub_smul]
  have hχ (y : ℝ) : 0 ≤ χ y ∧ χ y ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hc : |χ t - χ s| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ t).1, (hχ s).2],
    by linarith [(hχ t).2, (hχ s).1]⟩
  rw [heq, Riemannian.sqrt_inner_smul]
  refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) hc).trans ((hQ x).trans ?_)
  have hpow := Real.rpow_le_rpow_of_nonpos hs
    (show a + s ≤ a + f x by linarith) (sub_nonpos.mpr hjs.le)
  have hsplit : (a + f x) ^ (-e - 1) = (a + f x) ^ (j - e) * (a + f x) ^ (-j - 1) := by
    rw [← Real.rpow_add (hbase x)]
    congr 1
    ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB)
    (Real.rpow_pos_of_pos (hbase x) _).le

end PowerSource

include h

/-- The compactly supported forcing agreeing with `Q` up to the stated level. -/
def cutoffForcing (Q : Vec) (t : ℝ) : D :=
  (PowerSource.ofNormalized h Q).cutoff t

@[simp] theorem cutoffForcing_apply (Q : Vec) (t : ℝ) (x : M) :
    (cutoffForcing h Q t).val x = Real.smoothTransition (t + 1 - f x) • Q x :=
  rfl

theorem cutoffForcing_agrees (Q : Vec) {t : ℝ} {x : M} (hx : f x ≤ t) :
    (cutoffForcing h Q t).val x = Q x :=
  (PowerSource.ofNormalized h Q).cutoff_agrees hx

theorem cutoffForcing_norm_le (Q : Vec) (t : ℝ) (x : M) :
    Real.sqrt (g.inner x ((cutoffForcing h Q t).val x) ((cutoffForcing h Q t).val x)) ≤
      Real.sqrt (g.inner x (Q x) (Q x)) :=
  (PowerSource.ofNormalized h Q).cutoff_norm_le t x

/-- Quantitative difference estimate at every pair of cutoff levels. -/
theorem cutoffForcing_difference_decay (Q : Vec) {a B e j s t : ℝ} (hB : 0 ≤ B)
    (hjs : j < e) (hs : 0 < a + s) (hbase : ∀ x, 0 < a + f x) (hst : s ≤ t)
    (hQ : ∀ x, Real.sqrt (g.inner x (Q x) (Q x)) ≤ B * (a + f x) ^ (-e - 1)) (x : M) :
    let P := cutoffForcing h Q t - cutoffForcing h Q s
    Real.sqrt (g.inner x (P.val x) (P.val x)) ≤
      (B * (a + s) ^ (j - e)) * (a + f x) ^ (-j - 1) :=
  (PowerSource.ofNormalized h Q).cutoff_difference_decay hB hjs hs hbase hst hQ x
end BryantBlueprint
