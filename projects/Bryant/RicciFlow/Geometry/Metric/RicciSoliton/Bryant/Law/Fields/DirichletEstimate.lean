/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.VectorPairing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DriftMaximum
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawCorrection
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PotentialBarrier
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # An exhaustion-independent pointwise bound for vector Dirichlet corrections

Zhao–Zhu, *Rigidity of the Bryant Ricci soliton*, Lemma 3.2, apply a scalar
comparison to the size of a vector solution. Here the comparison is applied
to the smooth squared norm at a maximum of its ratio to a positive barrier.
This avoids differentiating the vector norm at a zero of the section.
-/

noncomputable section
open Bundle Filter Set Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NeZero (Module.finrank ℝ E)]

local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- Pointwise Dirichlet estimate for the rough drift Laplacian acting on tangent
fields. The scalar supersolution is the square of the target weight. -/
theorem vector_dirichlet_barrier (g : SmoothRiemannianMetric I M)
    (p f b : C^∞⟮I, M; ℝ⟯) (V : Vec) {t B : ℝ}
    (hc : IsCompact {x : M | f x ≤ t}) (hB : 0 ≤ B)
    {r w : M → ℝ} (hr : Continuous r) (hrpos : ∀ x, 0 < r x)
    (hb : ∀ x, b x = (r x) ^ 2)
    (hw : ∀ x, f x < t → 0 < w x)
    (hΔ : ∀ x, f x < t → w x * (r x) ^ 2 ≤ -weightedLaplacian g p b x)
    (hQ : ∀ x, f x < t →
      Real.sqrt (g.inner x (weightedVectorLaplacian g p V x) (weightedVectorLaplacian g p V x))
        ≤ B * w x * r x)
    (hbd : ∀ x, f x = t → V x = 0) (x : M) (hx : f x ≤ t) :
    Real.sqrt (g.inner x (V x) (V x)) ≤ 2 * B * r x := by
  let q := vectorPairing g V V
  let S := {z : M | f z ≤ t}
  let G := fun z : M => Real.sqrt (q z) / r z
  have hG : Continuous G := q.contMDiff.continuous.sqrt.div hr fun z => (hrpos z).ne'
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn (show S.Nonempty from ⟨x, hx⟩) hG.continuousOn
  let k := G y
  have hk : 0 ≤ k := div_nonneg (Real.sqrt_nonneg _) (hrpos y).le
  have hle (z : M) (hz : z ∈ S) : Real.sqrt (q z) ≤ k * r z :=
    (div_le_iff₀ (hrpos z)).mp (hmax hz)
  have hcontact : Real.sqrt (q y) = k * r y := (div_mul_cancel₀ _ (hrpos y).ne').symm
  have hrange : k ≤ 2 * B := by
    by_contra! hlarge
    have hkp : 0 < k := by linarith
    have hfy : f y < t := lt_of_le_of_ne (show f y ≤ t from hy) fun he => by
      have hz : q y = 0 := by simp [q, vectorPairing, hbd y he]
      rw [hz, Real.sqrt_zero] at hcontact
      exact (mul_pos hkp (hrpos y)).ne' hcontact.symm
    have hnb : S ∈ 𝓝 y :=
      ((f.contMDiff y).continuousAt.eventually_lt_const hfy).mono (fun z hz => hz.le)
    have hq (z : M) := Real.sq_sqrt (show 0 ≤ q z from metric_inner_self_nonneg g z _)
    let F := q + (-(k^2)) • b
    have hF : IsLocalMax (F : M → ℝ) y := by
      filter_upwards [hnb] with z hz
      change q z + -(k^2) * b z ≤ q y + -(k^2) * b y
      rw [hb z, hb y]
      have hz' := mul_self_le_mul_self (Real.sqrt_nonneg (q z)) (hle z hz)
      nlinarith only [hz', hq z, hq y, congrArg (fun s : ℝ => s ^ 2) hcontact]
    have hLE := weightedLaplacian_nonpos_of_localMax g p F hF
    change weightedLaplacian g p (q + (-(k^2)) • b) y ≤ 0 at hLE
    rw [weightedLaplacian_add, weightedLaplacian_const_smul,
      show q = vectorPairing g V V from rfl, weightedLaplacian_vectorPairing,
      g.symm y (V y) (weightedVectorLaplacian g p V y)] at hLE
    have hgrad : 0 ≤ vectorDerivativePairing g V V y :=
      Finset.sum_nonneg fun i _ => metric_inner_self_nonneg g y _
    let Q := weightedVectorLaplacian g p V y
    have hinner := (neg_abs_le (g.inner y Q (V y)))
    have hcs := Riemannian.abs_inner_le_sqrt_mul_sqrt g y Q (V y)
    have hest := mul_le_mul_of_nonneg_right (hQ y hfy) (Real.sqrt_nonneg (q y))
    change |g.inner y Q (V y)| ≤ Real.sqrt (g.inner y Q Q) * Real.sqrt (q y) at hcs
    change Real.sqrt (g.inner y Q Q) * Real.sqrt (q y) ≤ _ at hest
    rw [hcontact] at hest hcs
    have hineq := mul_le_mul_of_nonneg_left (hΔ y hfy) (sq_nonneg k)
    have hneg := mul_pos (sub_pos.mpr hlarge)
      (mul_pos hkp (mul_pos (hw y hfy) (sq_pos_of_pos (hrpos y))))
    dsimp only [Q] at hinner hcs hest
    nlinarith only [hLE, hgrad, hinner, hcs, hest, hineq, hneg]
  exact (hle x hx).trans (mul_le_mul_of_nonneg_right hrange (hrpos x).le)

end General

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- A correction with zero Dirichlet data and forcing of order `(a+f)^(-1-e)` has
size at most `(2B/e)(a+f)^(-e)`. The constant is independent of the exhaustion level. -/
theorem NormalizedSmoothSoliton.vector_dirichlet_decay (h : NormalizedSmoothSoliton g f)
    (V : Vec) {e a B t : ℝ} (he : 0 < e) (ha : 2 * (1 + 2 * e) ≤ a) (hB : 0 ≤ B)
    (hQ : ∀ y, f y < t →
      Real.sqrt (g.inner y (weightedVectorLaplacian g (-f) V y)
        (weightedVectorLaplacian g (-f) V y)) ≤ B * (a + f y) ^ (-e - 1))
    (hbd : ∀ y, f y = t → V y = 0) (x : M) (hx : f x ≤ t) :
    Real.sqrt (g.inner x (V x) (V x)) ≤ (2 * B / e) * (a + f x) ^ (-e) := by
  let d := fun y : M => a + f y
  let r := fun y : M => (d y)^(-e)
  let w := fun y : M => e / d y
  have hd (y : M) : 0 < d y := by
    dsimp [d]
    linarith [h.toChart.potential_nonneg y]
  obtain ⟨b, hb, hΔ⟩ := h.toChart.exists_power_barrier (mul_pos two_pos he) ha
  have hr2 (y : M) : r y ^ 2 = (d y) ^ (-(2 * e)) := by
    dsimp [r]
    rw [sq, ← Real.rpow_add (hd y)]
    congr 1
    ring
  have hd' (y : M) (q : ℝ) : (d y) ^ (q - 1) = (d y)^q / d y := by
    rw [Real.rpow_sub (hd y), Real.rpow_one]
  have hr : Continuous r := (continuous_const.add f.contMDiff.continuous).rpow_const
    (fun y => Or.inl (hd y).ne')
  have hbar := vector_dirichlet_barrier g (-f) f b V (h.compact_sublevels t)
    (div_nonneg hB he.le) hr (fun y => Real.rpow_pos_of_pos (hd y) _)
    (fun y => (hb y).trans (hr2 y).symm)
    (w := w) (fun y _ => div_pos he (hd y)) (fun y _ => ?_) (fun y hy => ?_) hbd x hx
  · convert hbar using 1
    dsimp [r, d]
    ring
  · rw [hr2]
    have hΔy := hΔ y
    change (2 * e)/2 * (d y) ^ (-(2 * e) - 1) ≤ _ at hΔy
    rw [hd'] at hΔy
    convert hΔy using 1
    dsimp only [w]
    ring
  · have hQy := hQ y hy
    change _ ≤ B * (d y) ^ (-e - 1) at hQy
    rw [hd'] at hQy
    dsimp only [w, r]
    convert hQy using 1
    field_simp

end BryantBlueprint
