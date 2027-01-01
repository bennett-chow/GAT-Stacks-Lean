/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRicciTruncation
import OriginalHeatUntilSources

/-! # Physical Ricci forcing and the vanishing endpoint trial -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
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
local notation "II" => 𝓘(ℝ, E)

/-- On the original complex locus the quadratic test only loses half the real dimension. -/
def nativeRicciQuadraticContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s b d B N : ℝ, s < b → b < d → 0 ≤ B → 0 < N → Ico s d ⊆ D.regular →
    (∀ t ∈ Ico s d, ∀ x, -B ≤ S.scalar t x) →
    let g := S.family.metric
    let F := fun t x => S.scalar t x + B
    let β := fun t x => N / (N + F t x)
    let m : ℝ := Module.finrank ℝ E
    ∃ U Y : ℝ → C^∞⟮II, M; ℝ⟯, nativeBoundedTrial s b d U ∧ nativeBoundedTrial s b d Y ∧
      (∀ t ∈ Ico s d, ∀ x, U t x = β t x * F t x ∧ U t x ∈ Icc (0 : ℝ) N ∧
        Y t x = (b - t) ^ 2 * (U t x - B)) ∧
      (∀ t ∈ Ioo s d, ∀ x, 2 * (β t x) ^ 2 * tensorSq (g t) (ricciBilinear (g t)) x ≤
        deriv (fun r => U r x) t - ΔG (g t) (U t) x) ∧
      ∀ t ∈ Ioc s b, ∀ x, -m / 2 ≤ deriv (fun r => Y r x) t - ΔG (g t) (Y t) x

open Tensor0SBundle
open private frozen_scalar from RicciFlow.Geometry.Flow.RicciFlow.NativeFrozenPotential
open private ricci_square from RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletEnergyLimit
open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison

omit [SigmaCompactSpace M] in
private lemma real_trace_bound (g : SmoothRiemannianMetric II M) (x : M) :
    metricScalarAt g x ^ 2 ≤ (Module.finrank ℝ E : ℝ) * tensorSq g (ricciBilinear g) x := by
  let e := smoothOrthoFrameBasis g x
  have ho : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal g x i j
  rw [frozen_scalar g x e ho]
  have h := trace_sq_le_card_mul_sum_sq_two (fun i j => metricRicciAt g x (vec2 (e i) (e j)))
  simp only [Fintype.card_fin, pow_two, metricRicciAt_apply_eq_ricciTensor] at h ⊢
  exact h

private lemma quadratic_sign {m q B β R A u P : ℝ}
    (hm : 0 ≤ m) (hq : 0 ≤ q) (hB : 0 ≤ B) (hβ : β ≤ 1)
    (hu : u = β * (R + B)) (ha : 0 ≤ A) (hr : R ^ 2 ≤ m * A)
    (hp : 2 * β ^ 2 * A ≤ P) :
    -m / 2 ≤ q ^ 2 * P - 2 * q * (u - B) := by
  have h1 : u - B ≤ β * R := by
    rw [hu, mul_add]
    linarith only [mul_le_mul_of_nonneg_right hβ hB]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hq)
  have h3 := mul_le_mul_of_nonneg_left hp (sq_nonneg q)
  refine le_trans ?_ (sub_le_sub h3 h2)
  rcases hm.eq_or_lt with hz | hm'
  · rw [← hz, zero_mul] at hr
    have hR : R = 0 := by nlinarith only [hr]
    rw [← hz, hR, mul_zero, mul_zero, sub_zero, neg_zero, zero_div]
    positivity
  apply le_of_mul_le_mul_left _ hm'
  linear_combination 2 * (q * β) ^ 2 * hr + 2 * sq_nonneg (q * β * R - m / 2)

local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [T2Space M] [SigmaCompactSpace M] in
private lemma weighted_rate (g : SmoothRiemannianMetric II M)
    (U : ℝ → Sc) (b B t : ℝ) (x : M)
    (hu : HasDerivAt (fun r => U r x) (deriv (fun r => U r x) t) t) :
    let Y : ℝ → Sc := fun r => (b - r) ^ 2 • (U r + ContMDiffMap.const (-B))
    deriv (fun r => Y r x) t - ΔG g (Y t) x =
      (b - t) ^ 2 * (deriv (fun r => U r x) t - ΔG g (U t) x) - 2 * (b - t) * (U t x - B) := by
  intro Y
  have hd := (((hasDerivAt_id' t).const_sub b).pow 2).mul (hu.add_const (-B))
  change deriv (fun r => (b - r) ^ 2 * (U r x + -B)) t - ΔG g (Y t) x = _
  unfold Y
  have he := hd.deriv
  change deriv (fun r => (b - r) ^ 2 * (U r x + -B)) t = _ at he
  rw [he, laplace_scale, Δ_g_add, Δ_g_const]
  norm_num [Pi.pow_apply]
  ring

omit [SigmaCompactSpace M] in
/-- The real trace square controls the signed time cross term, also for negative R. -/
theorem native_ricci_quadratic {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeRicciQuadraticContract S := by
  intro hS s b d B N hs hb hB hN hr hl g F β m
  obtain ⟨U, hU, he, hp⟩ := native_ricci_truncation S hS s b d B N hs hb hN hr hl
  let Y : ℝ → Sc := fun r => (b - r) ^ 2 • (U r + ContMDiffMap.const (-B))
  have hv (t : ℝ) (x : M) : Y t x = (b - t) ^ 2 * (U t x - B) := by
    rw [sub_eq_add_neg (U t x)]
    rfl
  have hY : nativeBoundedTrial s b d Y := by
    refine ⟨?_, ?_, (b - s) ^ 2 * (N + B), ?_⟩
    · exact ((continuousOn_const.sub continuous_fst.continuousOn).pow 2).mul
        (hU.1.add continuousOn_const)
    · exact ((contMDiffOn_const.sub contMDiff_fst.contMDiffOn).pow 2).mul
        (hU.2.1.add contMDiffOn_const)
    intro t ht x
    have hx := (he t ⟨ht.1, ht.2.trans_lt hb⟩ x).2
    rw [hv, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left ht.1 b) 2)
      ((abs_sub _ _).trans (add_le_add ((abs_of_nonneg hx.1).le.trans hx.2)
        (abs_of_nonneg hB).le)) (abs_nonneg _) (sq_nonneg _)
  have hcost (t) (ht : t ∈ Ioo s d) (x : M) :
      2 * (β t x) ^ 2 * tensorSq (g t) (ricciBilinear (g t)) x ≤
        deriv (fun r => U r x) t - ΔG (g t) (U t) x := by
    rw [← ricci_square]
    exact hp t ht x
  refine ⟨U, Y, hU, hY, fun t ht x => ⟨(he t ht x).1, (he t ht x).2, hv t x⟩, hcost, ?_⟩
  intro t ht x
  have htd : t ∈ Ioo s d := ⟨ht.1, ht.2.trans_lt hb⟩
  have htc := Ioo_subset_Ico_self htd
  have hF : 0 ≤ F t x := by unfold F; linarith [hl t htc x]
  have hβ : β t x ≤ 1 := (div_le_one (add_pos_of_pos_of_nonneg hN hF)).mpr
    (le_add_of_nonneg_right hF)
  rw [weighted_rate (g t) U b B t x (heat_slice_dt isOpen_Ioo hU.2.1 htd x)]
  exact quadratic_sign (by unfold m; positivity) (sub_nonneg.mpr ht.2) hB hβ
    (he t htc x).1 (tensorSq_nonneg _ _ _) (real_trace_bound (g t) x) (hcost t htd x)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_ricci_quadratic))

end DifferentialGeometry.PDE.RicciFlow
end
