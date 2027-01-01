/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.IsometricOverlap
import DifferentialGeometry.Analysis.Calculus.MapConvergence.DerivativeBounds

/-! # Smooth stability of chart transitions under convergence of metric coefficients -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Form" => E →L[ℝ] E →L[ℝ] ℝ

private theorem eventually_quadratic_comparable {D : Set E} {T : Set E}
    (hT : IsCompact T) (hTD : T ⊆ D) {B : ℕ → E → Form} {b : E → Form}
    (hc : MapCInfConvergenceOnCompacts D B b)
    (hb : ∀ x ∈ T, ∀ v : E, 3 / 4 * ‖v‖ ^ 2 ≤ b x v v ∧ b x v v ≤ 3 / 2 * ‖v‖ ^ 2) :
    ∀ᶠ n in atTop, ∀ x ∈ T, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B n x v v ∧ B n x v v ≤ 2 * ‖v‖ ^ 2 := by
  have hh := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_of_cPConvergence (hc T hT hTD 0)) (1 / 4) (by norm_num)
  filter_upwards [hh] with n hn
  intro x hx v
  have hd : ‖b x - B n x‖ ≤ 1 / 4 := by
    simpa only [dist_eq_norm] using (hn x hx).le
  have hdiff := ((b x - B n x).le_opNorm₂ v v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (norm_nonneg v)) (norm_nonneg v))
  change |b x v v - B n x v v| ≤ _ at hdiff
  obtain ⟨hl, hu⟩ := abs_le.mp hdiff
  obtain ⟨hb₁, hb₂⟩ := hb x hx v
  constructor <;> nlinarith [sq_nonneg ‖v‖]

variable [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Convergence of the two metric coefficient fields, together with uniform
ellipticity for their limits on buffered boxes, suffices for smooth convergence
of eventually isometric transitions. No stage derivative estimates are assumed. -/
theorem mapCInf_isometric_overlaps_of_metric_limits
    {B C : ℕ → E → Form} {b c : E → Form} {f : ℕ → E → E} {f₀ : E → E}
    {D G U V T S : Set E} (hD : IsOpen D) (hG : IsOpen G) (hU : IsOpen U) (hV : IsOpen V)
    (hT : IsCompact T) (hUT : U ⊆ T) (hTD : T ⊆ D)
    (hS : IsCompact S) (hVS : V ⊆ S) (hSG : S ⊆ G)
    (hB : ∀ n, ContDiffOn ℝ ∞ (B n) D) (hb : ContDiffOn ℝ ∞ b D)
    (hC : ∀ n, ContDiffOn ℝ ∞ (C n) G) (hc : ContDiffOn ℝ ∞ c G)
    (hbc : MapCInfConvergenceOnCompacts D B b) (hcc : MapCInfConvergenceOnCompacts G C c)
    (heB : ∀ x ∈ T, ∀ v : E, 3 / 4 * ‖v‖ ^ 2 ≤ b x v v ∧ b x v v ≤ 3 / 2 * ‖v‖ ^ 2)
    (heC : ∀ y ∈ S, ∀ v : E, 3 / 4 * ‖v‖ ^ 2 ≤ c y v v ∧ c y v v ≤ 3 / 2 * ‖v‖ ^ 2)
    (hsym : ∀ n, ∀ y ∈ V, ∀ v w : E, C n y v w = C n y w v)
    (hiso : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U ∧ MapsTo (f n) U V ∧
      ∀ x ∈ U, ∀ v w : E, B n x v w =
        C n (f n x) (fderiv ℝ (f n) x v) (fderiv ℝ (f n) x w))
    (hv : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    MapCInfConvergenceOnCompacts U f f₀ := by
  obtain ⟨A, hA, hAb⟩ := MapCInfConvergenceOnCompacts.exists_iteratedFDeriv_bound
    hD hB hb hbc hT hTD
  obtain ⟨Z, hZ, hZc⟩ := MapCInfConvergenceOnCompacts.exists_iteratedFDeriv_bound
    hG hC hc hcc hS hSG
  obtain ⟨Bnd, hBnd⟩ := hS.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hiso.and
    (eventually_quadratic_comparable hT hTD hbc heB)).and
      (eventually_quadratic_comparable hS hSG hcc heC))
  let k (i : ℕ) := i + N
  have hk (i) : N ≤ k i := Nat.le_add_left N i
  have hf := mapCInf_isometric_overlaps (fun i => B (k i)) (fun i => C (k i))
    (fun i => f (k i)) f₀ hU hV ⟨Bnd, fun y hy => hBnd y (hVS hy)⟩
    (fun i => (hB (k i)).mono (hUT.trans hTD)) (fun i => (hC (k i)).mono (hVS.trans hSG))
    (fun i => (hN _ (hk i)).1.1.1) (fun i => (hN _ (hk i)).1.1.2.1)
    (fun i => (hN _ (hk i)).1.1.2.2) (fun i => hsym (k i))
    (fun i x hx => (hN _ (hk i)).1.2 x (hUT hx))
    (fun i x hx => (hN _ (hk i)).2 x (hVS hx))
    (fun j => ⟨A j, hA j, fun i x hx => hAb j (k i) x (hUT hx)⟩)
    (fun j => ⟨Z j, hZ j, fun i x hx => hZc j (k i) x (hVS hx)⟩)
    (fun x hx => (hv x hx).comp (tendsto_add_atTop_nat N))
  intro K hK hKU p ε hε
  obtain ⟨n, hn⟩ := hf K hK hKU p ε hε
  refine ⟨n + N, fun m hm => ?_⟩
  have hh := hn (m-N) (by omega)
  simpa only [k, Nat.sub_add_cancel (show N ≤ m by omega)] using hh

end DifferentialGeometry.CheegerGromovCompactness
