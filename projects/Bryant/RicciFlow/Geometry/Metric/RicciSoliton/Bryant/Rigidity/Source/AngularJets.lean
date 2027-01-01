/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PolarEvolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.JetComposition

/-! # The angular part of the published end estimates

The upper bounds concern the actual induced level metric divided by `4s`. Testing
on projected ambient vectors and extending radially off the unit sphere gives smooth
functions on a neighborhood of the sphere. Their derivatives are taken at fixed height.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
namespace BryantBlueprint
local notation "L∞" => comap (norm : Cart → ℝ) atTop

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem iteratedFDeriv_comp_linear_at {f : E → F} (L : D →L[ℝ] E) {x : D}
    (hf : ContDiffAt ℝ ∞ f (L x)) (k : ℕ) :
    iteratedFDeriv ℝ k (f ∘ L) x =
      (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨S, hS, h⟩ := hf.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  let U := interior S
  have hp : L x ∈ U := mem_interior_iff_mem_nhds.mpr hS
  have hU : IsOpen U := isOpen_interior
  have hV := hU.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen k hV hp, ← iteratedFDerivWithin_of_isOpen k hU hp]
  exact L.iteratedFDerivWithin_comp_right (h.mono interior_subset) hU.uniqueDiffOn
    hV.uniqueDiffOn hp le_rfl

/-- Restriction of the full jet to the angular subspace equals the fixed-height jet. -/
theorem angularJet_eq_slice {H : ℝ × E → F} {s : ℝ} {y : E} (hs : ContDiffAt ℝ ∞ H (s, y))
    (k : ℕ) : angularJet H k (s, y) = iteratedFDeriv ℝ k (fun z => H (s, z)) y := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let a : ℝ × E := (s, 0)
  let h := fun z => H (a + z)
  have he (z : E) : a + L z = (s, z) := by simp [a, L]
  have hh : ContDiffAt ℝ ∞ h (L y) := by
    apply ContDiffAt.comp (g := H) (f := fun z => a + z) _ _ (contDiffAt_const.add contDiffAt_id)
    rwa [he]
  have h₁ := iteratedFDeriv_comp_linear_at L hh k
  rw [show h ∘ L = (fun z => H (s, z)) by ext z; exact congrArg H (he z)] at h₁
  change _ = (iteratedFDeriv ℝ k (fun z => H (a + z)) (L y)).compContinuousLinearMap _ at h₁
  rw [iteratedFDeriv_comp_add_left, he] at h₁
  exact h₁.symm

theorem JetBoundAlong.of_angular_time {p : Cart → ℝ × E} {H : ℝ × E → F} {n : ℕ}
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ H (p x))
    (ha : ∀ j ≤ n + 1, PolynomialSize (fun x => angularJet H j (p x)))
    (ht : JetBoundAlong p n (timePartial H)) : JetBoundAlong p (n + 1) H := by
  apply JetBoundAlong.of_orders
  intro j hj
  cases j with
  | zero =>
    apply (ha 0 (by omega)).of_le
    filter_upwards [hs] with x hx
    change ‖iteratedFDeriv ℝ 0 H (p x)‖ ≤ ‖angularJet H 0 ((p x).1, (p x).2)‖
    rw [angularJet_eq_slice hx]
    simp
  | succ j =>
    have hb := ((ha (j + 1) hj).norm).add ((ht.order j (by omega)).norm)
    apply (PolynomialSize.const ((2 : ℝ) ^ (j + 1))).of_product hb
    filter_upwards [hs] with x hx
    apply (norm_jet_le_angular_radial hx j).trans
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (le_abs_self _)

namespace NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Uniform angular derivative bounds of the normalized induced level metrics. -/
def BoundedAngularMetricJets : Prop :=
  ∀ v w : Cart, ∀ k : ℕ, ∃ K ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ θ : Cart, ‖θ‖ = 1 →
    ‖iteratedFDeriv ℝ k (fun y => (s / 4) * C.polarGram v w (s, y)) θ‖ ≤ K

omit [T3Space M] in
/-- The scalar tested by the angular estimates is exactly the normalized induced level
metric on the radially extended angular vector fields. -/
theorem normalizedPolarGram_eq_level (v w : Cart) {s : ℝ} (hs : 0 < s) (y : Cart) :
    (s / 4) * C.polarGram v w (s, y) =
      C.angularForm s (radialDirection y) v w / (4 * s) := by
  let θ := radialDirection y
  let a := chartForm g C.chart (s • θ) (angularPart θ v) (angularPart θ w)
  change (s / 4) * a = s ^ 2 * a / (4 * s)
  field_simp [hs.ne']

theorem BoundedAngularMetricJets.angularSize (h : C.BoundedAngularMetricJets) (v w : Cart)
    (j : ℕ) : PolynomialSize (fun x => angularJet (C.polarGram v w) j (radialParameter x)) := by
  obtain ⟨K, hK, hb⟩ := h v w j
  refine ⟨K, hK, 0, ?_⟩
  filter_upwards [tendsto_comap.eventually hb, tendsto_comap.eventually_gt_atTop C.start,
    tendsto_comap.eventually_ge_atTop (4 : ℝ)] with x hx hs hr
  let θ := radialDirection x
  have hθ : ‖θ‖ = 1 := norm_radialDirection (C.start_pos.trans hs)
  have hy : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; norm_num)
  have hsm := C.polarGram_smoothAt v w (p := (‖x‖, θ)) hs hy
  change ‖angularJet _ _ (‖x‖, θ)‖ ≤ _
  rw [angularJet_eq_slice hsm j, pow_zero, mul_one]
  have hb' := hx θ hθ
  have ht : ContDiffAt ℝ ∞ (fun y => C.polarGram v w (‖x‖, y)) θ :=
    hsm.comp θ (contDiffAt_const.prodMk contDiffAt_id)
  simp only [← smul_eq_mul, iteratedFDeriv_const_smul_apply' (ht.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖x‖ / 4)] at hb'
  exact (le_mul_of_one_le_left (norm_nonneg _) (show 1 ≤ ‖x‖ / 4 by linarith)).trans hb'

end NormalEndChart
end BryantBlueprint
