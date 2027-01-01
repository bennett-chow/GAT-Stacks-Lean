/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PolarJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.MixedJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.MetricEvolution

/-! # Polar evolution and reconstruction of the Cartesian soliton metric

At fixed angle the tangential Gram coefficients solve a first-order equation in
the potential radius. The normal-flow identity recovers every Cartesian component
from these coefficients and the scalar curvature. Each expression uses a smooth
extension in the angle variable off the unit sphere.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature

namespace BryantBlueprint

theorem timePartial_eq_deriv_time {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : ℝ × U → F)
    {s : ℝ} {y : U} (h : DifferentiableAt ℝ H (s, y)) :
    timePartial H (s, y) = deriv (fun t => H (t, y)) s := by
  have ht : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  exact (h.hasFDerivAt.comp_hasDerivAt s ht).deriv.symm

namespace NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

def polarPoint (p : ℝ × Euc 4) : Euc 4 := p.1 • radialDirection p.2

def polarTangent (y v : Euc 4) : Euc 4 := angularPart (radialDirection y) v

def polarGram (C : NormalEndChart g f) (v w : Euc 4) (p : ℝ × Euc 4) : ℝ :=
  C.gram (polarPoint p) (polarTangent p.2 v) (polarTangent p.2 w)

theorem polarPoint_smoothAt {p : ℝ × Euc 4} (hy : p.2 ≠ 0) : ContDiffAt ℝ ∞ polarPoint p := by
  have hn := contDiffAt_norm (n := ∞) ℝ hy
  have hν : ContDiffAt ℝ ∞ radialDirection p.2 := (hn.inv (norm_ne_zero_iff.mpr hy)).smul
    contDiffAt_id
  exact contDiffAt_fst.smul (hν.comp p contDiffAt_snd)

theorem polarTangent_smoothAt (v : Euc 4) {y : Euc 4} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => polarTangent z v) y := by
  have hν : ContDiffAt ℝ ∞ radialDirection y :=
    ((contDiffAt_norm (n := ∞) ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id
  exact contDiffAt_const.sub ((hν.inner ℝ contDiffAt_const).smul hν)

theorem polarPoint_mem (C : NormalEndChart g f) {p : ℝ × Euc 4}
    (hs : C.start < p.1) (hy : p.2 ≠ 0) : polarPoint p ∈ C.chart.source :=
  C.ray_mem hs (norm_radialDirection (norm_pos_iff.mpr hy))

theorem polarGram_smoothAt [T2Space M] (C : NormalEndChart g f) (v w : Euc 4)
    {p : ℝ × Euc 4} (hs : C.start < p.1) (hy : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (C.polarGram v w) p := by
  have hg := C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds (C.polarPoint_mem hs hy))
  exact ((hg.comp p (polarPoint_smoothAt hy)).clm_apply
    ((polarTangent_smoothAt v hy).comp p contDiffAt_snd)).clm_apply
      ((polarTangent_smoothAt w hy).comp p contDiffAt_snd)

/-- The normal evolution equation in fixed Cartesian tangential slots, with the
radius Jacobian differentiated. The Ricci entries are evaluated in this same chart. -/
theorem timePartial_polarGram [T3Space M] (C : NormalEndChart g f)
    (hsol : PositiveSolitonChart g f) (v w : Euc 4) {p : ℝ × Euc 4}
    (hs : C.start < p.1) (hy : p.2 ≠ 0) (hR : metricScalarAt g (C.chart (polarPoint p)) < 1) :
    timePartial (C.polarGram v w) p =
      -(2 / p.1) * C.polarGram v w p + 2 / (1 - metricScalarAt g (C.chart (polarPoint p))) *
        ricciTensor g (C.chart (polarPoint p))
          (mfderiv I₄ I₄ C.chart (polarPoint p) (polarTangent p.2 v))
          (mfderiv I₄ I₄ C.chart (polarPoint p) (polarTangent p.2 w)) := by
  obtain ⟨s, y⟩ := p
  let θ := radialDirection y
  let P := polarTangent y v
  let Q := polarTangent y w
  let x := s • θ
  have hsp : 0 < s := C.start_pos.trans hs
  have hθ : ‖θ‖ = 1 := norm_radialDirection (norm_pos_iff.mpr hy)
  have hn : ‖x‖ = s := by simp [x, norm_smul, hθ, abs_of_pos hsp]
  have hx := C.ray_mem hs hθ
  have hg := (C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hd := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const P x)).clm_apply (hasFDerivAt_const Q x)
  have hr : HasDerivAt (fun t : ℝ => t • θ) θ s := by simpa using (hasDerivAt_id s).smul_const θ
  have hd' := (hd.comp_hasDerivAt s hr).deriv
  change deriv (fun t : ℝ => C.polarGram v w (t, y)) s = _ at hd'
  have hdx : deriv (fun t : ℝ => C.polarGram v w (t, y)) s = fderiv ℝ C.gram x θ P Q := by
    simpa using hd'
  have hort (a : Euc 4) : inner ℝ x (polarTangent y a) = 0 := by
    simp only [x, real_inner_smul_left, polarTangent, show radialDirection y = θ from rfl,
      inner_angularPart θ a hθ, mul_zero]
  have he := C.gram_radial_evolution hsol hx hR P Q (hort v) (hort w)
  change 2 * C.gram x P Q + fderiv ℝ C.gram x x P Q = _ at he
  have hscale : fderiv ℝ C.gram x x P Q = s * fderiv ℝ C.gram x θ P Q := by
    simp [x, map_smul]
  rw [hscale, hn] at he
  rw [timePartial_eq_deriv_time _ ((C.polarGram_smoothAt v w hs hy).differentiableAt (by simp)),
    hdx]
  change _ = -(2 / s) * C.gram x P Q + 2 / _ * _
  rw [div_eq_mul_inv 2 (1 - metricScalarAt g (C.chart (polarPoint (s, y))))]
  have halg (T G K a : ℝ) (h : 2 * G + s * T = 2 * s * a * K) :
      T = -(2 / s) * G + 2 * a * K := by
    field_simp [hsp.ne']
    linarith only [h]
  exact halg _ _ _ _ he

theorem polarPoint_radialParameter {x : Euc 4} (hx : 0 < ‖x‖) :
    polarPoint (radialParameter x) = x := by
  change ‖x‖ • radialDirection (radialDirection x) = x
  rw [show radialDirection (radialDirection x) = radialDirection x by
    change ‖radialDirection x‖⁻¹ • radialDirection x = _
    simp [norm_radialDirection hx]]
  exact norm_smul_radialDirection hx

/-- Normal orthogonality reconstructs the original metric in arbitrary two slots. -/
theorem gram_eq_polarGram (C : NormalEndChart g f) {x : Euc 4} (hx : x ∈ C.chart.source)
    (v w : Euc 4) :
    C.gram x v w = C.polarGram v w (radialParameter x) +
      (1 - metricScalarAt g (C.chart x))⁻¹ * inner ℝ (radialDirection x) v *
        inner ℝ (radialDirection x) w := by
  let θ := radialDirection x
  have hp := C.start_pos.trans ((C.source_iff x).mp hx)
  have hθ : ‖θ‖ = 1 := norm_radialDirection hp
  have hν : radialDirection θ = θ := by
    change ‖θ‖⁻¹ • θ = θ
    simp [hθ]
  have hr (z : Euc 4) : C.gram x θ z =
      (1 - metricScalarAt g (C.chart x))⁻¹ * inner ℝ θ z := C.radial_inner hx z
  rw [polarGram, polarPoint_radialParameter hp]
  change _ = C.gram x (angularPart (radialDirection θ) v) (angularPart (radialDirection θ) w) + _
  rw [hν]
  change _ = C.gram x (v - inner ℝ θ v • θ) (angularPart θ w) + _
  rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hr, inner_angularPart θ w hθ,
    mul_zero, mul_zero, sub_zero]
  change _ = C.gram x v (w - inner ℝ θ w • θ) + _
  rw [map_sub, map_smul, smul_eq_mul, show C.gram x v θ = C.gram x θ v from g.symm _ _ _, hr]
  ring

end NormalEndChart
end BryantBlueprint
