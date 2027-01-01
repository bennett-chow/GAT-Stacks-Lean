/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEmbeddedDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Hamilton identity for the genuine Euclidean heat amplitude -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Entropy DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ENNReal NNReal Manifold Topology ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)
local notation "P" => ofConjugateHeatFlowSupport ν


private theorem euclidean_normGradSqFun_eq_gradient (f : Euc 4 → ℝ) (x : Euc 4) :
    normGradSqFun euclideanMetric f x = ‖gradient f x‖ ^ 2 := by
  let g := euclideanMetric (E := Euc 4)
  let a : Euc 4 := gradFun g f x
  have he : a = gradient f x := by
    apply ext_inner_right ℝ
    intro v
    let w : TangentSpace (𝓡 4) x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
    have h := (DifferentialGeometry.euclideanMetric_inner x (gradFun g f x) w).symm.trans
      (inner_gradFun g f x w)
    rw [mfderiv_eq_fderiv] at h
    rw [inner_gradient_left]
    exact h
  have h := DifferentialGeometry.euclideanMetric_inner x (gradFun g f x) (gradFun g f x)
  change normGradSqFun g f x = inner ℝ a a at h
  rw [he, real_inner_self_eq_norm_sq] at h
  exact h

/-- The inner shrinker Hamilton constant appears with the ordinary Euclidean gradient
of the normalized original heat potential on every point of the regular chart union. -/
theorem ZoomAtlas.embeddedPotential_gradient_hamilton {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) {y : Euc 4}
    (hy : y ∈ j '' A.interiorChartDomain s) :
    (-(s:ℝ)) * ‖gradient (embeddedPotential j) y‖^2 = embeddedPotential j y - E.entropy := by
  let F := embeddedPotential j
  have hdn := (A.embeddedPotential_smoothAt hs j hj y hy).mdifferentiableAt (by simp)
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hx
  let φ := (A.chart i.val).lim
  let st : φ.times := ⟨s, interior_subset i.2⟩
  let χ := j ∘ φ.slice st
  obtain ⟨hχ, hmetric⟩ := A.chart_pullEuclidean i.val st hs z j hj
  have he : F ∘ χ = A.potential i.val s := funext (A.embeddedPotential_chart i.val hs i.2 j hj)
  have hp := normGradSqFun_localPull (euclideanMetric (E := Euc 4)) χ hχ F z hdn
  rw [hmetric, he, euclidean_normGradSqFun_eq_gradient] at hp
  change _ * ‖gradient F (χ z)‖^2 = F (χ z) - _
  rw [← hp, show F (χ z) = _ from A.embeddedPotential_chart i.val hs i.2 j hj z]
  exact A.flat_potential_gradient i.val i.2 hs j hj z

/-- Positive square-root heat amplitude in dimension four, with Perelman's
normalization fixed by the original fundamental solution. -/
def embeddedAmplitude {s : (P).times} (j : (P).flow.Slice s → Euc 4) (y : Euc 4) : ℝ :=
  (4 * Real.pi * (-(s:ℝ)))⁻¹ * Real.exp (-embeddedPotential j y / 2)

theorem ZoomAtlas.embeddedAmplitude_eq_sqrt {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) {y : Euc 4}
    (hy : y ∈ j '' A.interiorChartDomain s) :
    embeddedAmplitude j y = Real.sqrt (embeddedDensity j y) := by
  let k := 4 * Real.pi * (-(s:ℝ))
  have hk : 0 < k := mul_pos (mul_pos (by norm_num) Real.pi_pos) (neg_pos.mpr hs)
  have hp := (A.embeddedDensity_regular hs j hj y hy).1
  have hn : -embeddedPotential j y =
      Real.log (embeddedDensity j y) + (Real.log k + Real.log k) := by
    dsimp only [embeddedPotential, k]
    ring
  have he : Real.exp (-embeddedPotential j y) = embeddedDensity j y * k^2 := by
    rw [hn, Real.exp_add, Real.exp_add, Real.exp_log hp, Real.exp_log hk]
    ring
  have hsquare : Real.exp (-embeddedPotential j y / 2)^2 = Real.exp (-embeddedPotential j y) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  apply (Real.sqrt_sq (show 0 ≤ embeddedAmplitude j y from
    mul_nonneg (inv_nonneg.mpr hk.le) (Real.exp_pos _).le)).symm.trans
  congr 1
  change (k⁻¹ * Real.exp (-embeddedPotential j y / 2))^2 = _
  rw [mul_pow, hsquare, he]
  field_simp

private theorem norm_gradient_amplitude_sq {f : Euc 4 → ℝ} {x : Euc 4}
    (hf : DifferentiableAt ℝ f x) (k : ℝ) :
    let h := fun y => k * Real.exp (-f y / 2)
    4 * ‖gradient h x‖^2 = (h x)^2 * ‖gradient f x‖^2 := by
  let q (z : ℝ) := k * Real.exp (-z / 2)
  have hd : HasDerivAt q (-(q (f x)) / 2) (f x) := by
    convert ((((hasDerivAt_id (f x)).neg.div_const 2).exp).const_mul k) using 1
    all_goals dsimp [q]
    all_goals ring
  have h := (hd.comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  change 4 * ‖gradient (q ∘ f) x‖^2 = (q (f x))^2 * ‖gradient f x‖^2
  simp only [gradient, LinearIsometryEquiv.norm_map, h, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- Every function agreeing with the true positive amplitude near a regular point
has precisely the Dirichlet energy density prescribed by Hamilton's identity. -/
theorem ZoomAtlas.amplitude_gradient_hamilton_on {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) {h : Euc 4 → ℝ} {y : Euc 4}
    (hy : y ∈ j '' A.interiorChartDomain s) (hh : h =ᶠ[𝓝 y] embeddedAmplitude j) :
    4 * (-(s:ℝ)) * ‖gradient h y‖^2 = (h y)^2 * (embeddedPotential j y - E.entropy) := by
  have hf := (A.embeddedPotential_smoothAt hs j hj y hy).contDiffAt.differentiableAt (by simp)
  have hg := norm_gradient_amplitude_sq hf (4*Real.pi*(-(s:ℝ)))⁻¹
  change 4 * ‖gradient (embeddedAmplitude j) y‖^2 =
    (embeddedAmplitude j y)^2 * ‖gradient (embeddedPotential j) y‖^2 at hg
  rw [hh.gradient_eq, hh.eq_of_nhds, ← A.embeddedPotential_gradient_hamilton hs j hj hy]
  linear_combination (-(s:ℝ)) * hg

/-- The global nonnegative function contributes zero energy at all of its zero points.
At a.e. Euclidean point, including the complement of the regular chart union, this
gives the Hamilton identity for the ambient Euclidean gradient used in sharp log-Sobolev. -/
theorem ZoomAtlas.ae_amplitude_gradient_hamilton {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) {h : Euc 4 → ℝ} (h₀ : ∀ x, 0 ≤ h x)
    (hreg : EqOn h (embeddedAmplitude j) (j '' A.interiorChartDomain s))
    (hoff : ∀ᵐ x ∂(volume : Measure (Euc 4)), x ∉ j '' A.interiorChartDomain s → h x = 0) :
    ∀ᵐ y ∂(volume : Measure (Euc 4)),
      4 * (-(s:ℝ)) * ‖gradient h y‖^2 = (h y)^2 * (embeddedPotential j y - E.entropy) := by
  filter_upwards [hoff] with y hy
  by_cases he : y ∈ j '' A.interiorChartDomain s
  · have hgood := he
    obtain ⟨x, hx, hxy⟩ := he
    obtain ⟨i, z, hz⟩ := mem_iUnion.mp hx
    let φ := (A.chart i.val).lim
    let st : φ.times := ⟨s, interior_subset i.2⟩
    let χ := j ∘ φ.slice st
    obtain ⟨hd, _⟩ := A.chart_pullEuclidean i.val st hs z j hj
    have hyin : y ∈ range χ := ⟨z, (congrArg j hz).trans hxy⟩
    apply A.amplitude_gradient_hamilton_on hs j hj hgood
    filter_upwards [hd.isOpen_range.mem_nhds hyin] with v hv
    obtain ⟨w, rfl⟩ := hv
    exact hreg ⟨_, mem_iUnion.mpr ⟨i, w, rfl⟩, rfl⟩
  · have hzero := hy he
    have hmin : IsLocalMin h y := Eventually.of_forall fun x => hzero ▸ h₀ x
    simp only [gradient, hmin.fderiv_eq_zero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, hzero, zero_mul]

/-- Square-root-density interface for a continuous representative on the regular union. -/
theorem ZoomAtlas.ae_sqrt_density_gradient_hamilton {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) {h : Euc 4 → ℝ} (h₀ : ∀ x, 0 ≤ h x)
    (hreg : ∀ x ∈ j '' A.interiorChartDomain s, h x = Real.sqrt (embeddedDensity j x))
    (hoff : ∀ᵐ x ∂(volume : Measure (Euc 4)), x ∉ j '' A.interiorChartDomain s → h x = 0) :
    ∀ᵐ y ∂(volume : Measure (Euc 4)),
      4 * (-(s:ℝ)) * ‖gradient h y‖^2 = (h y)^2 * (embeddedPotential j y - E.entropy) :=
  A.ae_amplitude_gradient_hamilton hs j hj h₀
    (fun x hx => (hreg x hx).trans (A.embeddedAmplitude_eq_sqrt hs j hj hx).symm) hoff

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
