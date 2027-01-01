/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PositivePoleKernelMoments
import RicciFlow.VolumeDichotomy.PositivePoleParameters

/-! # Uniform heat-coordinate estimates on the two-sided chart with positive pole -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open MeasureTheory
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace CenteredSmoothFlowChart
variable [NeZero (Module.finrank ℝ E)]
variable (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
  (μ : M → ℝ → Measure M) (hk : FixedModelKernelInputs hn μ) {x : ℕ → M}
  {m h r R : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (x n))
  (hh : 0 < h) (hsmall : h < m / 4)
  (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor n))) x
    (-h) h (by linarith) r R)
  (hf : Tendsto (fun n => f (x n)) atTop atTop)
  (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))

include hdim hk hf hq hsmall in
/-- For one fixed positive pole time, all sufficiently far-out rows have a
common second-moment bound throughout any prescribed bounded backward window. -/
theorem transported_second_moments_on_window
    {a D : ℝ} (ha : a ∈ Icc 0 (h / 2)) (hD : 0 ≤ D) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Ico (a - D) a,
      let z := x (c.seq n)
      let Q := metricScalarAt g z
      let U := localSignCenteredPotential hn Q (f z) s
      let ν := transportedPoleMeasure hn μ Q a z s
      Integrable (fun y => (U y) ^ 2) ν ∧ (∫ y, (U y) ^ 2 ∂ν) ≤ C := by
  let z := fun n => x (c.seq n)
  let Q := fun n => metricScalarAt g (z n)
  let F := fun n => scalarCanonicalPotential hn (a / Q n) (z n)
  let p := fun n => canonicalPoleDiffeomorph hn (a / Q n) (z n)
  let b := fun n => localSignCenteredPotential hn (Q n) (f (z n)) a (z n)
  obtain ⟨hd,hp,_⟩ := c.shifted_pole_parameters hn hm hfloor hh hsmall hf hq
    (fun _ => a) (fun _ => ha)
  have hb : Tendsto b atTop (𝓝 0) := c.shifted_pole_centered_value_zero hn hm hfloor hh hsmall
    hf hq (fun _ => a) (fun _ => ha)
  let q₀ := m / 2
  have hq₀ : 0 < q₀ := half_pos hm
  have hlow (n : ℕ) : q₀ ≤ Q n - a := by dsimp only [q₀]; linarith [ha.2, hfloor (c.seq n)]
  let B := 2 * D * (1 + 2 * (D / q₀))
  refine ⟨4 * B + 2, ?_⟩
  filter_upwards [hd.eventually_le_const (by norm_num : (1 : ℝ) < 2),
    hd.eventually_const_lt (by norm_num : (0 : ℝ) < 1), hp.eventually_ge_atTop 1,
    (hf.comp c.seq_strict.tendsto_atTop).eventually_gt_atTop 0,
    hb.abs.eventually_le_const (by norm_num : |(0 : ℝ)| < 1)] with n hd₂ hd₀ hp₁ hf₀ hb₁
  intro s hs
  have hQ : 0 < Q n := hm.trans_le (hfloor _)
  have hq' := hq₀.trans_le (hlow n)
  have hF : 0 < F n := (div_pos_iff_of_pos_right hf₀).1 hd₀
  obtain ⟨hi,hest⟩ := transported_centered_second_moment hn μ hk hdim hQ (sub_pos.mp hq')
    hs.2 (z n) hf₀ hF
  refine ⟨hi, hest.trans ?_⟩
  have hab : |s - a| ≤ D := by rw [abs_of_neg (sub_neg.mpr hs.2)]; linarith [hs.1]
  have hdep : |(s - a) / (Q n - a)| ≤ D / q₀ := by
    rw [abs_div, abs_of_pos hq']
    apply (div_le_div_of_nonneg_right hab hq'.le).trans
    exact div_le_div_of_nonneg_left hD hq₀ (hlow n)
  have hfrac := div_le_self
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg ((s-a)/(Q n-a)))) hp₁
  change 1 ≤ f (p n) at hp₁
  change F n / f (z n) ≤ 2 at hd₂
  have hterm : 2 * |s - a| * (1 + 2 * |(s - a) / (Q n - a)| / f (p n)) ≤ B :=
    mul_le_mul (by linarith : 2 * |s-a| ≤ 2 * D) (by linarith [hfrac])
      (by positivity) (by positivity)
  change 2 * (F n / f (z n)) * _ + 2 * (b n)^2 ≤ _
  have hpr := mul_le_mul (show 2 * (F n / f (z n)) ≤ 4 by linarith)
    hterm (by positivity) (by norm_num)
  have hsq : (b n)^2 ≤ 1 := by nlinarith [sq_abs (b n), mul_self_le_mul_self (abs_nonneg _) hb₁]
  linarith

include hdim hk hf hq hsmall in
/-- The original coordinate's expected squared-gradient defect, with its original
metric and the transported based kernel, vanishes uniformly on every fixed window. -/
theorem transported_defect_uniform_on_window
    {a D : ℝ} (ha : a ∈ Icc 0 (h / 2)) (hD : 0 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Ico (a - D) a,
      let z := x (c.seq n)
      transportedKernelDefect hn μ (hm.trans_le (hfloor (c.seq n))) a z s ≤ ε := by
  let z := fun n => x (c.seq n)
  let Q := fun n => metricScalarAt g (z n)
  let F := fun n => scalarCanonicalPotential hn (a / Q n) (z n)
  let p := fun n => canonicalPoleDiffeomorph hn (a / Q n) (z n)
  obtain ⟨hd,hp,hr⟩ := c.shifted_pole_parameters hn hm hfloor hh hsmall hf hq
    (fun _ => a) (fun _ => ha)
  have hd' : Tendsto (fun n => |F n / f (z n) - 1|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hd.sub_const 1).abs
  have hlow (n : ℕ) : m / 2 ≤ Q n - a := by linarith [ha.2, hfloor (c.seq n)]
  have hnorm := eventually_rescaledKernelDefect_uniform hn hdim μ hk p (fun n => Q n - a)
    (half_pos hm) hlow hp hD hr (show 0 < ε / 4 by positivity)
  filter_upwards [hnorm,hd.eventually_le_const (by norm_num : (1 : ℝ) < 2),
    hd.eventually_const_lt (by norm_num : (0 : ℝ) < 1), hd'.eventually_le_const (half_pos hε),
    (hf.comp c.seq_strict.tendsto_atTop).eventually_gt_atTop 0] with n hn' hd₂ hd₀ hdiff hf₀
  intro s hs
  have hF : 0 < F n := (div_pos_iff_of_pos_right hf₀).1 hd₀
  have hq' := (half_pos hm).trans_le (hlow n)
  have he := transportedKernelDefect_le hn μ hk hdim (hm.trans_le (hfloor (c.seq n)))
    (sub_pos.mp hq') hs.2 (z n) hf₀ hF
  have hu := hn' (s-a) ⟨by linarith [hs.1],sub_neg.mpr hs.2⟩
  apply he.trans
  change (F n / f (z n)) * _ + |F n / f (z n) - 1| ≤ _
  have hprod := mul_le_mul hu hd₂ hd₀.le (by positivity)
  rw [mul_comm] at hprod
  linarith

end CenteredSmoothFlowChart
end RicciFlow.VolumeDichotomy
