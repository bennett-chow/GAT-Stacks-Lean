/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedParabolic
import RicciFlow.Geometry.Flow.RicciFlow.MetricLocalityLocal

/-! # Quantitative axial metric distortion from a true steady potential level

Only a finite Ricci bound is used in the time displacement. -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry.LocalBarrier
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)

/-- The rescaled axial and angular frame has no cross term at the anchor.
Its axial coefficient is exactly the unscaled squared gradient norm. -/
theorem level_frame_quadratic (i : N → M) (hi : ContMDiff J I ∞ i)
    {c : ℝ} (hlevel : ∀ z, f (i z) = c) {d : ℝ} (hd : 0 < d)
    (z : N) (a : ℝ) (v : TangentSpace J z) :
    let W := mfderiv J I i z v
    let X := gradFun g f (i z)
    d ^ 2 * g.inner (i z) (W + (a / d) • X) (W + (a / d) • X) =
      d ^ 2 * g.inner (i z) W W + a ^ 2 * g.inner (i z) X X := by
  dsimp only
  have hfi : (f : M → ℝ) ∘ i = (fun _ => c) := funext hlevel
  have hdf := congrArg (fun h : N → ℝ => mfderiv J 𝓘(ℝ) h z v) hfi
  rw [mfderiv_comp z (f.contMDiff.mdifferentiable (by simp) (i z))
    (hi.mdifferentiable (by simp) z), mfderiv_const] at hdf
  have htan : g.inner (i z) (gradFun g f (i z)) (mfderiv J I i z v) = 0 := by
    rw [inner_gradFun]
    exact congrArg (NormedSpace.fromTangentSpace (f (i z))) hdf
  have htan' := (g.symm (i z) (mfderiv J I i z v) (gradFun g f (i z))).trans htan
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, htan, htan', mul_zero, add_zero, zero_add]
  field_simp

variable [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M]
  (hc : RiemannianMetricComplete (I := I) g) (hsol : gradientRicciSoliton g f 0)
local notation "Φ" => canonicalFlowDiffeomorph g f 0 hc hsol
local notation "G" => canonicalMetricFamily g f 0 hc hsol

/-- At axial coordinate s, the distortion of the whole translated metric from
the direct sum on the original true level is at most exp(2 K d |s|). Here d is
the length dilation, and K bounds Ricci relative to the dilated metric at the
central worldline. No estimates for derivatives of curvature enter. -/
theorem translated_anchor_distortion (i : N → M) (hi : ContMDiff J I ∞ i)
    {c : ℝ} (hlevel : ∀ z, f (i z) = c) {d : ℝ} (hd : 0 < d) {T K : ℝ}
    (z : N) (s a : ℝ) (v : TangentSpace J z) (hsmall : d * |s| ≤ T)
    (hRic : ∀ q ∈ Icc (-(T / d ^ 2)) (T / d ^ 2), ∀ V : TangentSpace I (i z),
      |ricciTensor (G q) (i z) V V| ≤ (K * d ^ 2) * (G q).inner (i z) V V) :
    let ψ := fun u : ℝ × N => Φ (u.1 / d) (i u.2)
    let W := mfderiv J I i z v
    let X := gradFun g f (i z)
    let A := d ^ 2 * g.inner (i z) W W + a ^ 2 * g.inner (i z) X X
    let Z := mfderiv (𝓘(ℝ).prod J) I ψ (s, z) (a, v)
    let B := d ^ 2 * g.inner (ψ (s, z)) Z Z
    B ≤ Real.exp (2 * K * d * |s|) * A ∧ A ≤ Real.exp (2 * K * d * |s|) * B := by
  dsimp only
  let V := mfderiv J I i z v + (a / d) • gradFun g f (i z)
  have hpar := translated_level_parabolic_metric g f hc hsol i hi hd 0 s z a a v v
  have htime : (0+d*s)/d ^ 2 = s/d := by field_simp; ring
  simp only [zero_div, canonicalMetricFamily_zero, htime] at hpar
  rw [hpar, ← level_frame_quadratic g f i hi hlevel hd z a v]
  let T' := T / d ^ 2
  have ht : |s/d| ≤ T' := by
    rw [abs_div, abs_of_pos hd]
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    calc |s| / d * d ^ 2 = d * |s| := by field_simp
         _ ≤ T := hsmall
  have hmem : s/d ∈ Icc (-T') T' := abs_le.mp ht
  have hzero : (0 : ℝ) ∈ Icc (-T') T' :=
    ⟨neg_nonpos.mpr ((abs_nonneg _).trans ht), (abs_nonneg _).trans ht⟩
  have hlocal (u w : ℝ) (hu : u ∈ Icc (-T') T') (hw : w ∈ Icc (-T') T') :
      (G u).inner (i z) V V ≤ Real.exp (2 * (K*d ^ 2) * |u-w|) * (G w).inner (i z) V V := by
    apply metric_inner_le_exp_of_local_ricci (Ω := {i z}) (G)
      (fun r _ x b c => (canonicalMetricFamily_ricciFlow g f 0 hc hsol
        (show r ∈ canonicalTimeDomain 0 by simp [canonicalTimeDomain]) x b c).hasDerivWithinAt)
      (fun r hr x hx b => by
        obtain rfl : x = i z := hx
        exact hRic r hr b) hu hw (mem_singleton _) V
  have he : 2 * (K*d ^ 2) * |s/d| = 2 * K * d * |s| := by
    rw [abs_div, abs_of_pos hd]
    field_simp
  have hup := mul_le_mul_of_nonneg_left (hlocal _ _ hmem hzero) (sq_nonneg d)
  have hlo := mul_le_mul_of_nonneg_left (hlocal _ _ hzero hmem) (sq_nonneg d)
  simp only [sub_zero, zero_sub, abs_neg, he, canonicalMetricFamily_zero] at hup hlo
  constructor <;> nlinarith only [hup,hlo]

end BryantBlueprint.SteadyTranslation
