/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSmoothAverage

/-! # Terminal submean on holomorphic discs -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Test the terminal upper representative on holomorphic discs
in a chart with local potentials for both endpoint forms.
Only smooth proper inequalities enter the averaging hypothesis. -/
def nativeDiscTerminalCircleContract : Prop :=
  ∀ {N X : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace N X]
    [IsManifold 𝓘(ℂ, N) ∞ X] [MeasurableSpace X] [BorelSpace X]
    (Ω : TopologicalSpace.Opens X) (C₀ C₁ : Form N X 2) (T : ℝ) (H : X → ℝ),
      0 < T → Measurable H → (∃ B : ℝ, ∀ y, |H y| ≤ B) →
      (∀ (m' : Measure ℝ) [IsFiniteMeasure m']
        (p : X) (γ : X → ℝ → X) (K : ℝ) (c : X → ℝ), 0 < K → ContinuousAt c p →
        (∀ᶠ y in 𝓝 p, Measurable (γ y)) →
        (∀ᵐ z ∂m', ContinuousAt (fun y => γ y z) p) →
        (∀ᶠ y in 𝓝[↑Ω] p, ∃ r : ℝ → ℝ, Tendsto r (𝓝[<] T) (𝓝 (c y)) ∧
          ∀ᶠ t in 𝓝[<] T, ∀ w : C^∞⟮𝓘(ℝ, N), X; ℝ⟯,
            IsSemipositive11 (C₀ + (t / T) • (C₁ - C₀) +
              manifoldDdc J w w.contMDiff) →
            K * w y + r t ≤ ∫ z, w (γ y z) ∂m') →
        K * H p + c p ≤ ∫ z, H (γ p z) ∂m') →
      ∀ (e' : OpenPartialHomeomorph X N) (D' : Set N) (Q₀ Q₁ : N → ℝ),
         e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, N) ∞ X → IsOpen D' → D' ⊆ e'.target →
         (∀ x ∈ D', ContDiffAt ℝ 2 Q₀ x ∧ ContDiffAt ℝ 2 Q₁ x ∧
           let d := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) e'.symm x
           (∀ v, nativeDiscLevi Q₀ x v = C₀ (e'.symm x) ![d v, J (e'.symm x) (d v)]) ∧
           (∀ v, nativeDiscLevi Q₁ x v = C₁ (e'.symm x) ![d v, J (e'.symm x) (d v)])) →
         ∀ (G : ℂ → N) (R' : ℝ), 1 < R' →
           (∀ z ∈ Metric.ball (0 : ℂ) R', ContDiffAt ℂ 2 G z ∧ G z ∈ D') →
           let V := fun z => H (e'.symm (G z)) + Q₁ (G z)
           V 0 ≤ Real.circleAverage V 0 1

open Metric

private noncomputable def angles : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))

private local instance : IsFiniteMeasure angles := Real.isFiniteMeasure_restrict_Ioc _ _

private lemma angle_mem (R : ℝ) (h : 1 < R) (s : ℝ) :
    circleMap 0 1 s ∈ ball (0 : ℂ) R := by
  simpa only [mem_ball, dist_zero_right, norm_circleMap_zero, abs_one] using h

private lemma angle_average (W : ℂ → ℝ) :
    2 * Real.pi * Real.circleAverage W 0 1 =
      ∫ s, W (circleMap 0 1 s) ∂angles := by
  have hp : 0 < 2 * Real.pi := by positivity
  unfold angles
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le hp.le, smul_eq_mul,
    mul_inv_cancel_left₀ hp.ne']

private lemma angle_integrable (W : ℝ → ℝ) (h : Continuous W) : Integrable W angles :=
  h.integrableOn_Ioc

private lemma angle_affine {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (f g : N → ℝ) (x : N) (a : ℝ) (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 2 (fun z => f z + a * g z) x ∧ ∀ v,
      nativeDiscLevi (fun z => f z + a * g z) x v =
        nativeDiscLevi f x v + a * nativeDiscLevi g x v := by
  simpa only [add_zero] using native_disc_affine_levi f g x a 0 hf hg

private lemma angle_mean {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (W : N → ℝ) (G : ℂ → N) (R : ℝ) (hr : 1 < R)
    (h : ∀ z ∈ ball (0 : ℂ) R, ContDiffAt ℂ 2 G z ∧ ContDiffAt ℝ 2 W (G z) ∧
      ∀ v, 0 ≤ nativeDiscLevi W (G z) v) :
    2 * Real.pi * W (G 0) ≤ ∫ s, W (G (circleMap 0 1 s)) ∂angles := by
  have hw : ContDiffOn ℝ 2 (W ∘ G) (ball 0 R) := fun z hz =>
    (native_disc_pullback G W z (h z hz).1 (h z hz).2.1).1.contDiffWithinAt
  have hc := native_disc_submean (W ∘ G) R 0 hr hw
  rw [← angle_average (fun z => W (G z))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show W (G 0) = (W ∘ G) 0 + 0 * (1 : ℝ) ^ 2 by simp]
  refine hc ?_ 1 ⟨zero_le_one, le_rfl⟩
  intro z hz
  obtain ⟨hg, hf, hpos⟩ := h z (closedBall_subset_ball hr hz)
  have h' : 0 ≤ nativeDiscLevi (W ∘ G) z 1 := by
    rw [(native_disc_pullback G W z hg hf).2]
    exact hpos _
  simpa only [nativeDiscLevi, smul_eq_mul, mul_one, le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
    zero_mul, mul_zero] using h'

private lemma corrected_mean {N X : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [FiniteDimensional ℂ N] [TopologicalSpace X] [ChartedSpace N X]
    [IsManifold 𝓘(ℂ, N) ∞ X] (C₀ C₁ : Form N X 2) (e : OpenPartialHomeomorph X N)
    (D : Set N) (Q₀ Q₁ : N → ℝ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, N) ∞ X)
    (hd : D ⊆ e.target)
    (hq : ∀ x ∈ D, ContDiffAt ℝ 2 Q₀ x ∧ ContDiffAt ℝ 2 Q₁ x ∧
      let d := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) e.symm x
      (∀ v, nativeDiscLevi Q₀ x v = C₀ (e.symm x) ![d v, J (e.symm x) (d v)]) ∧
      (∀ v, nativeDiscLevi Q₁ x v = C₁ (e.symm x) ![d v, J (e.symm x) (d v)]))
    (G : ℂ → N) (R : ℝ) (hr : 1 < R)
    (hg : ∀ z ∈ ball (0 : ℂ) R, ContDiffAt ℂ 2 G z ∧ G z ∈ D)
    (a : ℝ) (w : C^∞⟮𝓘(ℝ, N), X; ℝ⟯)
    (hw : IsSemipositive11 (C₀ + a • (C₁ - C₀) + manifoldDdc J w w.contMDiff)) :
    let b := fun Q : N → ℝ =>
      2 * Real.pi * Q (G 0) - ∫ s, Q (G (circleMap 0 1 s)) ∂angles
    2 * Real.pi * w (e.symm (G 0)) + ((1 - a) * b Q₀ + a * b Q₁) ≤
      ∫ s, w (e.symm (G (circleMap 0 1 s))) ∂angles := by
  intro b
  let f := ⇑w ∘ e.symm
  let W := fun x => f x + (1 - a) * Q₀ x + a * Q₁ x
  have ht : 2 * Real.pi * W (G 0) ≤ ∫ s, W (G (circleMap 0 1 s)) ∂angles := by
    apply angle_mean W G R hr
    intro z hz
    obtain ⟨hgz, hx⟩ := hg z hz
    obtain ⟨h₀, h₁, he₀, he₁⟩ := hq _ hx
    obtain ⟨hf, hf'⟩ := native_disc_intrinsic_levi w e.symm (G z) f
      (contMDiffAt_symm_of_mem_maximalAtlas he (hd hx)) EventuallyEq.rfl
    obtain ⟨hc, hc'⟩ := angle_affine f Q₀ _ (1 - a) hf h₀
    obtain ⟨hu, hu'⟩ := angle_affine _ Q₁ _ a hc h₁
    refine ⟨hgz, hu, ?_⟩
    intro v
    let y := e.symm (G z)
    let u := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) e.symm (G z) v
    have hs := hw.2 y u
    rw [show C₀ + a • (C₁ - C₀) = (1 - a) • C₀ + a • C₁ by module] at hs
    change 0 ≤ (1 - a) * C₀ y ![u, J y u] + a * C₁ y ![u, J y u] +
      manifoldDdc J w w.contMDiff y ![u, J y u] at hs
    unfold W
    rw [hu', hc', he₀, he₁, hf']
    refine hs.trans_eq ?_
    dsimp [y, u]
    ring
  let L := fun s => G (circleMap 0 1 s)
  have hl : Continuous L := continuous_iff_continuousAt.mpr fun s =>
    (hg _ (angle_mem R hr s)).1.continuousAt.comp (continuous_circleMap 0 1).continuousAt
  have hd' (s) : L s ∈ D := (hg _ (angle_mem R hr s)).2
  have hi : Integrable (fun s => f (L s)) angles :=
    angle_integrable _ (continuous_iff_continuousAt.mpr fun s =>
      w.contMDiff.continuous.continuousAt.comp
        ((e.symm.continuousAt (hd (hd' s))).comp hl.continuousAt))
  have hi₀ : Integrable (fun s => Q₀ (L s)) angles :=
    angle_integrable _ (continuous_iff_continuousAt.mpr fun s =>
      (hq _ (hd' s)).1.continuousAt.comp hl.continuousAt)
  have hi₁ : Integrable (fun s => Q₁ (L s)) angles :=
    angle_integrable _ (continuous_iff_continuousAt.mpr fun s =>
      (hq _ (hd' s)).2.1.continuousAt.comp hl.continuousAt)
  have hi' : Integrable (fun s => f (L s) + (1 - a) * Q₀ (L s)) angles :=
    hi.add (hi₀.const_mul (1 - a))
  change 2 * Real.pi * W (G 0) ≤
    ∫ s, f (L s) + (1 - a) * Q₀ (L s) + a * Q₁ (L s) ∂angles at ht
  rw [integral_add hi' (hi₁.const_mul a),
    integral_add hi (hi₀.const_mul (1 - a)), integral_const_mul, integral_const_mul] at ht
  dsimp [b, W, f, L] at ht ⊢
  linarith only [ht]

private lemma angle_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (p : X) (F : X → ℂ → ℝ)
    (hc : ∀ z ∈ closedBall (0 : ℂ) 1, ContinuousAt (Function.uncurry F) (p, z))
    (hm : ∀ᶠ y in 𝓝 p, Continuous (fun s => F y (circleMap 0 1 s))) :
    ContinuousAt (fun y => ∫ s, F y (circleMap 0 1 s) ∂angles) p := by
  have hk := isCompact_closedBall (0 : ℂ) 1
  have hc' : ContinuousOn (fun z => ‖F p z‖) (closedBall (0 : ℂ) 1) :=
    fun z hz => ((hc z hz).comp (x := z)
      (continuousAt_const.prodMk_nhds continuousAt_id)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := hk.bddAbove_image hc'
  have hb : ∀ᶠ y in 𝓝 p, ∀ z ∈ closedBall (0 : ℂ) 1, ‖F y z‖ < B + 1 := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    have h : ‖F p z‖ ≤ B := hB (mem_image_of_mem _ hz)
    exact (hc z hz).norm.eventually (gt_mem_nhds (h.trans_lt (lt_add_one B)))
  have ha (s : ℝ) : circleMap 0 1 s ∈ closedBall (0 : ℂ) 1 := by
    simp only [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_one, le_refl]
  apply continuousAt_of_dominated (bound := fun _ => B + 1)
  · exact hm.mono fun _ hy => hy.aestronglyMeasurable
  · exact hb.mono fun _ hy => ae_of_all _ fun s => (hy _ (ha s)).le
  · exact integrable_const _
  · exact ae_of_all _ fun s => (hc _ (ha s)).comp
      (f := fun y => (y, circleMap 0 1 s)) (continuousAt_id.prodMk_nhds continuousAt_const)

private lemma finish_mean (H Q : ℂ → ℝ)
    (hi : Integrable (fun s => H (circleMap 0 1 s)) angles)
    (hj : Integrable (fun s => Q (circleMap 0 1 s)) angles)
    (h : 2 * Real.pi * H 0 + (2 * Real.pi * Q 0 - ∫ s, Q (circleMap 0 1 s) ∂angles) ≤
      ∫ s, H (circleMap 0 1 s) ∂angles) :
    H 0 + Q 0 ≤ Real.circleAverage (fun z => H z + Q z) 0 1 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * Real.pi)
  rw [angle_average, integral_add hi hj, mul_add]
  linarith only [h]

/-- Translate a slightly smaller open disc, keeping the full unit circle.
The proper background contributes an affine correction whose endpoint
is continuous under the translation, even if the samples meet the divisor. -/
theorem native_disc_terminal_circle : nativeDiscTerminalCircleContract := by
  intro N X _ _ _ _ _ _ _ _ _ _ Ω C₀ C₁ T H ht hm hb hav e D Q₀ Q₁ he ho hd hq G R hr hg V
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact N X
  obtain ⟨r, hr', hr''⟩ := exists_between hr
  let p := e.symm (G 0)
  have h0 : G 0 ∈ e.target := hd (hg _ (mem_ball_self (zero_lt_one.trans hr))).2
  have hp : p ∈ e.source := e.map_target h0
  let A := fun y z => e y - G 0 + G z
  have heq : A p = G := by
    funext z
    simp only [A, p, e.right_inv h0, sub_self, zero_add]
  have hA (z) (hz : z ∈ ball (0 : ℂ) R) : ContinuousAt (Function.uncurry A) (p, z) := by
    have hf : ContinuousAt (fun t : X × ℂ => e t.1) (p, z) :=
      (e.continuousAt hp).comp (x := (p, z)) (f := Prod.fst) continuousAt_fst
    have hs : ContinuousAt (fun t : X × ℂ => G t.2) (p, z) :=
      (hg z hz).1.continuousAt.comp (x := (p, z)) (f := Prod.snd) continuousAt_snd
    exact (hf.sub (continuousAt_const (y := G 0))).add hs
  have ha : ∀ᶠ y in 𝓝 p, ∀ z ∈ ball (0 : ℂ) r, ContDiffAt ℂ 2 (A y) z ∧ A y z ∈ D := by
    have hmap : ∀ᶠ y in 𝓝 p, ∀ z ∈ closedBall (0 : ℂ) r, A y z ∈ D := by
      apply (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually
      intro z hz
      have hz' := closedBall_subset_ball hr'' hz
      have h : A p z ∈ D := by rw [heq]; exact (hg _ hz').2
      exact (hA z hz').eventually (ho.eventually_mem h)
    filter_upwards [hmap] with y hy z hz
    exact ⟨contDiffAt_const.add (hg _ (ball_subset_ball hr''.le hz)).1,
      hy _ (ball_subset_closedBall hz)⟩
  let L := fun y s => A y (circleMap 0 1 s)
  let γ := fun y s => e.symm (L y s)
  let b := fun (y : X) (Q : N → ℝ) =>
    2 * Real.pi * Q (A y 0) - ∫ s, Q (L y s) ∂angles
  have hl : ∀ᶠ y in 𝓝 p, Continuous (γ y) ∧ Continuous (fun s => Q₁ (L y s)) := by
    filter_upwards [ha] with y hy
    have hl' : Continuous (L y) := continuous_iff_continuousAt.mpr fun s =>
      (hy _ (angle_mem r hr' s)).1.continuousAt.comp (continuous_circleMap 0 1).continuousAt
    have hD (s) : L y s ∈ D := (hy _ (angle_mem r hr' s)).2
    exact ⟨continuous_iff_continuousAt.mpr fun s =>
      (e.symm.continuousAt (hd (hD s))).comp hl'.continuousAt,
      continuous_iff_continuousAt.mpr fun s =>
        (hq _ (hD s)).2.1.continuousAt.comp hl'.continuousAt⟩
  have hd' (z) (hz : z ∈ ball (0 : ℂ) R) : A p z ∈ D := by
    rw [heq]
    exact (hg z hz).2
  have hc : ContinuousAt (fun y => b y Q₁) p := by
    have hx := mem_ball_self (x := (0 : ℂ)) (zero_lt_one.trans hr)
    have hj : ContinuousAt (fun y => A y 0) p :=
      (hA 0 hx).comp (f := fun y => (y, 0)) (continuousAt_id.prodMk_nhds continuousAt_const)
    have hQ := (hq _ (hd' _ hx)).2.1.continuousAt.comp (f := fun y => A y 0) hj
    refine (hQ.const_mul (2 * Real.pi)).sub ?_
    apply angle_continuous p (fun y z => Q₁ (A y z)) _ (hl.mono fun _ h => h.2)
    intro z hz
    have hz' := closedBall_subset_ball hr hz
    exact (hq _ (hd' _ hz')).2.1.continuousAt.comp (f := Function.uncurry A) (hA _ hz')
  have hγ (s) : ContinuousAt (fun y => γ y s) p := by
    have h := angle_mem R hr s
    exact (e.symm.continuousAt (hd (hd' _ h))).comp (f := fun y => L y s)
      ((hA _ h).comp (f := fun y => (y, circleMap 0 1 s))
        (continuousAt_id.prodMk_nhds continuousAt_const))
  have hle : 2 * Real.pi * H p + b p Q₁ ≤ ∫ s, H (γ p s) ∂angles := by
    refine hav angles p γ (2 * Real.pi) (fun y => b y Q₁) (by positivity) hc
      (hl.mono fun _ h => h.1.measurable) (ae_of_all _ hγ) ?_
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ha, e.open_source.eventually_mem hp] with y hy hy'
    refine ⟨fun t => (1 - t / T) * b y Q₀ + (t / T) * b y Q₁, ?_, ?_⟩
    · have hu : Tendsto (fun t : ℝ => t / T) (𝓝[<] T) (𝓝 1) := by
        have hv : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
        simpa only [div_self ht.ne'] using hv.div_const T
      have ho' : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] T) (𝓝 1) := tendsto_const_nhds
      simpa only [sub_self, zero_mul, one_mul, zero_add] using
        ((ho'.sub hu).mul_const (b y Q₀)).add (hu.mul_const (b y Q₁))
    refine Eventually.of_forall fun t w hw => ?_
    have h := corrected_mean C₀ C₁ e D Q₀ Q₁ he hd hq (A y) r hr' hy (t / T) w hw
    have hcenter : e.symm (A y 0) = y := by simp only [A, sub_add_cancel, e.left_inv hy']
    dsimp only at h
    rw [hcenter] at h
    exact h
  obtain ⟨B, hB⟩ := hb
  have hi : Integrable (fun s => H (γ p s)) angles :=
    (integrable_const B).mono' (hm.comp hl.self_of_nhds.1.measurable).aestronglyMeasurable
      (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hB _)
  have h := finish_mean (fun z => H (e.symm (A p z))) (fun z => Q₁ (A p z)) hi
    (angle_integrable _ hl.self_of_nhds.2) (by rw [heq]; simpa only [γ, L, b, heq] using hle)
  rw [heq] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow
end
