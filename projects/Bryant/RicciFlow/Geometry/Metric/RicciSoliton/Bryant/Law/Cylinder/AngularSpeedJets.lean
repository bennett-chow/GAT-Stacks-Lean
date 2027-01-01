/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.AngularSpeedGerm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingScalarFactor

/-! # Uniform jets of the axial derivative of the angular metric -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "D" => ℝ × Cart
local notation "Tan" => NormalEndChart.polarTangent
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- Derivatives of the axial metric evolution through order `n` require only
Ricci and normal-speed derivatives through that same order. -/
theorem movingAngularForm_axialJets (C : NormalEndChart g f) (hsol : PositiveSolitonChart g f)
    {ι : Type*} {L : Filter ι} {R t : ι → ℝ} {p : ι → D} {P₀ : D} {n : ℕ}
    (hR : Tendsto R L atTop) (hp : Tendsto p L (𝓝 P₀)) (hP₀ : P₀.2 ≠ 0)
    (hpos : ∀ i, 0 < R i) {A : ι → Two} {K : ι → Set Cart}
    (P : ∀ i, PullbackGerm (normalMovingChart C (R i) (t i) (hpos i))
      (scaleMetric (R i)⁻¹ (inv_pos.mpr (hpos i)) g) (A i) (K i))
    (hcover : ∀ i, pointFromLogPolar (p i) ∈ (P i).region)
    (hsmall : ∀ᶠ i in L, polarOriginalScalar C (R i) (t i) (pointFromLogPolar (p i)) < 1)
    (hV : SmoothMovingJets L (pointFromLogPolar ∘ p) n
      (fun i x => (1 - polarOriginalScalar C (R i) (t i) x)⁻¹))
    (hRic : ∀ v w : Cart, MovingJetBound L (pointFromLogPolar ∘ p) n
      (fun i x => ricciTensor (P i).metric x v w)) (v w : Cart) :
    MovingJetBound L p n (fun i => timePartial (movingAngularForm C (R i) (t i) v w)) := by
  let Ψ := pointFromLogPolar
  have hy := hp.snd_nhds.eventually_ne hP₀
  have hsΨ : SmoothMovingJets L p n (fun _ => Ψ) :=
    SmoothMovingJets.fixed hp (pointFromLogPolar_smooth hP₀)
      (hy.mono fun i hi => pointFromLogPolar_smooth hi)
  have hsm := Eventually.of_forall (f := L) fun i => modelRicciGram_smooth (P i).metric (Ψ (p i))
  have hB : SmoothMovingJets L (Ψ ∘ p) n (fun i => modelRicciGram (P i).metric) :=
    ⟨hsm,MovingJetBound.bilinearForm_of_components hsm hRic⟩
  have htang (v : Cart) : SmoothMovingJets L p n (fun _ q => Tan q.2 v) := by
    have ht {q : D} (hq : q.2 ≠ 0) : ContDiffAt ℝ ∞ (fun z : D => Tan z.2 v) q :=
      (NormalEndChart.polarTangent_smoothAt v hq).comp q contDiffAt_snd
    exact SmoothMovingJets.fixed hp (ht hP₀) (hy.mono fun i hi => ht hi)
  have hrad : SmoothMovingJets L p n (fun _ q => (Real.exp q.1)^2) := by
    have h : ContDiff ℝ ∞ (fun q : D => (Real.exp q.1)^2) := by fun_prop
    exact SmoothMovingJets.fixed hp h.contDiffAt (.of_forall fun _ => h.contDiffAt)
  have hscale : Tendsto (fun i => 2 / √(R i)) L (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hR)).const_mul 2
  have hcoef := (SmoothMovingJets.constant_limit (p := p) (n := n) hscale).mul (hsΨ.comp hV)
  have hE := hrad.mul ((hsΨ.comp hB).apply_pair (htang v) (htang w))
  apply (hcoef.mul hE).bound.congr
  filter_upwards [hy,hsmall] with i hi hsi
  have hψ := (pointFromLogPolar_smooth hi).continuousAt
  have hr := (normalMovingChart_source_iff C (hpos i)).mp ((P i).inside (hcover i))
  have hS := (polarOriginalScalar_smoothAt C hr.1 hr.2).continuousAt.comp hψ
  filter_upwards [continuous_snd.continuousAt.eventually_ne hi,
    hψ ((P i).region.isOpen.mem_nhds (hcover i)), hS.eventually (gt_mem_nhds hsi)]
    with z hz hz' hsz
  exact (timePartial_angular_germ C hsol (hpos i) (P i) hz hz' hsz v w).symm

end BryantLaw
