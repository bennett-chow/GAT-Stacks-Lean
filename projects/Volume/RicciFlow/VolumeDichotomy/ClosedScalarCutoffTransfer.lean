/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedScalarIntegralTransfer

/-! # A kernel mass cutoff controls the scalar integral on each closed row -/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.VolumeDichotomy
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩


/-- A compactly transported cutoff may miss large positive scalar curvature.
The error is controlled by the pole scalar, a lower bound at the left slice
and the kernel mass omitted during the slab. The positive parameter can be
chosen after the pole and before choosing the cutoff. -/
theorem closed_scalar_integral_le_cutoff
    {J : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 4) {a u v T : ℝ} (p : N) {K : KernelFunction N}
    (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T) (hflow : Ioo a T ⊆ J.regular)
    (hau : a ≤ u) (huv : u ≤ v) (hvT : v < T) (hc : Icc u T ⊆ J.carrier)
    {L : ℝ} (hL : ∀ x, L ≤ S.scalar u x)
    (ζ : N → ℝ) (hζ : Continuous ζ) (hrange : ∀ x, ζ x ∈ Icc (0 : ℝ) 1)
    {c : ℝ} (hc₀ : 0 < c) :
    let ν := conjugateKernelMeasure S.base.metric K T p
    (∫ t in u..v, ∫ x, S.scalar t x ∂ν t) ≤
      (∫ t in u..v, ∫ x, ζ x * S.scalar t x ∂ν t) + c * (2 * (S.scalar T p - L)) +
      (4*c)⁻¹ * (∫ t in u..v, ∫ x, 1-ζ x ∂ν t) := by
  intro ν
  let F := fun (f : ℝ → N → ℝ) t => ∫ x, f t x ∂ν t
  have hsc : ContinuousOn (Function.uncurry S.scalar) (Icc u v ×ˢ univ) :=
    hS.scalarCont.mono (prod_mono ((Icc_subset_Icc le_rfl hvT.le).trans hc) Subset.rfl)
  have hz : ContinuousOn (fun z : ℝ × N => ζ z.2) (Icc u v ×ˢ univ) :=
    (hζ.comp continuous_snd).continuousOn
  have hF (f : ℝ → N → ℝ) (hf : ContinuousOn (Function.uncurry f) (Icc u v ×ˢ univ)) :
      IntervalIntegrable (F f) volume u v := by
    have hh := hK.continuousOn_conjugate_moving_integral hg ((hau.trans huv).trans_lt hvT)
      le_rfl p (fun _ ht => ⟨hau.trans ht.1,ht.2.trans hvT.le⟩) f hf
    exact (show ContinuousOn (F f) (uIcc u v) by
      simpa only [uIcc_of_le huv] using hh).intervalIntegrable
  let zR := fun t x => ζ x * S.scalar t x
  let sq := fun t x => S.scalar t x ^ 2
  let rem := fun (_ : ℝ) (x : N) => 1-ζ x
  have hi := hF zR (hz.mul hsc)
  have hi₂ := hF sq (hsc.pow 2)
  have hi₃ := hF rem (continuousOn_const.sub hz)
  have hh := intervalIntegral.integral_mono_on huv (hF _ hsc)
    ((hi.add (hi₂.const_mul c)).add (hi₃.const_mul (4*c)⁻¹)) (fun t ht => by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate (hau.trans ht.1)
      (ht.2.trans hvT.le) le_rfl p
    have hs : Continuous (S.scalar t) := (metricScalar_smooth (S.base.metric t)).continuous
    have hi' (f : N → ℝ) (hf : Continuous f) : Integrable f (ν t) :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ x, S.scalar t x ∂ν t) ≤ (∫ x, zR t x ∂ν t) + c * (∫ x, sq t x ∂ν t) +
      (4*c)⁻¹ * (∫ x, rem t x ∂ν t)
    have hzR : Integrable (zR t) (ν t) := hi' _ (hζ.mul hs)
    have hsq : Integrable (sq t) (ν t) := hi' _ (hs.pow 2)
    have hrem : Integrable (rem t) (ν t) := hi' _ (continuous_const.sub hζ)
    have hpair : Integrable (fun x => zR t x + c * sq t x) (ν t) := hzR.add (hsq.const_mul c)
    rw [← integral_const_mul,← integral_const_mul,← integral_add hzR (hsq.const_mul c),
      ← integral_add hpair (hrem.const_mul (4*c)⁻¹)]
    apply integral_mono (hi' _ hs) ((hzR.add (hsq.const_mul c)).add (hrem.const_mul _))
    intro x
    have hpos : 0 ≤ 1-ζ x := sub_nonneg.mpr (hrange x).2
    have hyoung : S.scalar t x ≤ c * S.scalar t x ^ 2 + (4*c)⁻¹ := by
      rw [inv_eq_one_div]
      have hm : 0 < 4*c := by positivity
      have hq : (S.scalar t x - c * S.scalar t x ^ 2) * (4*c) ≤ 1 := by
        nlinarith only [sq_nonneg (2*c*S.scalar t x-1)]
      linarith only [(le_div_iff₀ hm).mpr hq]
    have hpart := mul_le_mul_of_nonneg_left hyoung hpos
    have hrest := mul_nonneg (hrange x).1 (mul_nonneg hc₀.le (sq_nonneg (S.scalar t x)))
    dsimp [zR,sq,rem]
    nlinarith only [hpart,hrest])
  change (∫ t in u..v, F S.scalar t) ≤ (∫ t in u..v, F zR t + c * F sq t + (4*c)⁻¹ * F rem t) at hh
  rw [intervalIntegral.integral_add (hi.add (hi₂.const_mul c)) (hi₃.const_mul _),
    intervalIntegral.integral_add hi (hi₂.const_mul c),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hh
  have hsecond := closed_scalar_square_integral_le S hS hdim p hK hg hflow hau huv hvT hc hL
  apply hh.trans
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsecond hc₀.le)) le_rfl

end RicciFlow.VolumeDichotomy
