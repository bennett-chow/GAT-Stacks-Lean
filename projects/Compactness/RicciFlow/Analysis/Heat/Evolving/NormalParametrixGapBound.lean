/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixDiagonal

/-!
# First-order time-gap control for the actual parametrix

The genuine Banach derivative bound on positive gaps and actual convergence to
its input imply the first-order estimate, on the same chart cores and with a
constant chosen before the input. The diagonal value is the original input.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]

/-- The actual parametrix extended by its input at equal times satisfies a
uniform first-order time-gap estimate with exactly two extra finite derivatives. -/
theorem NormalParametrixAtlas.exists_uniform_operatorJetCurve_gap_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J)
    {T : Set ℝ} (hT : IsCompact T) (hTJ : T ⊆ J) (hconv : Convex ℝ T) (N m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) φ),
      let inputNorm := ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖
      ∃ hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ, ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
        ‖d.operatorJetCurveWithDiagonal b g Q hJ N m s φ hφm t -
            finiteChartJetObservation d.cores m φ hφm‖ ≤
          C * (t - s) * inputNorm := by
  classical
  obtain ⟨C, hC, hb⟩ := d.exists_uniform_operatorJetCurve_derivative_bound
    b g hJ₀ hg Q hQ hJ hJJ₀ hT hTJ hconv N m
  refine ⟨C, hC, ?_⟩
  intro φ hφ
  have hφm : ContMDiff I 𝓘(ℝ, ℝ) m φ :=
    hφ.of_le (by exact_mod_cast (show m ≤ m + 2 by omega))
  refine ⟨hφm, ?_⟩
  intro s hs t ht hst
  by_cases he : t = s
  · subst t
    simp only [operatorJetCurveWithDiagonal, Function.update_self, sub_self, norm_zero,
      mul_zero, zero_mul, le_refl]
  have hst' : s < t := lt_of_le_of_ne hst (Ne.symm he)
  let u := d.operatorJetCurve b g Q hJ N m s φ hφ.continuous
  let B := C * ‖finiteChartJetObservation d.cores (m + 2) φ hφ‖
  have hsegment : Icc s t ⊆ T := hconv.ordConnected.out hs ht
  have hdiff (r : ℝ) (hr : r ∈ Ioc s t) : DifferentiableAt ℝ u r := by
    obtain ⟨_, hd, _⟩ := hb φ hφ s hs r (hsegment ⟨hr.1.le, hr.2⟩) hr.1
    exact hd.differentiableAt
  have hdb (r : ℝ) (hr : r ∈ Ioc s t) : ‖deriv u r‖ ≤ B := by
    obtain ⟨_, hd, hn⟩ := hb φ hφ s hs r (hsegment ⟨hr.1.le, hr.2⟩) hr.1
    rw [hd.deriv]
    exact hn
  have hinterior (r : ℝ) (hr : r ∈ Ioc s t) : ‖u t - u r‖ ≤ B * (t - r) := by
    have hwithin (x : ℝ) (hx : x ∈ Icc r t) :
        HasDerivWithinAt u (deriv u x) (Icc r t) x :=
      (hdiff x ⟨hr.1.trans_le hx.1, hx.2⟩).hasDerivAt.hasDerivWithinAt
    exact norm_image_sub_le_of_norm_deriv_le_segment' hwithin
      (fun x hx => hdb x ⟨hr.1.trans_le hx.1, hx.2.le⟩) t ⟨hr.2, le_rfl⟩
  have hlim := d.tendsto_operatorJetCurve_right b g hg Q hJ hJJ₀ N m s (hTJ hs) φ hφm
  have hleft : Tendsto (fun r => ‖u t - u r‖) (𝓝[>] s)
      (𝓝 ‖u t - finiteChartJetObservation d.cores m φ hφm‖) :=
    (tendsto_const_nhds.sub hlim).norm
  have hright : Tendsto (fun r => B * (t - r)) (𝓝[>] s) (𝓝 (B * (t - s))) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hevent : ∀ᶠ r in 𝓝[>] s, ‖u t - u r‖ ≤ B * (t - r) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hst')] with r hr hrt
    exact hinterior r ⟨hr, hrt.le⟩
  have hbound := le_of_tendsto_of_tendsto hleft hright hevent
  simpa only [operatorJetCurveWithDiagonal, Function.update_of_ne he, u, B,
    mul_assoc, mul_comm, mul_left_comm] using hbound

end HeatParametrix
