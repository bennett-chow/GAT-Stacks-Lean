/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PositivePoleKernelTransport
import RicciFlow.VolumeDichotomy.LocalSignTime
import RicciFlow.VolumeDichotomy.RescaledKernelHeatBounds

/-! # A jointly smooth centered splitting coordinate with one compact support -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The fixed-row cutoff in Appendix B. Its potential retains its time-dependence. -/
def cutoffCenteredCoordinate (hn : normalizedGradientRicciSoliton g f)
    (Q : ℝ) (x : M) (χ : ℝ → ℝ) (L s : ℝ) (y : M) : ℝ :=
  localSignCenteredPotential hn Q (f x) s y * χ (scalarCanonicalPotential hn (s / Q) y / L)

theorem scalarCanonicalPotential_joint_smoothAt (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (scalarCanonicalPotential hn)) (t,x) := by
  have htd : t ∈ canonicalTimeDomain 1 := by rw [mem_canonicalTimeDomain_iff]; linarith
  change ContMDiffAt _ _ _ (fun p : ℝ × M =>
    (1-p.1) * f (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 p.1) p.2)) _
  simp only [canonicalFlowDiffeomorph_apply]
  exact (contMDiffAt_const.sub contMDiffAt_fst).mul
    (f.contMDiff.contMDiffAt.comp (t,x) (canonicalFlowMap_contMDiffAt g f 1 hn.1 hn.2.1 htd x))

/-- Smoothness extends strictly beyond any compact splitting band below Q. -/
theorem cutoffCenteredCoordinate_joint_smooth (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q : ℝ} (hQ : 0 < Q) (x : M) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (L : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (cutoffCenteredCoordinate hn Q x χ L))
      (Iio Q ×ˢ (univ : Set M)) := by
  intro p hp
  have ht := (div_lt_one hQ).mpr (show p.1 < Q from hp.1)
  have hF : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => scalarCanonicalPotential hn (z.1/Q) z.2) p :=
    (scalarCanonicalPotential_joint_smoothAt hn ht p.2).comp p
      ((contMDiffAt_fst.div_const Q).prodMk contMDiffAt_snd)
  have hU : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => localSignCenteredPotential hn Q (f x) z.1 z.2) p := by
    simp_rw [rescaled_centered_eq_heat hn hdim hQ]
    exact contMDiffAt_const.mul ((hF.add (contMDiffAt_const.mul
      (contMDiffAt_fst.div_const Q))).sub contMDiffAt_const)
  exact (hU.mul (hχ.contMDiff.contMDiffAt.comp p (hF.div_const L))).contMDiffWithinAt

/-- The potential is nonincreasing at each fixed spatial point in canonical time. -/
theorem scalarCanonicalPotential_antitone (hn : normalizedGradientRicciSoliton g f) (x : M) :
    AntitoneOn (fun t => scalarCanonicalPotential hn t x) (Iio 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Iio _)
  · intro t ht
    exact (localSign_scalarPotential_time_derivative hn ht x).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ Iio (1:ℝ) := interior_subset ht
    exact (localSign_scalarPotential_time_derivative hn ht' x).differentiableAt
      |>.differentiableWithinAt
  · intro t ht
    have h : t ∈ Iio (1:ℝ) := interior_subset ht
    rw [(localSign_scalarPotential_time_derivative hn h x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [show t < 1 from h])
      (scalarCanonicalScalar_nonneg hn h x)

/-- One compact set contains every time-slice support up to b<Q. This follows
from potential monotonicity and properness of the original normalized potential. -/
theorem cutoffCenteredCoordinate_uniform_support [NeZero (Module.finrank ℝ E)]
    (hn : normalizedGradientRicciSoliton g f) {Q b L : ℝ} (hQ : 0 < Q) (hb : b < Q)
    (hL : 0 < L) (x : M) {χ : ℝ → ℝ} (hχ : ∀ z, 2 ≤ z → χ z = 0) :
    ∃ K : Set M, IsCompact K ∧ ∀ s ≤ b,
      Function.support (cutoffCenteredCoordinate hn Q x χ L s) ⊆ K := by
  let θ := 1-b/Q
  have ht := (div_lt_one hQ).mpr hb
  have hθ : 0 < θ := sub_pos.mpr ht
  let D := canonicalPoleDiffeomorph hn (b/Q)
  let K := (f : M → ℝ) ⁻¹' Icc 0 (2*L/θ)
  have hK := (normalizedGradientRicciSoliton_potential_isProperMap hn).isCompact_preimage
    (isCompact_Icc (a := (0 : ℝ)) (b := 2*L/θ))
  refine ⟨D ⁻¹' K,D.toHomeomorph.isCompact_preimage.mpr hK,?_⟩
  intro s hs y hy
  have huse : scalarCanonicalPotential hn (s/Q) y < 2*L := by
    by_contra! hh
    apply hy
    simp only [cutoffCenteredCoordinate,hχ _ ((le_div_iff₀ hL).mpr hh),mul_zero]
  have hle := div_le_div_of_nonneg_right hs hQ.le
  have hmono := scalarCanonicalPotential_antitone hn y (hle.trans_lt ht) ht hle
  change θ * f (D y) ≤ _ at hmono
  exact ⟨normalizedGradientRicciSoliton_potential_nonneg hn _,(le_div_iff₀ hθ).mpr
    (by linarith [hmono.trans huse.le, mul_comm θ (f (D y))])⟩

end RicciFlow.VolumeDichotomy
