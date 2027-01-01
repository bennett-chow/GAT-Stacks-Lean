/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.SignedDistanceCoordinates
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphCorestriction

/-! # The actual landmark inverse on the same fourfold prefix window

Corestrict the inverse of the supplied physical landmark
chart once, before choosing the normalization scale or any Sobolev map. For the
half-normalized plane family, a finite-image point zeta has landmark coordinate
2 lambda zeta. Its fourfold variable w = 4 zeta therefore uses the physical map
F(w) = Psi((lambda / 2) w). The existing actual inverse bound supplies the exact
coefficient beta = 2 at physical scale R0 = lambda / 2.

The original open source, physical chart, actual target and inverse are retained.
Only genuine chart evaluations are asserted on B4 or the stated target window.
There is no energy certificate, constructed plane family or mass conclusion.
-/

noncomputable section

open Bundle Function Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The supplied landmark chart determines one original-U inverse chart for
every later admissible fourfold normalization. Its metric estimate is derived
from the actual landmark inverse, without an assumed Lipschitz conclusion. -/
theorem exists_landmark_inverse_fourfold_pullback
    (g : SmoothRiemannianMetric I M) (p₀ : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p₀ 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
      let Rc := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
      let D := Rc / 4
      let Φ := signedSquaredDistanceCoordinates g p a
      ∀ Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
        Θ.source = riemannianBallOf g p Rc → EqOn Θ Φ Θ.source →
        Metric.closedBall (0 : E) D ⊆ Θ.target →
        Θ.target = Φ '' riemannianBallOf g p Rc ∧
        ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
          Ψ.source = Θ.target ∧
          Ψ.target = Subtype.val ⁻¹' riemannianBallOf g p Rc ∧
          (∀ z ∈ Θ.target, (Ψ z : M) = Θ.symm z ∧ Φ (Ψ z : M) = z) ∧
          (∀ q : U, Ψ.symm q = Θ q.val) ∧
          (∀ z ∈ Θ.target, mfderiv 𝓘(ℝ, E) I Ψ z =
            mfderiv 𝓘(ℝ, E) I Θ.symm z) ∧
          Metric.closedBall (0 : E) D ⊆ Ψ.source ∧
          ∀ lam : ℝ, 0 < lam → 2 * lam ≤ D →
            let F : E → U := fun w => Ψ ((lam / 2) • w)
            8 * (lam / 2) ≤ ρ ∧
            (∀ w ∈ Metric.ball (0 : E) 4,
              (lam / 2) • w ∈ Ψ.source ∧
              (F w : M) = Θ.symm ((lam / 2) • w) ∧
              Φ (F w : M) = (lam / 2) • w ∧
              (F w : M) ∈ riemannianBallOf g p₀ (3 / 2)) ∧
            (∀ z ∈ Metric.ball (0 : E) 4, ∀ w ∈ Metric.ball (0 : E) 4,
              riemannianEDistOf g (F z).val (F w).val ≤
                ENNReal.ofReal (2 * (lam / 2) * dist z w)) ∧
            ∀ ζ : E, (2 * lam) • ζ ∈ Θ.target →
              (F ((4 : ℝ) • ζ) : M) = Θ.symm ((2 * lam) • ζ) := by
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ
  let Rc := a / (4 * max 1 (Real.sqrt (Module.finrank ℝ E)))
  let D := Rc / 4
  let Φ := signedSquaredDistanceCoordinates g p a
  change ∀ Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞,
    Θ.source = riemannianBallOf g p Rc → EqOn Θ Φ Θ.source →
    Metric.closedBall (0 : E) D ⊆ Θ.target → _
  intro Θ hsource hvalue hbuffer
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρsmall : ρ ≤ 1 / 16 := min_le_left _ _
  have hRc : 0 < Rc := by dsimp only [Rc]; positivity
  have hRca : Rc ≤ a / 4 := by
    have hm : (1 : ℝ) ≤ max 1 (Real.sqrt (Module.finrank ℝ E)) := le_max_left _ _
    have heq : Rc * (4 * max 1 (Real.sqrt (Module.finrank ℝ E))) = a := by
      dsimp only [Rc]
      exact div_mul_cancel₀ _ (by positivity)
    have hh := mul_le_mul_of_nonneg_left hm hRc.le
    nlinarith
  have hphysical : riemannianBallOf g p Rc ⊆ riemannianBallOf g p₀ (3 / 2) := by
    intro q hq
    calc riemannianEDistOf g p₀ q
        ≤ riemannianEDistOf g p₀ p + riemannianEDistOf g p q :=
          riemannianEDistOf_triangle g p₀ p q
      _ < ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal Rc := ENNReal.add_lt_add hp hq
      _ = ENNReal.ofReal (1 + Rc) :=
        (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) hRc.le).symm
      _ ≤ ENNReal.ofReal (3 / 2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hsourceU : Θ.source ⊆ (U : Set M) := by
    rw [hsource]
    exact hphysical.trans
      ((riemannianBallOf_mono g p₀ (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans hBU)
  have hUne : Nonempty U :=
    ⟨⟨p, hBU (riemannianBallOf_mono g p₀ (by norm_num : (1 : ℝ) ≤ 2) hp)⟩⟩
  have htarget : Θ.target = Φ '' riemannianBallOf g p Rc := by
    calc
      Θ.target = Θ '' Θ.source := Θ.toPartialEquiv.image_source_eq_target.symm
      _ = Φ '' Θ.source := Set.image_congr hvalue
      _ = Φ '' riemannianBallOf g p Rc := by rw [hsource]
  obtain ⟨Ψ, hΨsource, hΨtarget, hΨvalue, hΨinverse, hΨderiv⟩ :=
    Topology.PartialDiffeomorph.exists_corestrictOpen Θ.symm U hUne hsourceU
  have hΨs : Ψ.source = Θ.target := hΨsource
  have hΨt : Ψ.target = Subtype.val ⁻¹' riemannianBallOf g p Rc := by
    have ht : Ψ.target = Subtype.val ⁻¹' Θ.source := hΨtarget
    exact ht.trans (congrArg (fun A => Subtype.val ⁻¹' A) hsource)
  have hΨval (z : E) (hz : z ∈ Θ.target) :
      (Ψ z : M) = Θ.symm z ∧ Φ (Ψ z : M) = z := by
    refine ⟨hΨvalue z hz, ?_⟩
    rw [hΨvalue z hz]
    exact (hvalue (Θ.map_target hz)).symm.trans (Θ.right_inv hz)
  have hΨbuffer : Metric.closedBall (0 : E) D ⊆ Ψ.source := by
    rw [hΨs]
    exact hbuffer
  have hinverse := riemannianEDistOf_signedSquaredDistanceCoordinates_symm_le
    g p₀ hK hι hinj hsec p hp a ha haρ Θ hsource hvalue
  refine ⟨htarget, Ψ, hΨs, hΨt, hΨval, hΨinverse, hΨderiv, hΨbuffer, ?_⟩
  intro lam hlam hlamD
  change 2 * lam ≤ D at hlamD
  let F : E → U := fun w => Ψ ((lam / 2) • w)
  change 8 * (lam / 2) ≤ ρ ∧ _
  have hwindow : 8 * (lam / 2) ≤ ρ := by
    have hDρ : D ≤ ρ / 32 := by
      dsimp only [D]
      linarith only [hRca, haρ]
    linarith only [hlamD, hDρ, hρ]
  have hscaled (w : E) (hw : w ∈ Metric.ball (0 : E) 4) :
      (lam / 2) • w ∈ Θ.target := by
    apply hbuffer
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ lam / 2)]
    have hn : ‖w‖ < 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    have hh := mul_lt_mul_of_pos_left hn (by positivity : 0 < lam / 2)
    linarith
  refine ⟨hwindow, ?_, ?_, ?_⟩
  · intro w hw
    have hs := hscaled w hw
    have hsΨ : (lam / 2) • w ∈ Ψ.source := hΨs.symm ▸ hs
    have htΨ : F w ∈ Ψ.target := Ψ.map_source hsΨ
    have hFw : (F w : M) ∈ riemannianBallOf g p Rc := by
      change (Ψ ((lam / 2) • w) : M) ∈ riemannianBallOf g p Rc
      rw [hΨt] at htΨ
      exact htΨ
    exact ⟨hsΨ, (hΨval _ hs).1, (hΨval _ hs).2, hphysical hFw⟩
  · intro z hz w hw
    change riemannianEDistOf g (Ψ ((lam / 2) • z)).val (Ψ ((lam / 2) • w)).val ≤ _
    rw [(hΨval _ (hscaled z hz)).1, (hΨval _ (hscaled w hw)).1]
    calc
      _ ≤ ENNReal.ofReal (2 * dist ((lam / 2) • z) ((lam / 2) • w)) :=
        hinverse _ (hscaled z hz) _ (hscaled w hw)
      _ = ENNReal.ofReal (2 * (lam / 2) * dist z w) := by
        rw [dist_smul₀, Real.norm_of_nonneg (by positivity : 0 ≤ lam / 2)]
        congr 1
        ring
  · intro ζ hζ
    have hscale : (lam / 2) • ((4 : ℝ) • ζ) = (2 * lam) • ζ := by
      rw [smul_smul]
      congr 1
      ring
    change (Ψ ((lam / 2) • ((4 : ℝ) • ζ)) : M) = Θ.symm ((2 * lam) • ζ)
    rw [hscale]
    exact (hΨval _ hζ).1

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
