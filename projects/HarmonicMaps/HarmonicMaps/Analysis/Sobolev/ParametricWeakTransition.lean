/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.ParametricWeakDifferential
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphTransition

/-! # Weak differentials under retained chart transitions

Both coordinate witnesses are supplied and pair against the same original
metric weak gradient. Their exact chain rule holds on the actual overlap.
-/
noncomputable section
open Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Retained sourcewise pairings against one original weak gradient give the
exact overlap chain rule for those same coordinate witnesses. -/
theorem weakDifferential_eq_comp_chart_transition
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hx : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) a) Ψx.source)
    (hy : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) a) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w a,
      (DeGiorgi.weakDifferential hx z w) a =
        g.inner (Ψx z) (G a (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w a,
      (DeGiorgi.weakDifferential hy z w) a =
        g.inner (Ψy z) (G a (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    {z : E} (hz : z ∈ (Ψx.trans Ψy.symm).source) :
    DeGiorgi.weakDifferential hx z =
      (DeGiorgi.weakDifferential hy ((Ψx.trans Ψy.symm) z)).comp
        (fderiv ℝ (Ψx.trans Ψy.symm) z) := by
  apply ContinuousLinearMap.ext
  intro w
  apply PiLp.ext
  intro a
  change (DeGiorgi.weakDifferential hx z w) a =
    (DeGiorgi.weakDifferential hy ((Ψx.trans Ψy.symm) z)
      (fderiv ℝ (Ψx.trans Ψy.symm) z w)) a
  have hTy : (Ψx.trans Ψy.symm) z ∈ Ψy.source :=
    Ψy.toPartialEquiv.map_target hz.2
  have he : Ψy ((Ψx.trans Ψy.symm) z) = Ψx z :=
    Ψy.apply_symm_apply hz.2
  have hchain := PartialDiffeomorph.mfderiv_trans_symm_apply Ψx Ψy hz w
  have hpX := hpairx z hz.1 w a
  have hpY := hpairy ((Ψx.trans Ψy.symm) z) hTy
    (fderiv ℝ (Ψx.trans Ψy.symm) z w) a
  -- Freeze tangent vectors as model vectors before rewriting their base point.
  let B : M → E → ℝ := fun q v => g.inner q (G a q) v
  change _ = B (Ψx z) (mfderiv 𝓘(ℝ, E) I Ψx z w) at hpX
  let v : E := mfderiv 𝓘(ℝ, E) I Ψy ((Ψx.trans Ψy.symm) z)
    (fderiv ℝ (Ψx.trans Ψy.symm) z w)
  change _ = B (Ψy ((Ψx.trans Ψy.symm) z)) v at hpY
  rw [he] at hpY
  have hv : B (Ψx z) v = B (Ψx z) (mfderiv 𝓘(ℝ, E) I Ψx z w) :=
    congrArg (B (Ψx z)) hchain
  exact hpX.trans (hpY.trans hv).symm

/-- A geometric operator error gives a directional squared weak-derivative
error, with the actual second-chart energy density and no dimension factor. -/
theorem norm_weakDifferential_sub_chart_comparison_sq_le
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hx : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) a) Ψx.source)
    (hy : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) a) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w a,
      (DeGiorgi.weakDifferential hx z w) a =
        g.inner (Ψx z) (G a (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w a,
      (DeGiorgi.weakDifferential hy z w) a =
        g.inner (Ψy z) (G a (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    {z : E} (hz : z ∈ (Ψx.trans Ψy.symm).source)
    (A : E →L[ℝ] E) {η : ℝ}
    (hD : ‖fderiv ℝ (Ψx.trans Ψy.symm) z - A‖ ≤ η) (w : E) :
    ‖DeGiorgi.weakDifferential hx z w -
        DeGiorgi.weakDifferential hy ((Ψx.trans Ψy.symm) z) (A w)‖ ^ 2 ≤
      η ^ 2 * DeGiorgi.weakEnergyDensity hy ((Ψx.trans Ψy.symm) z) * ‖w‖ ^ 2 := by
  let T := Ψx.trans Ψy.symm
  let D : E →L[ℝ] E := fderiv ℝ T z
  have hchain := weakDifferential_eq_comp_chart_transition
    Ψx Ψy hx hy hpairx hpairy hz
  change DeGiorgi.weakDifferential hx z =
    (DeGiorgi.weakDifferential hy (T z)).comp D at hchain
  change ‖D - A‖ ≤ η at hD
  have hη : 0 ≤ η := (norm_nonneg _).trans hD
  have hvec : ‖(D - A) w‖ ≤ η * ‖w‖ :=
    ((D - A).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg w))
  have hs := (sq_le_sq₀ (norm_nonneg ((D - A) w))
    (mul_nonneg hη (norm_nonneg w))).mpr hvec
  rw [mul_pow] at hs
  have hdiff : DeGiorgi.weakDifferential hx z w -
      DeGiorgi.weakDifferential hy (T z) (A w) =
      DeGiorgi.weakDifferential hy (T z) ((D - A) w) := by
    rw [hchain]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
  change ‖DeGiorgi.weakDifferential hx z w -
      DeGiorgi.weakDifferential hy (T z) (A w)‖ ^ 2 ≤
    η ^ 2 * DeGiorgi.weakEnergyDensity hy (T z) * ‖w‖ ^ 2
  rw [hdiff]
  calc
    ‖DeGiorgi.weakDifferential hy (T z) ((D - A) w)‖ ^ 2 ≤
        DeGiorgi.weakEnergyDensity hy (T z) * ‖(D - A) w‖ ^ 2 :=
      DeGiorgi.norm_weakDifferential_apply_sq_le hy (T z) ((D - A) w)
    _ ≤ DeGiorgi.weakEnergyDensity hy (T z) * (η ^ 2 * ‖w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hs (DeGiorgi.weakEnergyDensity_nonneg hy (T z))
    _ = η ^ 2 * DeGiorgi.weakEnergyDensity hy (T z) * ‖w‖ ^ 2 := by ac_rfl

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
