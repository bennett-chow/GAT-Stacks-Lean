/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffGerm

/-! # The proper caloric barrier on the actual scaled canonical flow -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- Adding the exact forced-heat correction makes the proper potential caloric. -/
def conjugateFundamentalProperBarrier (hn : normalizedGradientRicciSoliton g f)
    (Q a t : ℝ) (x : M) : ℝ :=
  2/Q*(t-a)+1+scalarCanonicalPotential hn (t/Q) x

theorem conjugateFundamentalProperBarrier_joint_smooth
    (hn : normalizedGradientRicciSoliton g f) {Q : ℝ} (hQ : 0 < Q) (a : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (conjugateFundamentalProperBarrier hn Q a))
      (Iio Q ×ˢ (univ : Set M)) := by
  intro p hp
  have ht := (div_lt_one hQ).mpr hp.1
  have hF := (scalarCanonicalPotential_joint_smoothAt hn ht p.2).comp p
    ((contMDiffAt_fst.div_const Q).prodMk contMDiffAt_snd)
  exact (((contMDiffAt_const.mul (contMDiffAt_fst.sub contMDiffAt_const)).add
    contMDiffAt_const).add hF).contMDiffWithinAt

theorem conjugateFundamentalProperBarrier_lower
    (hn : normalizedGradientRicciSoliton g f) {Q a t : ℝ} (hQ : 0 < Q)
    (hat : a ≤ t) (ht : t < Q) (x : M) :
    1 ≤ conjugateFundamentalProperBarrier hn Q a t x ∧
      scalarCanonicalPotential hn (t/Q) x ≤ conjugateFundamentalProperBarrier hn Q a t x := by
  have hF := scalarCanonicalPotential_nonneg hn ((div_lt_one hQ).mpr ht) x
  have htime : 0 ≤ 2/Q*(t-a) := mul_nonneg (by positivity) (sub_nonneg.mpr hat)
  dsimp [conjugateFundamentalProperBarrier]
  constructor <;> linarith

theorem conjugateFundamentalProperBarrier_heat
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q a t : ℝ} (hQ : 0 < Q) (ht : t < Q) (x : M) :
    HasDerivAt (fun s => conjugateFundamentalProperBarrier hn Q a s x)
      (laplacian (LeviCivita (localSignScaledMetric hn Q hQ t))
        (localSignScaledMetric hn Q hQ t) (conjugateFundamentalProperBarrier hn Q a t) x) t := by
  let G := localSignScaledMetric hn Q hQ t
  let F := scalarCanonicalPotential hn (t/Q)
  have hF := scalarCanonicalPotential_smooth hn (t/Q)
  have hgrad := (gradientFun_contMDiffAt G (hF.contMDiffAt (x := x))).mdifferentiableAt
    (by simp)
  have hl : laplacian (LeviCivita G) G (conjugateFundamentalProperBarrier hn Q a t) x =
      laplacian (LeviCivita G) G F x :=
    laplacian_add_const _ _ _ (Eventually.of_forall (hF.mdifferentiable (by simp))) hgrad
  have hd := ((((hasDerivAt_id t).sub_const a).const_mul (2/Q)).add_const 1).add
    (scaledPotential_forced_heat hn hdim hQ ht x)
  convert hd using 1
  · rfl
  · rw [hl]
    dsimp only [G,F]
    ring

end RicciFlow.VolumeDichotomy
