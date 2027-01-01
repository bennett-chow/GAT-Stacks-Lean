/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.FunctionalAnalysis.SymmetricSemigroupInjectivity
import RicciFlow.Analysis.HeatKernel.RegularExhaustionSmoothKernel
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Strong
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Strict positivity of the canonical exhaustion kernel

An actual compact smooth nonzero L2 input and semigroup injectivity give a positive
kernel value. The spatial strong maximum principle and symmetry propagate it to
every pair on a connected manifold. No conservation or ambient completeness is assumed.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

theorem regularExhaustionHeat_injective (t : ℝ) (ht : 0 ≤ t) :
    Function.Injective (regularExhaustionHeatSemigroup I g t) :=
  (regularExhaustionHeatSemigroup I g).injective_of_symmetric
    (regularExhaustionHeatSemigroup_inner I g) t ht

theorem regularExhaustionHeatDensity_exists_pos [Nonempty M] (t : ℝ) (ht : 0 < t) :
    ∃ x y : M, 0 < regularExhaustionHeatDensity I g t x y := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let c : M := Classical.choice inferInstance
  let η : SmoothBumpFunction I c := Classical.choice inferInstance
  have hη : MemLp (η : M → ℝ) 2 μ := η.contMDiff.continuous.memLp_of_hasCompactSupport
    η.hasCompactSupport
  let F : L2 := hη.toLp η
  have hF : F ≠ 0 := by
    intro heq
    have hae : (η : M → ℝ) =ᵐ[μ] (0 : M → ℝ) := by
      have h := hη.coeFn_toLp.symm
      change (η : M → ℝ) =ᵐ[μ] (F : M → ℝ) at h
      rw [heq] at h
      exact h.trans (Lp.coeFn_zero ℝ 2 μ)
    have he := Measure.eq_of_ae_eq hae η.contMDiff.continuous continuous_const
    have hc := congrFun he c
    rw [η.eq_one] at hc
    norm_num at hc
  by_contra hn
  push Not at hn
  have hz (x y : M) : regularExhaustionHeatKernel I g t ht (x, y) = 0 := by
    apply le_antisymm
    · simpa only [regularExhaustionHeatDensity_pos I g t ht] using hn x y
    · exact regularExhaustionHeatKernel_nonneg I g t ht x y
  have hvalue (x : M) : regularExhaustionSmoothHeat I g t ht F x = 0 := by
    rw [← regularExhaustionHeatKernel_integral I g t ht F x]
    simp only [hz, zero_mul, integral_zero]
  have hheat : regularExhaustionHeatSemigroup I g t F = 0 := by
    apply Lp.ext
    have h := (regularExhaustionSmoothHeat_ae I g t ht F).symm
    filter_upwards [h, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with x hx hzero
    exact hx.trans ((hvalue x).trans hzero.symm)
  apply hF
  apply regularExhaustionHeat_injective I g t ht.le
  simpa only [map_zero] using hheat

theorem regularExhaustionHeatDensity_propagate_pos [ConnectedSpace M]
    (t : ℝ) (ht : 0 < t) (x c : M)
    (hc : 0 < regularExhaustionHeatDensity I g t x c) (y : M) :
    0 < regularExhaustionHeatDensity I g t x y := by
  let a := t / 2
  have ha : 0 < a := half_pos ht
  let u : ℝ → M → ℝ := fun s z => regularExhaustionHeatDensity I g (s + a) x z
  have hp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) : 0 < s + a := by linarith [hs.1]
  have hspace (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) (_hspos : 0 < s) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := regularExhaustionHeatDensity_smooth I g _ (hp s hs) x
  have hderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) (z : M) :
      HasDerivAt (fun r => u r z)
        (laplacian (DifferentialGeometry.Geometry.Connection.LeviCivita g) g (u s) z) s := by
    have h := (regularExhaustionHeatDensity_heat_equation I g (s + a) (hp s hs) x z).comp s
      ((hasDerivAt_id s).add_const a)
    simpa only [mul_one, Function.comp_def, id_eq, u] using h
  have hcont : ContinuousOn (fun q : ℝ × M => u q.1 q.2) (spacetimeSlab (M := M) a) := by
    apply (regularExhaustionHeatDensity_joint_smooth I g x).continuousOn.comp
      ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
    intro q hq
    exact ⟨hp q.1 hq.1, mem_univ q.2⟩
  have hn (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) (z : M) : 0 ≤ u s z := by
    change 0 ≤ regularExhaustionHeatDensity I g (s + a) x z
    rw [regularExhaustionHeatDensity_pos I g _ (hp s hs)]
    exact regularExhaustionHeatKernel_nonneg I g _ (hp s hs) x z
  have hsuper (s : ℝ) (hs : s ∈ Icc (0 : ℝ) a) (hspos : 0 < s) (z : M) :
      0 ≤ derivWithin (fun r => u r z) (Icc 0 a) s - ΔG g ⟨u s, hspace s hs hspos⟩ z := by
    rw [(hderiv s hs z).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha s hs)]
    rw [laplacian_levi_eq g (hspace s hs hspos) z, sub_self]
  have hca : 0 < u a c := by
    have he : a + a = t := by dsimp [a]; ring
    change 0 < regularExhaustionHeatDensity I g (a + a) x c
    rw [he]
    exact hc
  have h := scalar_strong_maximum_principle_fixed_metric_spatial g ha u hcont hn
    (fun s hs _ z => (hderiv s hs z).differentiableAt.differentiableWithinAt)
    hspace hsuper hca y
  have he : a + a = t := by dsimp [a]; ring
  change 0 < regularExhaustionHeatDensity I g (a + a) x y at h
  simpa only [he] using h

theorem regularExhaustionHeatDensity_strict_pos [ConnectedSpace M]
    (t : ℝ) (ht : 0 < t) (x y : M) :
    0 < regularExhaustionHeatDensity I g t x y := by
  obtain ⟨c, d, hcd⟩ := regularExhaustionHeatDensity_exists_pos I g t ht
  have hcx := regularExhaustionHeatDensity_propagate_pos I g t ht c d hcd x
  have hxc : 0 < regularExhaustionHeatDensity I g t x c := by
    rw [regularExhaustionHeatDensity_pos I g t ht] at hcx ⊢
    rw [regularExhaustionHeatKernel_symmetric I g t ht x c]
    exact hcx
  exact regularExhaustionHeatDensity_propagate_pos I g t ht x c hxc y
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
