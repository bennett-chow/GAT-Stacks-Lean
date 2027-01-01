/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundGrid
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Recovering the whole relative marking from finitely many cylinder distances -/
noncomputable section
open Set Filter MeasureTheory Asymptotics Topology
open DifferentialGeometry
open scoped Topology Asymptotics RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

/-- The two angular grids can be arbitrary vector-space bases in their
respective open patches. Bounds on their matrix entries give the same
order of displacement in operator norm, with no continuity assumed. -/
theorem linear_displacement_of_observed_inner_products {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι κ : Type*} [Finite ι] [Finite κ] (X : Module.Basis ι ℝ E) (Y : Module.Basis κ ℝ E)
    {α : Type*} {l : Filter α} (A : α → E →L[ℝ] E) (A₀ : E →L[ℝ] E) (r : α → ℝ)
    (h : ∀ i j, (fun s => ⟪X i, A s (Y j)⟫ - ⟪X i, A₀ (Y j)⟫) =O[l] r) :
    (fun s => A s - A₀) =O[l] r := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let D : (E →L[ℝ] E) →L[ℝ] (ι → κ → ℝ) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j => (innerSL ℝ (X i)).comp (ContinuousLinearMap.apply ℝ E (Y j))
  have hD : Function.Injective D := by
    intro U V he
    have hb : U.toLinearMap = V.toLinearMap := by
      apply Y.ext
      intro j
      apply ext_inner_left ℝ
      intro z
      have h (i) : ⟪X i, U (Y j)⟫ = ⟪X i, V (Y j)⟫ := congrFun (congrFun he i) j
      rw [← X.sum_repr z]
      simp only [sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (h i)
    ext v
    exact DFunLike.congr_fun hb v
  have hc := LinearMap.isClosedEmbedding_of_injective (f := D.toLinearMap)
    (LinearMap.ker_eq_bot.mpr hD)
  obtain ⟨K,hK⟩ := D.antilipschitz_of_injective_of_isClosed_range hD hc.isClosed_range
  have hgrid : (fun s => D (A s) - D A₀) =O[l] r :=
    isBigO_pi.mpr fun i => isBigO_pi.mpr fun j => h i j
  refine (IsBigO.of_bound (K : ℝ) ?_).trans hgrid
  filter_upwards with s
  simpa only [← dist_eq_norm] using hK.le_mul_dist (A s) A₀

/-- Two target heights recover the derivative of every affine axial
coordinate, including an unknown orientation and translation. -/
theorem differentiableWithinAt_affine_placement {ε c : ℝ → ℝ} {u v : ℝ} (huv : u ≠ v)
    {S : Set ℝ} {T : ℝ}
    (hu : DifferentiableWithinAt ℝ (fun s => ε s * u + c s) S T)
    (hv : DifferentiableWithinAt ℝ (fun s => ε s * v + c s) S T) :
    DifferentiableWithinAt ℝ ε S T ∧ DifferentiableWithinAt ℝ c S T := by
  have he : (fun s => ((ε s * u + c s) - (ε s * v + c s)) / (u - v)) = ε := by
    ext s
    apply (div_eq_iff (sub_ne_zero.mpr huv)).mpr
    ring
  have hε := he ▸ (hu.sub hv).div_const (u - v)
  have hc : (fun s => (ε s * u + c s) - ε s * u) = c := funext fun s => by ring
  exact ⟨hε,hc ▸ hu.sub (hε.mul_const u)⟩

/-- Entries in two possibly very small open angular grids suffice to
recover the whole orthogonal angular marking from intrinsic distances.
The normalized shrinking time and the two target axial heights vary. -/
theorem roundGrid_operator_displacement {ι κ : Type*} [Finite ι] [Finite κ]
    (X : Module.Basis ι ℝ (Euc 4)) (Y : Module.Basis κ ℝ (Euc 4))
    (x : ι → RoundLink) (y : κ → RoundLink) (hx : ∀ i, (x i : Euc 4) = X i)
    (hy : ∀ j, (y j : Euc 4) = Y j) (A : ℝ → Euc 4 →L[ℝ] Euc 4)
    (w : ℝ → κ → RoundLink) (hw : ∀ s j, (w s j : Euc 4) = A s (y j))
    (t : ℝ → Iio (0 : ℝ)) (u z : ℝ → ℝ) {S : Set ℝ} {T : ℝ}
    (ht : DifferentiableWithinAt ℝ (fun s => (t s : ℝ)) S T)
    (hu : DifferentiableWithinAt ℝ u S T) (hz : DifferentiableWithinAt ℝ z S T)
    (hd : ∀ i j, DifferentiableWithinAt ℝ
      (fun s => roundCylinderLength (t s) (x i, u s) (w s j, z s) ^ 2) S T) :
    (fun s => A s - A T) =O[𝓝[S] T] (fun s => s - T) := by
  apply linear_displacement_of_observed_inner_products X Y
  intro i j
  simpa only [hx, hw, hy] using roundGrid_inner_displacement t (fun _ => x i)
    (fun s => w s j) u z ht hu hz (hd i j)

end BryantBlueprint.SphericalEnd
