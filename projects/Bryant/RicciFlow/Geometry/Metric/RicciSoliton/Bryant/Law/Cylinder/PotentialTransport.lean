/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical

/-! # Potential height along the actual steady canonical flow

The tensor blow-down follows the flow of minus the potential gradient.
Hamilton's identity gives the derivative of the height exactly. An exterior
inverse-height scalar bound then estimates the transport error uniformly up to
any fixed fraction of the base height. -/

noncomputable section
open Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.RicciFlow.Soliton
open BryantBlueprint

namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The canonical trajectory is parametrized by the unscaled elapsed soliton time. -/
theorem potential_hasDerivAt_on_orbit (hs : SteadySolitonEquations g f) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (fun x => gradFun g (-(f : M → ℝ)) x)) (s : ℝ) :
    HasDerivAt (fun u => f (γ u)) (metricScalarAt g (γ s) - 1) s := by
  have h := hasDerivAt_df_comp_integralCurve (I := I₄) (f : M → ℝ) f.contMDiff _ hγ s
  change HasDerivAt (fun u => f (γ u))
    (mvfderiv (I := I₄) (f : M → ℝ) (γ s) (gradFun g (-(f : M → ℝ)) (γ s))) s at h
  rw [← Connection.gradFun_metricDual_mvfderiv g] at h
  change HasDerivAt (fun u => f (γ u)) (g.inner (γ s) (gradFun g f (γ s))
    (gradFun g (fun y => -f y) (γ s))) s at h
  rw [Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) (γ s)), map_neg] at h
  convert h using 1
  linarith [hs.hamilton (γ s)]

/-- Control of the potential on a whole segment. For `s ≤ br`, `b < 1`,
the right-hand side is bounded independently of the base height `r`. -/
theorem potential_transport_bound (hs : PositiveSolitonChart g f) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (fun x => gradFun g (-(f : M → ℝ)) x))
    {K S : ℝ} (hR : ∀ x, S ≤ f x → f x * metricScalarAt g x ≤ K)
    {s : ℝ} (ht : 0 ≤ s) (hex : S ≤ f (γ 0) - s) (hpos : 0 < f (γ 0) - s) :
    0 ≤ f (γ s) - (f (γ 0) - s) ∧
      f (γ s) - (f (γ 0) - s) ≤ (K / (f (γ 0) - s)) * s := by
  let F := fun u => f (γ u) + u
  have hd (u : ℝ) : HasDerivAt F (metricScalarAt g (γ u)) u := by
    simpa only [Pi.add_def, id_eq, sub_add_cancel, F] using!
      (potential_hasDerivAt_on_orbit hs.toSteadySolitonEquations hγ u).add (hasDerivAt_id u)
  have hmono : Monotone F := monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv ▸ (hs.scalar_pos (γ u)).le)
  have hlow (u : ℝ) (hu : u ∈ Icc 0 s) : f (γ 0) - s ≤ f (γ u) := by
    have h := hmono hu.1
    change f (γ 0) + 0 ≤ f (γ u) + u at h
    linarith [hu.2]
  have hbound (u : ℝ) (hu : u ∈ Icc 0 s) :
      deriv F u ≤ K / (f (γ 0) - s) := by
    rw [(hd u).deriv, le_div_iff₀ hpos]
    have h := hR (γ u) (hex.trans (hlow u hu))
    have hm := mul_le_mul_of_nonneg_right (hlow u hu) (hs.scalar_pos (γ u)).le
    linarith only [h, hm]
  have hle := (convex_Icc 0 s).image_sub_le_mul_sub_of_deriv_le
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
    (fun u hu => hbound u (interior_subset hu)) 0 ⟨le_rfl, ht⟩ s ⟨ht, le_rfl⟩ ht
  have h₀ := hmono ht
  dsimp only [F] at hle h₀
  constructor <;> linarith

/-- Specialization to the canonical flow constructed from completeness of the steady soliton. -/
theorem canonical_potential_transport [SigmaCompactSpace M] [ConnectedSpace M]
    (hs : PositiveSolitonChart g f) (hcomp : RiemannianMetricComplete g) (x : M)
    {K S : ℝ} (hR : ∀ y, S ≤ f y → f y * metricScalarAt g y ≤ K)
    {s : ℝ} (ht : 0 ≤ s) (hex : S ≤ f x - s) (hp : 0 < f x - s) :
    let Φ := canonicalFlowMap g (-f) 0 hcomp hs.soliton
    0 ≤ f (Φ s x) - (f x - s) ∧ f (Φ s x) - (f x - s) ≤ K / (f x - s) * s := by
  let γ := fun u => canonicalFlowMap g (-f) 0 hcomp hs.soliton u x
  have hγ : IsMIntegralCurve γ (fun p => gradFun g (-(f : M → ℝ)) p) :=
    curveAt_integralCurve _ _ x
  have h₀ : γ 0 = x := congrFun (canonicalFlowMap_zero g (-f) 0 hcomp hs.soliton) x
  simpa only [h₀] using potential_transport_bound hs hγ hR ht (h₀ ▸ hex) (h₀ ▸ hp)

end BryantLaw
