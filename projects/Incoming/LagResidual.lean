/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted application of Peng Lu's scalar and frame comparisons
in OriginalDiscLagTraceSources.lean to the incoming heat equation.
-/
import OriginalDiscLagTraceSources

/-! # A uniform bound for the heat operator on the terminal lag

In a moving real orthonormal frame every diagonal entry of the
endpoint form lies between zero and the reciprocal of the horizontal
constant. The trace bound is independent of both proper times.
-/

noncomputable section
open Set Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

local notation "II" => 𝓘(ℝ, E)
local notation "J" => canonicalRealTangentJ (E := E) (M := M)

/-- After a fixed delay the lagged potential is a bounded trial on every
proper slab, with one bound on its heat operator up to the terminal time. -/
theorem lag_residual (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {p T c : ℝ} {h : SmoothRiemannianMetric II M} {R : M → ℝ} {B χ B₁ : Form E M 2}
    {f ν : ℝ → C^∞⟮II, M; ℝ⟯} (hp : p ∈ Ioo 0 T)
    (path : nativeDiscAffineClockPath h f S.family.metric R B χ T)
    (hv : nativeAffinePotentialPath S p T f ν)
    (hsign : ∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ B x e + T * χ x e)
    (hend : B + T • χ = B₁) (hc : 0 < c)
    (hhor : ∀ t ∈ Ico p T, ∀ x, ∀ u : TangentSpace II x,
      c * B₁ x ![u, J x u] ≤ (S.family.metric t).inner x u u) :
    let W := fun t => (T - t) • ν t + f t
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioo p T, ∀ b ∈ Ioo s T,
      nativeBoundedTrial s b T W ∧ ∀ r ∈ Ioc s b, ∀ x,
        |deriv (fun t => W t x) r - ΔG (S.family.metric r) (W r) x| ≤ C := by
  intro W
  let g := S.family.metric
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have ht (t) (h : t ∈ Ioo p T) : t ∈ Ioo 0 T := ⟨hp.1.trans h.1, h.2⟩
  obtain ⟨hsmooth, he⟩ := native_disc_lag_trace S hS p T f ν B χ hv
    (fun t h => (path.2.2.2.1 t (ht t h)).2)
  obtain ⟨U, _, hu, _⟩ := native_disc_affine_speed h f g R B χ T path hsign p hp
  refine ⟨d * (1 / c) + d, add_nonneg (mul_nonneg hd (one_div_pos.mpr hc).le) hd, ?_⟩
  intro s hs b hb
  have sub : Icc s b ⊆ Ioo p T := fun _ h => ⟨hs.1.trans_le h.1, h.2.trans_lt hb.2⟩
  constructor
  · refine ⟨hsmooth.continuousOn.mono (prod_mono_left sub),
      hsmooth.mono (prod_mono_left (Ioo_subset_Ioo_left hs.1.le)), U, ?_⟩
    intro t h x
    have ht' := sub h
    have hv' := (hv.2.2.2.1 t ht' x).unique (path.2.2.1 t (ht t ht') x)
    change |(T - t) * ν t x + f t x| ≤ U
    rw [hv']
    exact (hu t ⟨ht'.1.le, ht'.2⟩ x).2.2.2
  intro r hr x
  have hr' := sub (Ioc_subset_Icc_self hr)
  let e := smoothOrthoFrameBasis (g r) x
  let a := fun i => B₁ x ![e i, J x (e i)]
  have ha (i) : 0 ≤ a i := by
    unfold a
    rw [← hend]
    exact hsign x (e i)
  have hbnd (i) : a i ≤ 1 / c := by
    apply (le_div_iff₀' hc).mpr
    refine (hhor r ⟨hr'.1.le, hr'.2⟩ x (e i)).trans_eq ?_
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      (CurvedMapEnergy.frame_orthonormal (g r) x i i).trans (ite_eq_left rfl)
  have hlo : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  have hhi : ∑ i, a i ≤ d * (1 / c) := by
    refine (Finset.sum_le_sum fun i _ => hbnd i).trans_eq ?_
    simp only [d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [(he r hr' x).2, hend]
  change |(∑ i, a i) - d| ≤ d * (1 / c) + d
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hlo, abs_of_nonneg hd]
  exact add_le_add hhi le_rfl

end MMPCheck
end
