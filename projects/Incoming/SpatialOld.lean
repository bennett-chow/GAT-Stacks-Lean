/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialOldInputs
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClassBounds

/-! # Smoothing a bounded old potential on the resolution -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

variable [T2Space G] [CompactSpace G]

open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.DifferentialForm (pullback)
local notation "Sc" => C^∞⟮I, G; ℝ⟯


open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.DifferentialForm (pullback_add pullback_smul)
open private lift_cut from OriginalDiscCurrentCutSources
open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
open private closed_add closed_smul from RicciFlow.Analysis.Complex.LocalPotentialEnergyConvergence
open private dd shift translate dd_shift convex_lower
  from RicciFlow.Geometry.Flow.RicciFlow.NativeLeviCutoffs
open private rho_bounds from RicciFlow.Analysis.Calculus.ConvexLogCutoff

/-- The cutoff is affine on any fixed compact subset eventually.
The old potential need only be bounded and smooth on the open set. -/
theorem spatial_old (Ω : TopologicalSpace.Opens G) [SigmaCompactSpace Ω]
    (h : SmoothRiemannianMetric I G) (A : Form E G 2)
    (f L : C^∞⟮I, Ω; ℝ⟯) (δ : ℕ → ℝ) : SpatialOld Ω h A f L δ := by
  unfold SpatialOld
  intro β p dense kh cl sem bound hs hl hk hL hd lim
  obtain ⟨B, hb, size⟩ := bound
  obtain ⟨c, hc, aff⟩ := rho_spec.2.2.2.2.2.2
  let b := B + 2
  let u := fun j => f + δ j • L
  let F := fun j => translate (u j) b
  have supp (j : ℕ) : HasCompactSupport ⇑(F j) := by
    refine (hk ((-b - B) / δ j)).of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_minimal _ (hk _).isClosed
    intro x hx
    by_contra hneg
    change ¬ (-b - B) / δ j ≤ L x at hneg
    have hu := (lt_div_iff₀ (hd j)).mp (lt_of_not_ge hneg)
    apply hx
    change rho (f x + δ j * L x + b) = 0
    exact rho_spec.2.2.1 _ (by linarith only [hu, (abs_le.mp (size x)).2])
  have cβ : IsClosedReal11 β :=
    ⟨kh.2, (native_disc_class_bounds h isCompact_univ kh).1⟩
  have sign (j : ℕ) (x : Ω) (v : TangentSpace I x) :
      0 ≤ (p (A + δ j • β) + dd (F j)) x ![v, J x v] := by
    let z := ![v,J x v]
    have ha : 0 ≤ p A x z := by
      dsimp only [p, z]
      simp only [DifferentialForm.pullback_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
        mfderiv_subtype_val_apply]
      rw [HolomorphicPullbackHarmonic.canonicalJ_restrictOpen]
      exact sem.2 x.val v
    have hp : 0 ≤ p β x z := by
      dsimp only [p, z, β]
      rw [HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen,
        canonicalFundamentalForm_apply _ (kahler_open h kh Ω).1, (kahler_open h kh Ω).1]
      exact metric_inner_self_nonneg _ _ _
    have he : dd (u j) = dd f + δ j • dd L := by
      have eq := manifoldDdc_add J f.contMDiff (δ j • L).contMDiff (u j).contMDiff
      erw [manifoldDdc_smul J (δ j) L.contMDiff (δ j • L).contMDiff] at eq
      exact eq
    have coeff := rho_spec.2.2.2.2.1 (shift (u j) b x)
    have heq : p (A + δ j • β) = p A + δ j • p β := by
      unfold p
      rw [pullback_add, pullback_smul]
    rw [heq]
    change 0 ≤ (p A + δ j • p β) x z + dd (F j) x z
    apply le_trans _ (add_le_add_right
      (convex_lower (h.restrictOpen Ω) (kahler_open h kh Ω) (shift (u j) b) x v) _)
    rw [dd_shift, he]
    have pos : 0 ≤ p A x z + δ j * p β x z := add_nonneg ha (mul_nonneg (hd j).le hp)
    have hf : 0 ≤ p A x z + dd f x z := hs x v
    have hls : 0 ≤ p β x z + dd L x z := hL x v
    change 0 ≤ p A x z + δ j * p β x z + deriv rho (shift (u j) b x) *
      (dd f x z + δ j * dd L x z)
    linarith only [mul_nonneg coeff.1 (add_nonneg hf (mul_nonneg (hd j).le hls)),
      mul_le_mul_of_nonneg_right coeff.2 pos]
  choose w _ same ok using fun j => lift_cut Ω (fun x => mem_closure_iff_frequently.mp (dense x))
    _ (closed_add A _ cl (closed_smul (δ j) β cβ)) (F j) (supp j) (sign j)
  let r := fun j => shift (w j) (c - b)
  have eq (j) (x : Ω) :
      r j x.val = rho (f x + δ j * L x + b) + (c - b) := by
    change w j x.val + _ = _
    rw [same]
    rfl
  have fixed (K : Set Ω) (hk : IsCompact K) :
      ∃ U : Set Ω, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ j in atTop, ∀ x ∈ U, r j x.val = f x + δ j * L x := by
    obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn L.contMDiff.continuous.continuousOn
    refine ⟨{x | -M - 1 < L x}, isOpen_lt continuous_const L.contMDiff.continuous, ?_, ?_⟩
    · intro x hx
      change -M - 1 < L x
      linarith [(neg_le_abs (L x)).trans (hM x hx)]
    have ht : Tendsto (fun j => δ j * (-M - 1)) atTop (𝓝 0) := by
      simpa only [zero_mul] using lim.mul_const (-M - 1)
    filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with j hj
    intro x hx
    have bot := mul_le_mul_of_nonneg_left (le_of_lt (show -M - 1 < L x from hx)) (hd j).le
    have arg : 1 ≤ f x + δ j * L x + b := by
      dsimp only [b]
      linarith only [bot, hj, (abs_le.mp (size x)).1]
    rw [eq, aff _ arg]
    ring
  refine ⟨r, ⟨b, ?_⟩, ?_, fixed, ?_⟩
  · intro j y
    have closed : IsClosed {x | |r j x| ≤ b} :=
      isClosed_le (r j).contMDiff.continuous.abs continuous_const
    refine closure_minimal ?_ closed (dense y)
    intro y hy
    let x : Ω := ⟨y, hy⟩
    change |r j x.val| ≤ b
    rw [eq]
    let z := f x + δ j * L x + b
    have top : z ≤ B + b := by
      dsimp only [z]
      linarith only [(abs_le.mp (size x)).2, mul_nonpos_of_nonneg_of_nonpos (hd j).le (hl x)]
    change |rho z + _| ≤ b
    rcases le_total 0 z with hz | hz
    · have bounds := rho_bounds hz
      exact abs_le.mpr ⟨by linarith [bounds.1, hc.1],
        by linarith [bounds.2, hc.2, show b = B + 2 from rfl]⟩
    rw [rho_spec.2.2.1 z hz]
    exact abs_le.mpr ⟨by linarith [hc.1], by dsimp only [b]; linarith [hc.2]⟩
  · intro x
    obtain ⟨U, _, sub, good⟩ := fixed {x} isCompact_singleton
    have hx : Tendsto (fun j => f x + δ j * L x) atTop (𝓝 (f x)) := by
      simpa only [zero_mul, add_zero] using (lim.mul_const (L x)).const_add (f x)
    exact hx.congr' (good.mono fun j hj => (hj x (sub (mem_singleton x))).symm)
  intro j x v
  rw [← manifoldDdc_eq_localDdc _ (r j).contMDiff]
  change 0 ≤ _ + dd (shift (w j) (c - b)) x ![v, J x v]
  rw [dd_shift]
  exact (ok j).2 x v


end MMPCheck.Projective
end
