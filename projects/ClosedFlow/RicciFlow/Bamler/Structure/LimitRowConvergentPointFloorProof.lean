/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceTailChildren
import RicciFlow.Bamler.Structure.LimitRowGlueMapsCoreToAlong
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowFloorPointsCloseProof
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMapsSliceCaptureProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-! # Floors of row points converging to a regular point (Lane C)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(c),
l.5430), direction "only if"; Bamler III, arXiv:2009.03243v2, Theorem 15.45(c)′ (`ℛ ⊆ ℛ*`).

`limitRowConvergentPointFloor : LimitRowConvergentPointFloorStatement E` (child of
`CodimTwoBadRowSliceConvergenceTailChildren.lean`), unconditionally. Proof by contradiction:
if no floor `ρ > 0` holds eventually, extract a subsequence `j` along which the floor `1/(m+1)`
fails at `x (j m)`. On the window `(-a - 1, 0)` (`exists_setting_restrict`) take a gluing core
`G` along `κ ∘ j ∘ ns` tied to the convergence (`limitRowGlueMapsCoreTendsto'`) and its glued
maps `D` (`toSpacetimeMapsAlong'`). Then `p ∈ ℛ*` (`limitRowRegularStar`); `D.map_k p → p`
within `C` with floors (`radius_lower`, `density_lower` on `{p}`); hence
`d(x_k, D.map_k p) → 0` (`limitRowFloorPointsClose'`), so eventually `x_k = D.map_k z'` with
`z'` in a compact neighbourhood `K'` of `p` in `ℛ_{-a}` (`limitRowSpacetimeMapsSliceCapture`),
and the floors of `D` on `K'` give a floor `ρ'` at `x_k`, contradicting `1/(m+1) < ρ'`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The floors are monotone in `ρ`: a floor `ρ'` gives every floor `0 < ρ ≤ ρ'`. -/
theorem LimitRow.RegularScaleFloor'.mono {Y : ℝ} {Z : LimitRow.{u} E Y} {s ρ ρ' : ℝ}
    {x : Z.M} (h : Z.RegularScaleFloor' s ρ' x) (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ') :
    Z.RegularScaleFloor' s ρ x :=
  ⟨(ENNReal.ofReal_le_ofReal hρρ').trans h.1, h.2.trans (inv_anti₀ hρ hρρ')⟩

/-- Within-`C` convergence of limit-row points passes to subsequences. -/
theorem LimitRowAlongPointsConverge.comp' [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {x : ∀ n, (Z (φ (σ n))).M} {p : R.flow.SpaceTime}
    (h : LimitRowAlongPointsConverge C σ s x p) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    LimitRowAlongPointsConverge C (fun k => σ (κ k)) (fun k => s (κ k)) (fun k => x (κ k)) p := by
  obtain ⟨xs, hxs, hc⟩ := h
  exact ⟨fun k => xs (κ k), fun k => hxs (κ k),
    MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hκ hc⟩

/-- **Floors of row points converging within `C` to a regular point** (Theorem 9.31(c)). -/
theorem limitRowConvergentPointFloor : LimitRowConvergentPointFloorStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a ha κ hκ x p hp hpt hxp
  by_contra hcon
  push Not at hcon
  -- the window `(-a - 1, 0)`
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict htol (-a - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hιc : Continuous (sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E)) :=
    continuous_subtype_val.comp MetricFlow.SliceManifold.continuous_val
  have hιt : ∀ z : MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E),
      ((sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z).time : ℝ) = -a :=
    fun z => MetricFlow.SliceManifold.time_val z
  have hιs : ∀ z : MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E),
      sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z ∈
        limitRowStar Z φ R C N (-a - 1) hI hIn hcompat := fun z =>
    mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htol hZ hS hI hIn hcompat
      (z : R.flow.regularPart).2 (by rw [hιt z]; exact ⟨by linarith, by linarith⟩)
  have hpstar : p ∈ limitRowStar Z φ R C N (-a - 1) hI hIn hcompat :=
    mem_limitRowStar_of_regularStar (limitRowRegularStar.{u} E) htol hZ hS hI hIn hcompat hp
      (by rw [hpt]; exact ⟨by linarith, by linarith⟩)
  -- a subsequence along which the floors `1 / (m + 1)` fail
  have hfreq : ∀ m : ℕ, ∃ᶠ k in atTop, N ≤ k ∧
      ¬ (Z (φ (κ k))).RegularScaleFloor' a (1 / ((m : ℝ) + 1)) (x k) := fun m =>
    ((hcon _ (by positivity)).and_eventually (eventually_ge_atTop N)).mono
      fun k hk => ⟨hk.2, hk.1⟩
  obtain ⟨j, hj, hjP⟩ := Filter.extraction_forall_of_frequently hfreq
  -- glued maps along `κ ∘ j ∘ ns`, tied to the convergence
  obtain ⟨ns, hns, G, hG⟩ := limitRowGlueMapsCoreTendsto'.{u} Y Z htol φ R C hZ (-a - 1) N
    hlt hS hI hIn hcompat (fun m => κ (j m)) (hκ.comp hj)
  have hκ₀ : StrictMono (fun k => κ (j (ns k))) := hκ.comp (hj.comp hns)
  let D := G.toSpacetimeMapsAlong' htol hZ hlt hS hκ₀
  -- `p` as a point of the slice manifold
  obtain ⟨ψ, hψ, ⟨b, s'⟩, hb⟩ := hp
  have hdim : ψ.dim = Module.finrank ℝ E := D.dim_eq ψ (b, s') (by rw [hb]; exact hpstar)
  let z : MetricFlow.SliceManifold R.flow (-a) (Module.finrank ℝ E) :=
    ⟨⟨p, ⟨ψ, hψ, ⟨b, s'⟩, hb⟩⟩, hpt, ψ, hdim, ψ.mem_range_toRegularPartChart hψ ⟨_, hb⟩⟩
  have hzp : sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z = p := rfl
  -- floors of `D` on a compact neighbourhood of `p` in `ℛ_{-a}`
  obtain ⟨K', hK'c, hzK'⟩ := exists_compact_mem_nhds z
  set Q := sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) '' K' with hQ
  have hQc : IsCompact Q := hK'c.image hιc
  have hQs : Q ⊆ limitRowStar Z φ R C N (-a - 1) hI hIn hcompat := by
    rintro _ ⟨z', -, rfl⟩
    exact hιs z'
  have hQt : ∀ θ ∈ Q, (θ.time : ℝ) = -a := by
    rintro _ ⟨z', -, rfl⟩
    exact hιt z'
  have hpQ : p ∈ Q := ⟨z, mem_of_mem_nhds hzK', hzp⟩
  obtain ⟨r, hr, hrQ⟩ := D.radius_lower Q hQc hQs
  obtain ⟨η, hη, c, hc, hcQ⟩ := D.density_lower Q hQc hQs
  set ρ' := min r (|-Real.log c - (Module.finrank ℝ E : ℝ) / 2 *
    Real.log (4 * Real.pi * a)| + 1)⁻¹ with hρ'def
  have hρ' : 0 < ρ' := lt_min hr (inv_pos.mpr (by positivity))
  have hfloorQ : ∀ᶠ k in atTop, ∀ θ ∈ Q,
      (Z (φ (κ (j (ns k))))).RegularScaleFloor' a ρ' (D.map k θ) := by
    filter_upwards [hrQ, hcQ] with k hk1 hk2 θ hθ
    refine limitRow_regularScaleFloor'_of_floors _ hr hc _ ?_ ?_
    · have h := hk1 θ hθ
      rwa [hQt θ hθ] at h
    · have h := hk2 0 ⟨by linarith, hη.le⟩ θ hθ
      rwa [hQt θ hθ] at h
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp hfloorQ
  have hσ₀ : StrictMono (fun k : ℕ => k + K0) := fun _ _ h => Nat.add_lt_add_right h K0
  -- the row points converge to `p` along `κ ∘ j ∘ ns`
  have hxp' : LimitRowAlongPointsConverge C κ (fun _ => -a) x p := hxp
  have hx' : LimitRowAlongPointsConverge C (fun k => κ (j (ns k))) (fun _ => -a)
      (fun k => x (j (ns k))) p := hxp'.comp' (hj.comp hns)
  -- the glued points converge to `p`
  have hsmem : ∀ k, -a ∈ Ico (Z (φ (((fun m => κ (j m)) ∘ ns) k))).shiftStart 0 := by
    intro k
    have hk : N ≤ κ (j (ns k)) := (hjP (ns k)).1.trans (hκ.id_le _)
    have h := hlt (κ (j (ns k)) - N)
    rw [Nat.sub_add_cancel hk] at h
    exact ⟨by simp only [Function.comp]; linarith, by linarith⟩
  have hy0 := hG p hpstar (fun _ => -a) (by rw [hpt]; exact tendsto_const_nhds) hsmem
  have hy : LimitRowAlongPointsConverge C (fun k => κ (j (ns (k + K0)))) (fun _ => -a)
      (fun k => D.map (k + K0) p) p := hy0.comp' hσ₀
  have hd := limitRowFloorPointsClose'.{u} Y Z htol φ R C hZ a ha ρ' hρ'
    (fun k => κ (j (ns k))) hκ₀ (fun k => k + K0) hσ₀ (fun _ => -a)
    (fun k => x (j (ns k))) (fun k => D.map (k + K0) p) p (Eventually.of_forall fun _ => rfl)
    (fun k => hK0 (k + K0) (Nat.le_add_left _ _) p hpQ) hx' hy
  have hd' : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      riemannianEDistOf ((Z (φ (κ (j (ns (k + K0)))))).S.base.metric
          ((Z (φ (κ (j (ns (k + K0)))))).T + -a))
        (D.map (k + K0) (sliceManifoldInclusion' R.flow (-a) (Module.finrank ℝ E) z))
        (x (j (ns (k + K0)))) < ENNReal.ofReal r := by
    intro r hr
    filter_upwards [hd r hr] with k hk
    rw [← sub_eq_add_neg, hzp, riemannianEDistOf_comm]
    exact hk
  have hcap := limitRowSpacetimeMapsSliceCapture.{u} Y Z φ R C N (-a - 1) hI hIn hcompat
    (fun k => κ (j (ns k))) D (-a) z (hιs z) (fun k => k + K0) hσ₀
    (fun k => x (j (ns (k + K0)))) hd' K' hzK'
  -- the floor `ρ'` at the row points, against the failing floors `1 / (m + 1)`
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ'
  obtain ⟨k, hk, hkm⟩ := (hcap.and (eventually_ge_atTop m)).exists
  obtain ⟨z', hz'K, -, hxe⟩ := hk
  have hfl : (Z (φ (κ (j (ns (k + K0)))))).RegularScaleFloor' a ρ' (x (j (ns (k + K0)))) := by
    rw [hxe]
    exact hK0 (k + K0) (Nat.le_add_left _ _) _ ⟨z', hz'K, rfl⟩
  have hle : 1 / ((ns (k + K0) : ℝ) + 1) ≤ ρ' := by
    have h1 : (m : ℝ) ≤ ns (k + K0) := by
      exact_mod_cast hkm.trans ((Nat.le_add_right k K0).trans (hns.id_le _))
    have h2 : 1 / ((ns (k + K0) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  exact (hjP (ns (k + K0))).2 (hfl.mono (by positivity) hle)

end RicciFlow.Bamler.Structure
