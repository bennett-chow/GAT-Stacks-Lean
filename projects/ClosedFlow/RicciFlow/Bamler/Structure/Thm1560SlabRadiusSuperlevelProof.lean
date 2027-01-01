/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitRadiusProof
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessSlice

/-! # Clauses (v) and (vi) of the limit radius, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_tdrrm` (g) and (h) (l.4750–4760,
proof of (h) l.4862–4867).

## Clause (v): `Thm1560SlabRadiusUnscathedStatement`

`thm1560SlabRadiusUnscathed_of_finite` proves it over the finite-radius child
`Thm1560SlabRadiusFiniteUnscathedStatement`: Bamler II, Theorem 9.24, at each finite radius
`r < r̃(x)`, read in the regular part of `R.flow`. It gives a height `T(r) ∈ (0, r²]` with
`P°(x; r, -r², T(r))` unscathed, and death at `t(x) + T(r)` when `T(r) < r²` and
`t(x) + T(r) < 0`. Fix one radius `r₀ < r̃(x)` and put `T* = min(T(r₀), -t(x))`. At every
radius `r < r̃(x)` the neighbourhood `P°(x; r, -r², min(r², T*))` is unscathed: a time
`s ≥ t(x) + T(r)` below `t(x) + min(r², T*)` would make `x` die at `t(x) + T(r)`, but `x`
survives there by the `r₀` output. The normalized neighbourhoods then exhaust the extended one
(`isExtendedOpenUnscathed_of_normalized`).

## Clause (vi): `Thm1560SlabRadiusSuperlevelStatement`

`thm1560SlabRadiusSuperlevel_of_children` proves it over clause (v) and the volume child
`Thm1560SlabRadiusSuperlevelVolumeStatement`, as in the source's "basic covering argument":
the half-radius balls `B(q, θ/2)` at points `q` of the superlevel set have volume at least
`c > 0` and lie in one set of finite slice volume, so finitely many balls `B(q_j, θ)` cover
the set (`isCompact_closure_slice_of_sliceVolume_lower_bound`); each `B(q_j, θ)` has compact
closure in `ℛ_t` by clause (v), since `r̃(q_j) > θ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Clause (v) -/

variable (E) in
/-- **Child: Theorem 9.24 at a finite radius below `r̃(x)`** (Bamler III, proof of `Lem_tdrrm`
(g), l.4830–4844, citing Bamler II `SYNConvParabNbhd`, journal Theorem 9.24), read in the
regular part `ℛ` of `R.flow`. At a regular point `x` with `t(x) < 0` and a radius
`0 < r < r̃(x)` there is a height `T ∈ (0, r²]` such that `P°(x; r, -r², T)` is unscathed in
`ℛ`, and, if `T < r²` and `t(x) + T < 0`, no point of `P°(x; r, -r², T)` survives to
`t(x) + T`.

*Why true.* Take a window `(a, 0)` with `a < t(x) - r² - 1` of a far tail of `φ ∘ ψ` and a window
family converging to `x` (`thm1560WindowFamilyExtension`). By `Thm1560IsSlabWindowRadius` the
slab radii converge to `r̃(x) > r`, so eventually `r_Rm > r` at the row points, and
`P(x_k; r)` is unscathed in the rows with `|Rm| ≤ r⁻²` and, by the Nash floor on the P-star
neighbourhood of the poles, `|B(x_k, r)| ≥ c > 0`. Theorem 9.24 for the window limit gives
`T` with the two properties in the window; the window is `R` on the times `(a, 0)`, which
contain `(t(x) - r², t(x) + T)` when `t(x) + T ≤ 0`, so both properties pass to `ℛ` of
`R.flow`. (The repository's `selbr_window_rows_thm924` gives this only at radius
`ρ/2 ≤ r̃(x)/(4n)`: the sharp radius needs the row hypotheses of Theorem 9.24 at the full
curvature radius.) -/
def Thm1560SlabRadiusFiniteUnscathedStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ x : R.flow.regularPart, (thm1560Spacetime R.flow hI hIn hcompat).time x < 0 →
        ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Rad x.val →
        ∃ T : ℝ, 0 < T ∧ T ≤ r ^ 2 ∧
          (thm1560Spacetime R.flow hI hIn hcompat).IsOpenUnscathed x r (r ^ 2) T ∧
          (T < r ^ 2 → (thm1560Spacetime R.flow hI hIn hcompat).time x + T < 0 →
            ∀ z ∈ (thm1560Spacetime R.flow hI hIn hcompat).openParabolicNbhd x r (r ^ 2) T,
              (thm1560Spacetime R.flow hI hIn hcompat).time x + T ∉
                (thm1560Spacetime R.flow hI hIn hcompat).survivalTimes z)

/-- **`Thm1560SlabRadiusUnscathedStatement` over the finite-radius child** (Bamler III,
`Lem_tdrrm` (g), l.4750–4755). With `T* = min(T(r₀), -t(x))` for one radius `r₀ < r̃(x)`, the
death clause at the centre makes every finite-radius output reach the height `min(r², T*)`;
the normalized neighbourhoods exhaust the extended one. -/
theorem thm1560SlabRadiusUnscathed_of_finite
    (hfin : Thm1560SlabRadiusFiniteUnscathedStatement.{u} E) :
    Thm1560SlabRadiusUnscathedStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x hx hpos
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat
  obtain ⟨r₀, -, hr₀0, hr₀L⟩ := ENNReal.lt_iff_exists_real_btwn.mp hpos
  have hr₀ : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀0
  obtain ⟨T₀, hT₀, hT₀r, hU₀, -⟩ := hfin Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x hx r₀
    hr₀ hr₀L
  set Tp : ℝ := min T₀ (-𝓢.time x) with hTp_def
  have hTp : 0 < Tp := lt_min hT₀ (neg_pos.mpr hx)
  have hTp₀ : Tp ≤ T₀ := min_le_left _ _
  have hTpx : Tp ≤ -𝓢.time x := min_le_right _ _
  refine ⟨Tp, hTp, 𝓢.isExtendedOpenUnscathed_of_normalized x hpos hTp ?_ ?_⟩
  · calc ENNReal.ofReal Tp ≤ ENNReal.ofReal (r₀ ^ 2) :=
          ENNReal.ofReal_le_ofReal (hTp₀.trans hT₀r)
      _ = ENNReal.ofReal r₀ ^ (2 : ℕ) := ENNReal.ofReal_pow hr₀.le 2
      _ ≤ Rad x.val ^ (2 : ℕ) := pow_le_pow_left' hr₀L.le 2
  · intro r hr hrL
    obtain ⟨T, hT, -, hUr, hdie⟩ := hfin Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x hx r hr
      hrL
    refine ⟨hUr.1, fun y hy s hs => ?_⟩
    obtain ⟨⟨hs1, hs2⟩, hsI⟩ := hs
    by_cases hsT : s < 𝓢.time x + T
    · exact hUr.2 y hy ⟨⟨hs1, hsT⟩, hsI⟩
    · exfalso
      push Not at hsT
      have h1 : s < 𝓢.time x + r ^ 2 := hs2.trans_le (by linarith [min_le_left (r ^ 2) Tp])
      have h2 : s < 𝓢.time x + Tp := hs2.trans_le (by linarith [min_le_right (r ^ 2) Tp])
      have hTlt : T < r ^ 2 := by linarith
      have hneg : 𝓢.time x + T < 0 := by linarith
      have hxP : x ∈ 𝓢.openParabolicNbhd x r (r ^ 2) T := by
        refine ⟨𝓢.mem_parabolicNbhd.mpr ⟨x, 𝓢.mem_sliceBall_self hr, 𝓢.time x,
          ⟨sub_le_self _ (sq_nonneg r), le_add_of_nonneg_right hT.le⟩, 𝓢.survivesTo_self x⟩, ?_⟩
        change 𝓢.time x ∈ Ioo (𝓢.time x - r ^ 2) (𝓢.time x + T)
        exact ⟨sub_lt_self _ (pow_pos hr 2), lt_add_of_pos_right _ hT⟩
      have hmemI : 𝓢.time x + T ∈ R.times :=
        hI.out (𝓢.time_mem x) hsI ⟨le_add_of_nonneg_right hT.le, hsT⟩
      refine hdie hTlt hneg x hxP (hU₀.2 x (𝓢.mem_sliceBall_self hr₀) ⟨⟨?_, ?_⟩, hmemI⟩)
      · linarith [pow_pos hr₀ 2]
      · linarith

/-! ## Clause (vi) -/

variable (E) in
/-- **Child: the volume inputs of the covering argument for `Lem_tdrrm` (h)** (Bamler III,
l.4862–4867). For `x₀` at time `0`, `A, m ≥ 0`, `θ > 0` and `t ∈ [-m, 0)` there are a set `U`
of finite time-`t` slice volume in `ℛ` and `c > 0` such that at every `q ∈ ℛ_t` with
`r̃(q) > θ` and `q ∈ P*(x₀; A, -m)` the ball `B(q, θ/2)` has volume `≥ c` and lies in `U`.

*Why true.* At such `q`, `r̃(q) > θ` puts `q` in `ℛ*` with row points `x_k → q` of curvature
radius `> θ`, so `B(x_k, θ/2)` has volume `≥ c(Y, A, m, θ)` (Bamler III Proposition
`Prop_NN_variation_bound` and Bamler I `HKThmNLC`, on the P-star region of the poles), which
passes to `B(q, θ/2) ⊆ ℛ*_t` (`Lem_tdrrm` (g)). These balls lie in
`U = P*(x₀; A + θ/2, -m) ∩ ℛ*_t` (`regularPartSpacetime_sliceBall_subset_parabolicNeighborhood`),
whose volume is finite by the argument of `Lem_limit_HK_bound` (b). -/
def Thm1560SlabRadiusSuperlevelVolumeStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
          c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ (x₀ : R.flow.SpaceTime), (x₀.time : ℝ) = 0 → ∀ (A m θ : ℝ≥0), 0 < θ →
        ∀ (hb : (x₀.time : ℝ) - (m : ℝ) ∈ R.times) (t : ℝ), (x₀.time : ℝ) - (m : ℝ) ≤ t →
          t < 0 →
          ∃ (U : Set R.flow.regularPart) (c : ℝ≥0∞), 0 < c ∧
            (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t U ≠ (∞ : ℝ≥0∞) ∧
            ∀ q : R.flow.regularPart, q ∈ (thm1560Spacetime R.flow hI hIn hcompat).slice t →
              ENNReal.ofReal (θ : ℝ) < Rad q.val →
              q.val ∈ R.flow.parabolicNeighborhood x₀ A m 0 hb →
              c ≤ (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
                  ((thm1560Spacetime R.flow hI hIn hcompat).sliceBall q ((θ : ℝ) / 2)) ∧
                (thm1560Spacetime R.flow hI hIn hcompat).sliceBall q ((θ : ℝ) / 2) ⊆ U

/-- **`Thm1560SlabRadiusSuperlevelStatement` over clause (v) and the volume child** (Bamler III,
`Lem_tdrrm` (h), l.4756–4760 and l.4862–4867): finitely many balls `B(q_j, θ)` cover the
superlevel set (`isCompact_closure_slice_of_sliceVolume_lower_bound`), and each has compact
closure in `ℛ_t` by clause (v), since `r̃(q_j) > θ`. -/
theorem thm1560SlabRadiusSuperlevel_of_children
    (hunsc : Thm1560SlabRadiusUnscathedStatement.{u} E)
    (hvol : Thm1560SlabRadiusSuperlevelVolumeStatement.{u} E) :
    Thm1560SlabRadiusSuperlevelStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x₀ hx₀ A m θ hθ hb t ht ht0
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat
  obtain ⟨U, c, hc, hU, hball⟩ :=
    hvol Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad x₀ hx₀ A m θ hθ hb t ht ht0
  have hθ' : (0 : ℝ) < θ := by exact_mod_cast hθ
  let S : Set R.flow.regularPart := 𝓢.slice t ∩
    {q | ENNReal.ofReal (θ : ℝ) < Rad q.val ∧ q.val ∈ R.flow.parabolicNeighborhood x₀ A m 0 hb}
  have hpre : ((↑) : 𝓢.slice t → R.flow.regularPart) ⁻¹'
      {q | ENNReal.ofReal (θ : ℝ) < Rad q.val ∧
        q.val ∈ R.flow.parabolicNeighborhood x₀ A m 0 hb} =
      ((↑) : 𝓢.slice t → R.flow.regularPart) ⁻¹' S := by
    ext q
    exact ⟨fun h => ⟨q.2, h⟩, fun h => h.2⟩
  rw [hpre]
  refine 𝓢.isCompact_closure_slice_of_sliceVolume_lower_bound hθ' hc inter_subset_left hU
    (fun q hq => (hball q hq.1 hq.2.1 hq.2.2).1) (fun q hq => (hball q hq.1 hq.2.1 hq.2.2).2)
    (fun q hq => ?_)
  have hqt : 𝓢.time q = t := hq.1
  have hqneg : 𝓢.time q < 0 := hqt ▸ ht0
  obtain ⟨_, -, hu⟩ := hunsc Y Z hlim φ R C hZ hI hIn hcompat ψ Rad hRad q hqneg
    ((ENNReal.ofReal_pos.mpr hθ').trans hq.2.1)
  exact hqt ▸ hu.1 θ hθ' hq.2.1

/-! ## Headlines -/

/-- **`Thm1560SlabRadiusSuperlevelStatement` over the two named children**: the finite-radius
Theorem 9.24 child (through clause (v)) and the covering volume child. -/
theorem thm1560SlabRadiusSuperlevel_of_finite
    (hfin : Thm1560SlabRadiusFiniteUnscathedStatement.{u} E)
    (hvol : Thm1560SlabRadiusSuperlevelVolumeStatement.{u} E) :
    Thm1560SlabRadiusSuperlevelStatement.{u} E :=
  thm1560SlabRadiusSuperlevel_of_children (thm1560SlabRadiusUnscathed_of_finite hfin) hvol

end RicciFlow.Bamler.Structure
