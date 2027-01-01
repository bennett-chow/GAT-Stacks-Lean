/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeSliceChartHopLiftSplit

/-! # (H-iii) PROVED: continuation of a locally Lipschitz map along short paths

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804. The
generic child (H-iii) `RiemannianLocalLipschitzContinuationStatement` of the (d1-loc-hop) split
(`SpacetimeSliceChartHopLiftSplit.lean`) is proved here.

Proof. Take a `C¹` path `γ : [0, 1] → M` from `a` to `b` of length `ℓ(0, 1) < r` with
`κ r < R`. The set `s` of `σ` such that every `τ ∈ [0, σ]` has `γ τ ∈ S` and
`D(F a, F γ(τ)) ≤ κ ℓ(0, τ)` satisfies the continuous induction principle on `[0, 1]`
(`IsClosed.Icc_subset_of_forall_mem_nhdsWithin`):
* *right step*: at `σ ∈ s`, `σ < 1`, a neighbourhood `U ⊆ S` of `γ σ` with the local bound
  contains `γ([σ, σ + ε))`, and `D(F γ σ, F γ τ) ≤ κ d_g(γ σ, γ τ) ≤ κ ℓ(σ, τ)`;
* *closedness*: if `[0, σ) ⊆ s`, the points `γ τ`, `τ < σ`, lie in the sublevel set
  `{D(F a, F ·) < R}` (as `κ ℓ(0, τ) ≤ κ r < R`), so `γ σ` lies in its closure, hence in `S`;
  one more step from some `τ < σ` with `γ τ` in the neighbourhood of `γ σ` gives the bound at `σ`.

Then `D(F a, F b) ≤ κ ℓ(0, 1) ≤ κ r`, and `r ↓ d_g(a, b)`. No Lebesgue number is needed.

Main results:
* `riemannianLocalLipschitz_continuation_of_lt` : the path form, for `k r < R`;
* `riemannianLocalLipschitzContinuation` : (H-iii) PROVED;
* `spacetimeSliceChartHopLift_of_backwardLocalLipschitz` : (d1-loc-hop) ⇐ (H-i);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftHopGrandchildren_proved` :
  B1-iii ⇐ (ii-a) + (H-i) + (d1-mid) + (B-iii).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle
open DifferentialGeometry RicciFlow.Geometry
open scoped Topology Manifold ContDiff NNReal ENNReal

universe u uE

namespace RicciFlow.Bamler.Structure

section PathContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Continuation along a short path.** Let `D` satisfy the triangle inequality, `F : M → Y`
be locally `k`-Lipschitz on `S` (every `p ∈ S` has a neighbourhood `U ⊆ S` with
`D(F c, F c') ≤ k d_g(c, c')` on `U`), and let `a ∈ S` be such that the closure of the sublevel
set `{q ∈ S : D(F a, F q) < R}` lies in `S`. If `d_g(a, b) < r` and `k r < R`, then `b ∈ S` and
`D(F a, F b) ≤ k r`. -/
theorem riemannianLocalLipschitz_continuation_of_lt (g : SmoothRiemannianMetric I M)
    {Y : Type*} (D : Y → Y → ℝ≥0∞) (hD : ∀ x y w, D x w ≤ D x y + D y w) (F : M → Y)
    (S : Set M) (k R : ℝ≥0∞)
    (hloc : ∀ p ∈ S, ∃ U ∈ 𝓝 p, U ⊆ S ∧ ∀ c ∈ U, ∀ c' ∈ U,
      D (F c) (F c') ≤ k * riemannianEDistOf g c c')
    {a : M} (ha : a ∈ S) (hcl : ∀ p ∈ closure {q | q ∈ S ∧ D (F a) (F q) < R}, p ∈ S)
    {b : M} {r : ℝ≥0∞} (hr : riemannianEDistOf g a b < r) (hkr : k * r < R) :
    b ∈ S ∧ D (F a) (F b) ≤ k * r := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change ∀ p ∈ S, ∃ U ∈ 𝓝 p, U ⊆ S ∧ ∀ c ∈ U, ∀ c' ∈ U,
    D (F c) (F c') ≤ k * riemannianEDist I c c' at hloc
  change riemannianEDist I a b < r at hr
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt (I := I) hr
  -- the bound `k ℓ(0, σ) < R` for `σ ≤ 1`
  have hbound : ∀ σ : ℝ, σ ≤ 1 → k * pathELength I γ 0 σ < R := fun σ hσ =>
    lt_of_le_of_lt (mul_le_mul_right ((pathELength_mono le_rfl hσ).trans hlen.le) k) hkr
  -- one step inside a neighbourhood with the local bound
  have hstep : ∀ τ σ : ℝ, 0 ≤ τ → τ ≤ σ → σ ≤ 1 → ∀ U : Set M,
      (∀ c ∈ U, ∀ c' ∈ U, D (F c) (F c') ≤ k * riemannianEDist I c c') →
      γ τ ∈ U → γ σ ∈ U → D (F a) (F (γ τ)) ≤ k * pathELength I γ 0 τ →
      D (F a) (F (γ σ)) ≤ k * pathELength I γ 0 σ := by
    intro τ σ h0 hτσ hσ1 U hU hτU hσU hτ
    calc D (F a) (F (γ σ)) ≤ D (F a) (F (γ τ)) + D (F (γ τ)) (F (γ σ)) := hD _ _ _
      _ ≤ k * pathELength I γ 0 τ + k * pathELength I γ τ σ := by
          refine add_le_add hτ ((hU _ hτU _ hσU).trans (mul_le_mul_right ?_ k))
          exact riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc h0 hσ1)) rfl rfl hτσ
      _ = k * pathELength I γ 0 σ := by rw [← mul_add, pathELength_add h0 hτσ]
  -- the base point
  have hQ0 : γ 0 ∈ S ∧ D (F a) (F (γ 0)) ≤ k * pathELength I γ 0 0 := by
    rw [hγ0, pathELength_self, mul_zero]
    obtain ⟨U, hUn, -, hU⟩ := hloc a ha
    refine ⟨ha, (hU a (mem_of_mem_nhds hUn) a (mem_of_mem_nhds hUn)).trans ?_⟩
    rw [riemannianEDist_self, mul_zero]
  -- passage to a left limit, through the closure of the sublevel set
  have hleft : ∀ σ : ℝ, 0 < σ → σ ≤ 1 →
      (∀ τ ∈ Ico (0 : ℝ) σ, γ τ ∈ S ∧ D (F a) (F (γ τ)) ≤ k * pathELength I γ 0 τ) →
      γ σ ∈ S ∧ D (F a) (F (γ σ)) ≤ k * pathELength I γ 0 σ := by
    intro σ hσ0 hσ1 hQ
    have hT : Tendsto γ (𝓝[<] σ) (𝓝 (γ σ)) := by
      refine (hγ.continuousOn σ ⟨hσ0.le, hσ1⟩).tendsto.mono_left ?_
      rw [← nhdsWithin_Ico_eq_nhdsLT hσ0]
      exact nhdsWithin_mono _ (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hσ1))
    have hev : ∀ᶠ τ in 𝓝[<] σ, τ ∈ Ico (0 : ℝ) σ := by
      rw [← nhdsWithin_Ico_eq_nhdsLT hσ0]
      exact self_mem_nhdsWithin
    have hσS : γ σ ∈ S := by
      refine hcl _ (mem_closure_of_tendsto hT ?_)
      filter_upwards [hev] with τ hτ
      exact ⟨(hQ τ hτ).1, (hQ τ hτ).2.trans_lt (hbound τ (hτ.2.le.trans hσ1))⟩
    obtain ⟨U, hUn, -, hU⟩ := hloc _ hσS
    obtain ⟨τ, hτ, hτU⟩ := (hev.and (hT.eventually_mem hUn)).exists
    exact ⟨hσS, hstep τ σ hτ.1 hτ.2.le hσ1 U hU hτU (mem_of_mem_nhds hUn) (hQ τ hτ).2⟩
  -- continuous induction on `[0, 1]`
  set s : Set ℝ := {σ | ∀ τ ∈ Icc (0 : ℝ) σ,
    γ τ ∈ S ∧ D (F a) (F (γ τ)) ≤ k * pathELength I γ 0 τ} with hs
  have h0s : (0 : ℝ) ∈ s := fun τ hτ => by
    rw [le_antisymm hτ.2 hτ.1]
    exact hQ0
  have hclosed : IsClosed (s ∩ Icc (0 : ℝ) 1) := by
    refine isClosed_of_closure_subset fun σ hσ => ?_
    have hσI : σ ∈ Icc (0 : ℝ) 1 := closure_minimal inter_subset_right isClosed_Icc hσ
    have hlt : ∀ τ ∈ Ico (0 : ℝ) σ,
        γ τ ∈ S ∧ D (F a) (F (γ τ)) ≤ k * pathELength I γ 0 τ := by
      intro τ hτ
      obtain ⟨σ', hσ'τ, hσ's, -⟩ := mem_closure_iff_nhds.1 hσ (Ioi τ) (Ioi_mem_nhds hτ.2)
      exact hσ's τ ⟨hτ.1, le_of_lt hσ'τ⟩
    refine ⟨fun τ hτ => ?_, hσI⟩
    rcases hτ.2.lt_or_eq with h | h
    · exact hlt τ ⟨hτ.1, h⟩
    · rw [h]
      rcases hσI.1.lt_or_eq with h0 | h0
      · exact hleft σ h0 hσI.2 hlt
      · rw [← h0]
        exact hQ0
  have hgt : ∀ x ∈ s ∩ Ico (0 : ℝ) 1, s ∈ 𝓝[>] x := by
    rintro x ⟨hxs, hx0, hx1⟩
    have hxQ := hxs x ⟨hx0, le_rfl⟩
    obtain ⟨U, hUn, hUS, hU⟩ := hloc _ hxQ.1
    have hT : Tendsto γ (𝓝[>] x) (𝓝 (γ x)) := by
      refine (hγ.continuousOn x ⟨hx0, hx1.le⟩).tendsto.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT hx1]
      exact nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc hx0 le_rfl))
    have hlt1 : ∀ᶠ τ in 𝓝[>] x, τ < 1 := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hx1]
      filter_upwards [self_mem_nhdsWithin] with τ hτ using hτ.2
    obtain ⟨m, hxm, hm⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 ((hT.eventually_mem hUn).and hlt1)
    filter_upwards [Ioo_mem_nhdsGT hxm] with σ hσ τ hτ
    rcases le_or_gt τ x with h | h
    · exact hxs τ ⟨hτ.1, h⟩
    · obtain ⟨hτU, hτ1⟩ := hm ⟨h, hτ.2.trans_lt hσ.2⟩
      exact ⟨hUS hτU, hstep x τ hx0 h.le hτ1.le U hU (mem_of_mem_nhds hUn) hτU hxQ.2⟩
  have h1 := hclosed.Icc_subset_of_forall_mem_nhdsWithin h0s hgt ⟨zero_le_one, le_rfl⟩ 1
    ⟨zero_le_one, le_rfl⟩
  rw [hγ1] at h1
  exact ⟨h1.1, h1.2.trans (mul_le_mul_right hlen.le k)⟩

end PathContinuation

/-- **(H-iii) PROVED.** A locally `κ`-Lipschitz map (`κ > 0`) on `S ∋ a`, whose sublevel set
`{D(F a, F ·) < R}` has its closure in `S`, satisfies `b ∈ S` and
`D(F a, F b) ≤ κ d_g(a, b)` whenever `κ d_g(a, b) < R`: apply
`riemannianLocalLipschitz_continuation_of_lt` with `d_g(a, b) < r` and
`κ r < min(w, R)` for every `w > κ d_g(a, b)`. -/
theorem riemannianLocalLipschitzContinuation :
    RiemannianLocalLipschitzContinuationStatement.{u} := by
  intro n M _ _ _ g Y D hD F S κ R hκ hloc a ha hcl b hb
  have hk0 : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ).ne'
  have hkt : ENNReal.ofReal κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ∀ w, ENNReal.ofReal κ * riemannianEDistOf g a b < w →
      b ∈ S ∧ D (F a) (F b) ≤ w := by
    intro w hw
    have hd : riemannianEDistOf g a b < min w (ENNReal.ofReal R) / ENNReal.ofReal κ := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hk0) (Or.inl hkt), mul_comm]
      exact lt_min hw hb
    obtain ⟨r, hdr, hrm⟩ := exists_between hd
    have hkr : ENNReal.ofReal κ * r < min w (ENNReal.ofReal R) := by
      rw [mul_comm]
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl hk0) (Or.inl hkt)).1 hrm
    obtain ⟨hbS, hbD⟩ := riemannianLocalLipschitz_continuation_of_lt g D hD F S
      (ENNReal.ofReal κ) (ENNReal.ofReal R) hloc ha hcl hdr (hkr.trans_le (min_le_right _ _))
    exact ⟨hbS, hbD.trans (hkr.le.trans (min_le_left _ _))⟩
  exact ⟨(key _ hb).1, le_of_forall_gt_imp_ge_of_dense fun w hw => (key w hw).2⟩

/-- **(d1-loc-hop) ⇐ (H-i)**, with (H-ii) and (H-iii) proved. -/
theorem spacetimeSliceChartHopLift_of_backwardLocalLipschitz
    (hloc : SpacetimeSliceBackwardLocalLipschitzStatement.{u}) :
    SpacetimeSliceChartHopLiftStatement.{u} :=
  spacetimeSliceChartHopLift_of_localLipschitz_continuation
    riemannianLocalLipschitzContinuation hloc

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (H-i), (d1-mid), (B-iii)** ((H-ii) and (H-iii) proved). -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLiftHopGrandchildren_proved
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hloc : SpacetimeSliceBackwardLocalLipschitzStatement.{u})
    (hmid : SliceEDistApproxMidpointStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLiftHopGrandchildren hA
    riemannianLocalLipschitzContinuation hloc hmid hBiii

end RicciFlow.Bamler.Structure
