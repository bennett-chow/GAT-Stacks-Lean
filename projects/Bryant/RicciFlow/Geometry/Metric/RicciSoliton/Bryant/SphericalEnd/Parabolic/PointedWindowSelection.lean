/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PointedCylinderWindows
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz

/-! # A single sequence of pointed spatial charts from subsequential smooth convergence -/
noncomputable section
open Set Filter Function Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
private abbrev Ic := (𝓡 3).prod 𝓘(ℝ)
private abbrev I₄ := 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
private abbrev W (m : ℕ) := cylinderWindow ((m : ℝ)+1)
private abbrev base (m : ℕ) := (cylinderSliceMetric ⟨-1,by norm_num⟩).restrictOpen (W m)
private local instance (m : ℕ) : LocallyCompactSpace (W m) :=
  (W m).isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
private abbrev K (m : ℕ) := CompactExhaustion.choice (W m)

private def pointedTranslation (a : Euc 4) : PartialDiffeomorph I₄ I₄ (Euc 4) (Euc 4) ∞ where
  toPartialEquiv := (Equiv.addLeft a).toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr (contDiff_const.add contDiff_id).contDiffOn
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr (contDiff_const.add contDiff_id).contDiffOn

/-- A traditional local manifold chart at each marked point also handles the finite
initial part of a sequence, where large cylindrical neighborhoods need not exist. -/
theorem exists_pointed_chart (o : RoundCylinder) (p : M) :
    ∃ Φ : PartialDiffeomorph Ic I₄ RoundCylinder M ∞, o ∈ Φ.source ∧ Φ o = p := by
  let U := PartialDiffeomorph.extChartAt Ic ∞ o
  let V := PartialDiffeomorph.extChartAt I₄ ∞ p
  let L : (Euc 3 × ℝ) ≃L[ℝ] Euc 4 := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod] : Module.finrank ℝ (Euc 3 × ℝ) = Module.finrank ℝ (Euc 4))
  let J := L.toDiffeomorph.toPartialDiffeomorph
  let T := pointedTranslation (V p - L (U o))
  have ho : o ∈ U.source := mem_extChartAt_source o
  have hp : p ∈ V.source := mem_extChartAt_source p
  have h : T (J (U o)) = V p := sub_add_cancel _ _
  let Φ := ((U.trans J).trans T).trans V.symm
  refine ⟨Φ,?_,?_⟩
  · refine ⟨⟨⟨ho,mem_univ _⟩,mem_univ _⟩,?_⟩
    change T (J (U o)) ∈ V.target
    rw [h]
    exact V.map_source hp
  · change V.symm (T (J (U o))) = p
    rw [h]
    exact V.left_inv hp

variable (g : SmoothRiemannianMetric I₄ M) (p : ℕ → M) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (α : RoundLink)
private def Passes (k n : ℕ) (Φ : PartialDiffeomorph Ic I₄ RoundCylinder M ∞) : Prop :=
  Φ (α,0) = p n ∧ ∀ m ≤ k, ∃ h : (W m : Set RoundCylinder) ⊆ Φ.source,
    let G := markedWindowMetric g (Real.sqrt (r n))⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr (hr n)))
      Φ ((m:ℝ)+1) h
    ∀ j ≤ k, ∀ x ∈ K m k, metricDerivNorm j G (base m) (base m) x ≤ 1/((k:ℝ)+1)

private theorem finite_tests (L : PointedCylinderWindowLimit g p r α) (k : ℕ) :
    ∀ᶠ n in atTop, Passes g p r hr α k n (L.chart n) := by
  have h (m : ℕ) : ∀ᶠ n in atTop, ∃ h : (W m : Set RoundCylinder) ⊆ (L.chart n).source,
      let G := markedWindowMetric g (Real.sqrt (r n))⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr (hr n)))
        (L.chart n) ((m:ℝ)+1) h
      ∀ j ≤ k, ∀ x ∈ K m k, metricDerivNorm j G (base m) (base m) x ≤ 1/((k:ℝ)+1) := by
    obtain ⟨N,hs,hconv⟩ := L.windows m
    obtain ⟨J,hJ⟩ := hconv (K m k) ((K m).isCompact k) k (1/((k:ℝ)+1)) (by positivity)
    apply eventually_atTop.mpr ⟨J+N,?_⟩
    intro n hn
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, n = i+N := ⟨n-N, by omega⟩
    refine ⟨hs i,fun j hj x hx => ?_⟩
    exact (derivNorm_le_sup ((K m).isCompact k) hj _ _ _ hx).trans (hJ i (by omega)).le
  have hh := (Finset.eventually_all (Finset.range (k+1))).mpr fun m _ => h m
  filter_upwards [hh] with n hn
  exact ⟨L.pointed n,fun m hm => hn m (Finset.mem_range.mpr (by omega))⟩

include hr in
/-- If every subsequence has a smoothly convergent pointed subsubsequence with
the same standard limit, an actual choice of pointed maps works along all indices. -/
theorem nonempty_pointedCylinderWindowLimit_of_subsequences
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      Nonempty (PointedCylinderWindowLimit g (fun n => p (σ (τ n))) (fun n => r (σ (τ n))) α)) :
    Nonempty (PointedCylinderWindowLimit g p r α) := by
  classical
  have hok (k : ℕ) : ∀ᶠ n in atTop, ∃ Φ, Passes g p r hr α k n Φ := by
    by_contra hbad
    obtain ⟨σ,hσ,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
    obtain ⟨τ,_,⟨L⟩⟩ := h σ hσ
    obtain ⟨n,hn⟩ := (finite_tests g _ _ (fun n => hr (σ (τ n))) α L k).exists
    exact hfail (τ n) ⟨L.chart n,hn⟩
  choose N hN using fun k => eventually_atTop.mp (hok k)
  let a (n : ℕ) := Nat.findGreatest (fun k => N k ≤ n) n
  have ha : Tendsto a atTop atTop := by
    rw [tendsto_atTop]
    intro k
    filter_upwards [eventually_ge_atTop (max k (N k))] with n hn
    exact Nat.le_findGreatest (le_max_left .. |>.trans hn) (le_max_right .. |>.trans hn)
  have hgood (n : ℕ) (hn : N 0 ≤ n) : N (a n) ≤ n :=
    Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn
  let Φ (n : ℕ) : PartialDiffeomorph Ic I₄ RoundCylinder M ∞ := if hn : N 0 ≤ n then
    (hN (a n) n (hgood n hn)).choose
    else (exists_pointed_chart (α,0) (p n)).choose
  have hg (n : ℕ) (hn : N 0 ≤ n) : Passes g p r hr α (a n) n (Φ n) := by
    simp only [Φ,dite_eq_left hn]
    exact (hN (a n) n (hgood n hn)).choose_spec
  refine ⟨⟨hr,Φ,fun n => ?_,fun m => ?_⟩⟩
  · by_cases hn : N 0 ≤ n
    · exact (hg n hn).1
    · simp only [Φ,dite_eq_right hn]
      exact (exists_pointed_chart (α,0) (p n)).choose_spec.2
  · obtain ⟨B,hB⟩ := eventually_atTop.mp
      ((eventually_ge_atTop (N 0)).and (ha.eventually_ge_atTop m))
    let hstage (i : ℕ) := (hg (i+B) (hB _ (Nat.le_add_left _ _)).1).2 m
      (hB _ (Nat.le_add_left _ _)).2
    refine ⟨B,fun i => (hstage i).choose,?_⟩
    dsimp only
    intro S hS k ε hε
    obtain ⟨j,hj⟩ := (K m).exists_superset_of_isCompact hS
    obtain ⟨l,hl⟩ := exists_nat_gt (1/ε)
    have herr : 1/((l:ℝ)+1) < ε := by
      rw [div_lt_iff₀ (by positivity), mul_comm]
      have := (div_lt_iff₀ hε).mp hl
      nlinarith
    have hd := (ha.comp (tendsto_add_atTop_nat B)).eventually_ge_atTop (max (max k j) l)
    obtain ⟨J,hJ⟩ := eventually_atTop.mp hd
    refine ⟨J,fun i hi => lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall S k _ _ _
      (1/((a (i+B):ℝ)+1)) (by positivity) ?_) ?_⟩
    · intro b hb x hx
      have hd' : max (max k j) l ≤ a (i+B) := hJ i hi
      exact (hstage i).choose_spec b (by omega) x ((K m).subset (by omega) (hj hx))
    · have hi' : l ≤ a (i+B) := (le_max_right ..).trans (hJ i hi)
      exact (one_div_le_one_div_of_le (by positivity : 0 < (l:ℝ)+1)
        (by linarith only [show (l:ℝ) ≤ a (i+B) from Nat.cast_le.mpr hi'])).trans_lt herr

end BryantBlueprint.SphericalEnd
