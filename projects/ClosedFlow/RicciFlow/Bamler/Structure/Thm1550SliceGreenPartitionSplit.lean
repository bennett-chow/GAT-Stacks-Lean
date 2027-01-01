/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550SliceGreenZeroSplit
import RicciFlow.Bamler.MetricFlow.NaturalTopology
import RicciFlow.Analysis.Manifold.ChartCoverPartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! # Theorem 15.50 (v), child (8b-2): the chart partition of a slice test function, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.50 (v), TeX lines
5398–5430 (the Green identity on `ℛ_u` is local). Child (8b-2)
`Thm1550SliceGreenPartitionStatement` (`Thm1550SliceGreenZeroSplit.lean`) is proved here over one
child, the existence of a single chart bump at each regular point of the slice:

* (P-a-1) `Thm1550SliceChartBumpStatement`: at a regular point `z` of time `s` there are a
  regular chart `c` with `s ∈ openTimes c`, an open neighbourhood `U` of `z` in space-time and a
  function `β`, smooth in every chart slice at time `s`, with `β ∘ c_s` compactly supported,
  `β = 0` on the slice off `c_s(M')` and `β = 1` on the slice inside `U`.

Proved here:

* (P-a) `thm1550SliceChartPartition_of_bump`: the finite chart partition of unity `ρ_i` on
  `Kset ∩ 𝒳_s` (compactness of `Kset ∩ {𝔱 = s}`, `ρ_i = β_i ∏_{j<i} (1 - β_j)`).
* (P-b) `thm1550SliceGreenPartition_of_chartPartition`: `Ψ_i = ρ_i Φ` has the properties of
  (8b-2), and the pairing is additive (`gradientFun_sum` in the chart chosen by the pairing).
* `thm1550SliceGreenPartition_of_bump`, `thm1550SliceGreenZero_of_bump` and
  `thm1550Completeness_of_greenChartBump_pointBound`: (8b-2), leaf 8 and Theorem 15.50 (v) over
  (P-a-1), (8a), (8b-1) and (b-i-2-P).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (P-a-1): a chart bump at a regular point of a slice.** If any two regular charts are
compatible, then at every regular point `z` with `𝔱(z) = s` there are a regular chart `c` with
`s ∈ openTimes c`, an open neighbourhood `U` of `z` in space-time, and `β : 𝒳 → ℝ` such that
`β ∘ c'_s` is smooth for every regular chart `c'` with `s ∈ openTimes c'`, `β ∘ c_s` is compactly
supported, `β = 0` on the slice `𝒳_s` off `c_s(M')`, and `β = 1` on `U ∩ 𝒳_s`.

TeX: proof of Theorem 15.50 (v), lines 5398–5430 (partition of unity on `ℛ_u`).

*Why true.* `z` is regular, so `z = c(p, s)` for a chart `c` with `c.times ∈ 𝓝[I] s`, i.e.
`s ∈ openTimes c`. Take a smooth bump `b` on `M'` with compact `tsupport b` and `b = 1` on an open
`V ∋ p`; put `β(w) = b((c⁻¹ w).1)` on `range c` and `0` elsewhere, and `U = c(V × c.times)` (open:
`c` is an open embedding). On the slice inside `U`, `β = b = 1`. In another chart `c'`, on the
open set `{q | c'(q, s) ∈ range c}` the read is `b ∘ χ` with `χ` the smooth transition of
`Compatible c' c`; off the closed set `c'_s⁻¹(c_s(tsupport b))` (the image of a compact set in the
metric slice is closed, `c'_s` is continuous) it is `0`; the two open sets cover `M'`.

*Refute check.* One chart (`M' = ℝ`, `𝒳 = ℝ × I`): `β(y, t) = b(y)`; all clauses hold.

*Size.* 150–250 lines (smooth bump, transition smoothness, closedness of the compact image). -/
def Thm1550SliceChartBumpStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I),
    (∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (s : I) (z : F.SpaceTime), z ∈ F.regularPart → z.time = s →
      ∃ (c : F.RegularChart) (hc : (s : ℝ) ∈ c.openTimes) (β : F.SpaceTime → ℝ)
        (U : Set F.SpaceTime), IsOpen U ∧ z ∈ U ∧
        (∀ (c' : F.RegularChart) (hc' : (s : ℝ) ∈ c'.openTimes),
          ContMDiff (𝓡 c'.dim) 𝓘(ℝ, ℝ) ∞ (fun q => β (c'.toSpaceTime (q, ⟨s, hc'.1⟩)))) ∧
        HasCompactSupport (fun q => β (c.toSpaceTime (q, ⟨s, hc.1⟩))) ∧
        (∀ y : F.Slice s, (⟨s, y⟩ : F.SpaceTime) ∉
          range (fun q => c.toSpaceTime (q, ⟨s, hc.1⟩)) → β ⟨s, y⟩ = 0) ∧
        ∀ y : F.Slice s, (⟨s, y⟩ : F.SpaceTime) ∈ U → β ⟨s, y⟩ = 1

/-- **(P-a): a finite chart partition of unity on `Kset ∩ 𝒳_s`.** -/
def Thm1550SliceChartPartitionStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I),
    (∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart) →
    ∀ (s : I) (Kset : Set F.SpaceTime), IsCompact Kset → Kset ⊆ F.regularPart →
      ∃ (N : ℕ) (ρ : Fin N → F.SpaceTime → ℝ) (c : Fin N → F.RegularChart)
        (hc : ∀ i, (s : ℝ) ∈ (c i).openTimes),
        (∀ i (c' : F.RegularChart) (hc' : (s : ℝ) ∈ c'.openTimes),
          ContMDiff (𝓡 c'.dim) 𝓘(ℝ, ℝ) ∞ (fun q => ρ i (c'.toSpaceTime (q, ⟨s, hc'.1⟩)))) ∧
        (∀ i, HasCompactSupport (fun q => ρ i ((c i).toSpaceTime (q, ⟨s, (hc i).1⟩)))) ∧
        (∀ i (y : F.Slice s), (⟨s, y⟩ : F.SpaceTime) ∉
          range (fun q => (c i).toSpaceTime (q, ⟨s, (hc i).1⟩)) → ρ i ⟨s, y⟩ = 0) ∧
        ∀ y : F.Slice s, (⟨s, y⟩ : F.SpaceTime) ∈ Kset → ∑ i, ρ i ⟨s, y⟩ = 1

/-- **(P-a) over (P-a-1).** Cover the compact `Kset ∩ {𝔱 = s}` by finitely many bump
neighbourhoods and take `ρ_i = β_i ∏_{j<i} (1 - β_j)`, so `∑ ρ_i = 1 - ∏ (1 - β_j) = 1` there. -/
theorem thm1550SliceChartPartition_of_bump (hB : Thm1550SliceChartBumpStatement.{u}) :
    Thm1550SliceChartPartitionStatement.{u} := by
  classical
  intro I F hcompat s Kset hK hKR
  set Ks : Set F.SpaceTime := Kset ∩ {w | (w.time : ℝ) = s} with hKs_def
  have hKs : IsCompact Ks :=
    hK.inter_right (isClosed_eq (continuous_time F) continuous_const)
  have hloc : ∀ z ∈ Ks, ∃ (c : F.RegularChart) (hc : (s : ℝ) ∈ c.openTimes)
      (β : F.SpaceTime → ℝ) (U : Set F.SpaceTime), IsOpen U ∧ z ∈ U ∧
      (∀ (c' : F.RegularChart) (hc' : (s : ℝ) ∈ c'.openTimes),
        ContMDiff (𝓡 c'.dim) 𝓘(ℝ, ℝ) ∞ (fun q => β (c'.toSpaceTime (q, ⟨s, hc'.1⟩)))) ∧
      HasCompactSupport (fun q => β (c.toSpaceTime (q, ⟨s, hc.1⟩))) ∧
      (∀ y : F.Slice s, (⟨s, y⟩ : F.SpaceTime) ∉
        range (fun q => c.toSpaceTime (q, ⟨s, hc.1⟩)) → β ⟨s, y⟩ = 0) ∧
      ∀ y : F.Slice s, (⟨s, y⟩ : F.SpaceTime) ∈ U → β ⟨s, y⟩ = 1 :=
    fun z hz => hB F hcompat s z (hKR hz.1) (Subtype.ext hz.2)
  choose cc hcc β U hUo hzU hβsm hβcs hβr hβ1 using hloc
  obtain ⟨t, ht⟩ := hKs.elim_nhds_subcover' (fun z hz => U z hz)
    (fun z hz => (hUo z hz).mem_nhds (hzU z hz))
  set N := t.card
  let e : Fin N ≃ t := t.equivFin.symm
  let zz : Fin N → Ks := fun i => (e i).1
  let b : Fin N → F.SpaceTime → ℝ := fun i => β (zz i).1 (zz i).2
  let bN : ℕ → F.SpaceTime → ℝ := fun n w => if h : n < N then b ⟨n, h⟩ w else 0
  have hbN : ∀ i : Fin N, bN i = b i := fun i => by
    funext w
    simp [bN, i.2]
  have hbNsm : ∀ (n : ℕ) (c' : F.RegularChart) (hc' : (s : ℝ) ∈ c'.openTimes),
      ContMDiff (𝓡 c'.dim) 𝓘(ℝ, ℝ) ∞ (fun q => bN n (c'.toSpaceTime (q, ⟨s, hc'.1⟩))) := by
    intro n c' hc'
    by_cases h : n < N
    · simpa [bN, h] using hβsm _ (zz ⟨n, h⟩).2 c' hc'
    · simpa [bN, h] using (contMDiff_const : ContMDiff (𝓡 c'.dim) 𝓘(ℝ, ℝ) ∞
        (fun _ : c'.Carrier => (0 : ℝ)))
  refine ⟨N, fun i w => bN i w * ∏ j ∈ Finset.range i, (1 - bN j w),
    fun i => cc (zz i).1 (zz i).2, fun i => hcc (zz i).1 (zz i).2, ?_, ?_, ?_, ?_⟩
  · intro i c' hc'
    exact (hbNsm i c' hc').mul (contMDiff_finsetProd fun j _ =>
      contMDiff_const.sub (hbNsm j c' hc'))
  · intro i
    refine HasCompactSupport.mul_right ?_
    simpa [hbN i] using hβcs _ (zz i).2
  · intro i y hy
    simp only [hbN i]
    rw [show b i ⟨s, y⟩ = 0 from hβr _ (zz i).2 y hy, zero_mul]
  · intro y hy
    have hmem : (⟨s, y⟩ : F.SpaceTime) ∈ Ks := ⟨hy, rfl⟩
    obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht hmem)
    set m : Fin N := t.equivFin ⟨x, hxt⟩
    have hem : e m = ⟨x, hxt⟩ := by simp [e, m]
    have hbm : bN m ⟨s, y⟩ = 1 := by
      rw [hbN m]
      simp only [b, zz, hem]
      exact hβ1 _ x.2 y hx
    rw [Fin.sum_univ_eq_sum_range (fun n => bN n ⟨s, y⟩ * ∏ j ∈ Finset.range n,
      (1 - bN j ⟨s, y⟩)) N, RicciFlow.Analysis.sum_range_mul_prod_one_sub]
    rw [Finset.prod_eq_zero (Finset.mem_range.2 m.2) (by rw [hbm, sub_self]), sub_zero]

/-- The metric pairing of gradients is additive in the first slot over a finite sum of
functions differentiable at the point. -/
theorem thm1550_inner_gradientFun_sum {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 d) M) {N : ℕ} (f Z : M → ℝ) (ψ : Fin N → M → ℝ) (p : M)
    (hψ : ∀ i, MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) (ψ i) p) (hf : f = fun q => ∑ i, ψ i q) :
    g.inner p (gradientFun g f p) (gradientFun g Z p) =
      ∑ i, g.inner p (gradientFun g (ψ i) p) (gradientFun g Z p) := by
  have hf' : f = ∑ i, ψ i := by
    rw [hf]
    funext q
    exact (Finset.sum_apply q Finset.univ ψ).symm
  rw [hf', gradientFun_sum g Finset.univ fun i _ => hψ i, map_sum,
    sum_apply]

/-- **(8b-2) over (P-a).** `Ψ_i = ρ_i Φ`; on the slice `Φ = ∑ Ψ_i` (on `Kset` since `∑ ρ_i = 1`,
off `Kset` since `Φ = 0`), and the pairing is additive by `gradientFun_sum` in the chart that the
pairing chooses. -/
theorem thm1550SliceGreenPartition_of_chartPartition
    (hP : Thm1550SliceChartPartitionStatement.{u}) :
    Thm1550SliceGreenPartitionStatement.{u} := by
  classical
  intro I F _ _ hcompat a s _ _ Φ Y Kset hK hKR hΦK hsm
  obtain ⟨N, ρ, c, hc, hρsm, hρcs, hρr, hρ1⟩ := hP F hcompat s Kset hK hKR
  have hslice : ∀ y : F.Slice s, Φ ⟨s, y⟩ = ∑ i, ρ i ⟨s, y⟩ * Φ ⟨s, y⟩ := by
    intro y
    by_cases hy : (⟨s, y⟩ : F.SpaceTime) ∈ Kset
    · rw [← Finset.sum_mul, hρ1 y hy, one_mul]
    · simp [hΦK y hy]
  refine ⟨N, fun i w => ρ i w * Φ w, c, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c' hc'
    exact (hρsm i c' hc').mul (hsm c' hc')
  · intro i y hy
    simp [hy]
  · intro i
    exact (hρcs i).mul_right
  · intro i y hy
    simp [hρr i y hy]
  · intro y
    by_cases h : ∃ (c : F.RegularChart) (hc : (s : ℝ) ∈ c.openTimes) (_p : c.Carrier),
        (∀ q, c.toSpaceTime (q, ⟨s, hc.1⟩) ∈ thm1550Reg F a) ∧
          c.toSpaceTime (_p, ⟨s, hc.1⟩) = (⟨s, y⟩ : F.SpaceTime)
    · simp only [thm1550LinePairing, dite_eq_left h]
      exact thm1550_inner_gradientFun_sum _ _ _
        (fun i q => ρ i (h.choose.toSpaceTime (q, ⟨s, h.choose_spec.choose.1⟩)) *
          Φ (h.choose.toSpaceTime (q, ⟨s, h.choose_spec.choose.1⟩))) _
        (fun i => ((hρsm i _ h.choose_spec.choose).mul
          (hsm _ h.choose_spec.choose)).mdifferentiable (by simp) _)
        (funext fun q => hslice (h.choose.slice ⟨s, h.choose_spec.choose.1⟩ q))
    · simp only [thm1550LinePairing, dite_eq_right h, Finset.sum_const_zero]

/-- **(8b-2) over (P-a-1).** -/
theorem thm1550SliceGreenPartition_of_bump (hB : Thm1550SliceChartBumpStatement.{u}) :
    Thm1550SliceGreenPartitionStatement.{u} :=
  thm1550SliceGreenPartition_of_chartPartition (thm1550SliceChartPartition_of_bump hB)

/-- **Leaf 8 (`Thm1550SliceGreenZeroStatement`) over (8a), (8b-1) and (P-a-1).** -/
theorem thm1550SliceGreenZero_of_bump
    (hA : Thm1550ManifoldGreenHessZeroStatement.{u})
    (hC : Thm1550SliceGreenChartStatement.{u})
    (hB : Thm1550SliceChartBumpStatement.{u}) :
    Thm1550SliceGreenZeroStatement.{u} :=
  thm1550SliceGreenZero_of_children hA hC (thm1550SliceGreenPartition_of_bump hB)

/-- **Theorem 15.50 (v) (`Thm1550CompletenessStatement`) over (8a), (8b-1), (P-a-1) and
(b-i-2-P).** -/
theorem thm1550Completeness_of_greenChartBump_pointBound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n Δ k : ℕ}
    (hkp : Thm1550LineKernelDerivPointBoundStatement.{u})
    (hA : Thm1550ManifoldGreenHessZeroStatement.{u})
    (hC : Thm1550SliceGreenChartStatement.{u})
    (hB : Thm1550SliceChartBumpStatement.{u}) :
    Thm1550CompletenessStatement.{u} E n Δ k :=
  thm1550Completeness_of_greenZeroChildren_pointBound hkp hA hC
    (thm1550SliceGreenPartition_of_bump hB)

end RicciFlow.Bamler.Structure
