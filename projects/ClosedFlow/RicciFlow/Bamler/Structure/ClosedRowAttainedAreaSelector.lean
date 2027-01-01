/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.CommonTimeTwoScalarFibersArea
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelectorStatement

/-! # The stopping-test selector from attained area

Bamler III (arXiv:2009.03243v2), Proposition 17.3. The proof chain of
`exists_common_actual_closed_row_regular_fibers_passing_stopping_test` is
followed with the transverse disks replaced by the attained set
`closedRowAttainedSet`. Joint continuity of the splitting map and of the
kernel potential on `[-2,-1] × M` makes the attained set σ-compact, hence
measurable; fibers are then selected inside it by
`exists_all_row_regular_fibers_eventually_good_of_area`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The attained set is a countable union of compact images, hence measurable,
once the splitting map and the potential are jointly continuous on `[-2,-1] × M`. -/
theorem measurableSet_closedRowAttainedSet (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (F₀ : ℝ)
    (hy : ∀ j, ContinuousOn (Function.uncurry (y j)) (Icc (-2 : ℝ) (-1) ×ˢ univ))
    (hp : ContinuousOn (fun q : ℝ × X.data.M =>
      kernelPotential X.data.S.base.metric X.kernel q.1 0 X.data.basepoint q.2)
      (Icc (-2 : ℝ) (-1) ×ˢ univ)) :
    MeasurableSet (closedRowAttainedSet X y F₀) := by
  classical
  let P := fun q : ℝ × X.data.M =>
    kernelPotential X.data.S.base.metric X.kernel q.1 0 X.data.basepoint q.2
  let Φ : ℝ × X.data.M → ℝ × (ℝ × ℝ) := fun q =>
    (q.1, (Function.uncurry (y 0) q, Function.uncurry (y 1) q))
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by positivity
  let K : ℕ → Set (ℝ × X.data.M) := fun n =>
    ((Icc (-2 + e n) (-1 - e n) ×ˢ univ ∩
      Function.uncurry (y 0) ⁻¹' Icc (-1 + e n) (1 - e n)) ∩
      Function.uncurry (y 1) ⁻¹' Icc (-1 + e n) (1 - e n)) ∩ P ⁻¹' Iic F₀
  have hsub (n : ℕ) : Icc (-2 + e n) (-1 - e n) ×ˢ (univ : Set X.data.M) ⊆
      Icc (-2 : ℝ) (-1) ×ˢ univ :=
    prod_mono (Icc_subset_Icc (by linarith [he n]) (by linarith [he n])) subset_rfl
  have hKsub (n : ℕ) : K n ⊆ Icc (-2 : ℝ) (-1) ×ˢ univ :=
    fun q hq => hsub n hq.1.1.1
  have hKc (n : ℕ) : IsCompact (K n) := by
    have h1 : IsClosed (Icc (-2 + e n) (-1 - e n) ×ˢ (univ : Set X.data.M)) :=
      isClosed_Icc.prod isClosed_univ
    have h2 := ((hy 0).mono (hsub n)).preimage_isClosed_of_isClosed h1
      (isClosed_Icc (a := -1 + e n) (b := 1 - e n))
    have h3 := ((hy 1).mono (inter_subset_left.trans (hsub n))).preimage_isClosed_of_isClosed
      h2 (isClosed_Icc (a := -1 + e n) (b := 1 - e n))
    have h4 := (hp.mono (fun q hq => hsub n hq.1.1)).preimage_isClosed_of_isClosed
      h3 (isClosed_Iic (a := F₀))
    exact ((isCompact_Icc (a := -2 + e n) (b := -1 - e n)).prod
      (isCompact_univ (X := X.data.M))).of_isClosed_subset h4 (fun q hq => hq.1.1.1)
  have hΦ (n : ℕ) : ContinuousOn Φ (K n) :=
    continuousOn_fst.prodMk (((hy 0).mono (hKsub n)).prodMk ((hy 1).mono (hKsub n)))
  have heq : closedRowAttainedSet X y F₀ = ⋃ n, Φ '' K n := by
    ext p
    simp only [closedRowAttainedSet, mem_ofPred_eq, mem_iUnion, mem_image, K, Φ, P,
      mem_inter_iff, mem_prod, mem_preimage, mem_Icc, mem_Iic,
      mem_univ, and_true, mem_Ioo]
    constructor
    · rintro ⟨ht, hs, ha, x, h0, h1, hpot⟩
      let ε := min (min (p.1 + 2) (-1 - p.1))
        (min (min (p.2.1 + 1) (1 - p.2.1)) (min (p.2.2 + 1) (1 - p.2.2)))
      have hε : 0 < ε := by
        simp only [ε, lt_min_iff]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hm : e n < ε := hn
      simp only [ε, lt_min_iff] at hm
      obtain ⟨⟨m1, m2⟩, ⟨m3, m4⟩, m5, m6⟩ := hm
      refine ⟨n, (p.1, x), ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, hpot⟩, ?_⟩
      · linarith
      · linarith
      · simp only [Function.uncurry_apply_pair, h0]; linarith
      · simp only [Function.uncurry_apply_pair, h0]; linarith
      · simp only [Function.uncurry_apply_pair, h1]; linarith
      · simp only [Function.uncurry_apply_pair, h1]; linarith
      · simp only [Function.uncurry_apply_pair, h0, h1]
    · rintro ⟨n, q, ⟨⟨⟨⟨q1, q2⟩, q3, q4⟩, q5, q6⟩, hpot⟩, rfl⟩
      have hen := he n
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, q.2, rfl, rfl, hpot⟩ <;> linarith
  rw [heq]
  exact MeasurableSet.iUnion fun n =>
    ((hKc n).image_of_continuousOn (hΦ n)).isClosed.measurableSet

/-- Area form of `exists_common_actual_closed_row_regular_fibers`: the
transverse disks are replaced by a uniform attained area `κ`, and the fiber
energy bound becomes `2 (C + 1) / κ + 2`. -/
theorem exists_common_actual_closed_row_regular_fibers_of_area
    (hdim : Module.finrank ℝ E = 4) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (htime : ∀ i, (X i).time = 0) (hδ : ∀ i, δ i ≤ 1 / 4)
    (ha : ∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1)
    (hJ : ∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular)
    (hy : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
      0 (δ i) 1 (X i).data.basepoint (y i))
    (hss : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel
      0 (δ i) 1 (X i).data.basepoint)
    (hst : ∀ i, (X i).almostStatic (δ i))
    (F₀ : ℝ) (κ : ℝ≥0) (hκ : 0 < κ)
    (harea : ∀ i, (κ : ℝ≥0∞) ≤ (volume.prod (volume.prod volume))
      (closedRowAttainedSet (X i) (y i) F₀))
    (Good : ∀ i, ℕ → ℝ → (X i).data.M → Prop)
    (B : ℕ → ℕ → Set (ℝ × (ℝ × ℝ))) (hB : ∀ i m, MeasurableSet (B i m))
    (hsmall : ∀ m, Tendsto (fun i => (volume.prod (volume.prod volume)) (B i m))
      atTop (𝓝 0))
    (hbad : ∀ i m t, t ∈ Ioo (-2 : ℝ) (-1) → ∀ x : (X i).data.M,
      y i 0 t x ∈ Ioo (-1 : ℝ) 1 → y i 1 t x ∈ Ioo (-1 : ℝ) 1 →
      ¬ Good i m t x → (t, (y i 0 t x, y i 1 t x)) ∈ B i m) :
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
      let w := fun i t x => ENNReal.ofReal
        (normGradSqFun ((X i).data.S.base.metric t)
          (kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
            (X i).data.basepoint x))
      let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
      ∃ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
          (((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2),
        (∀ i, ∃ x : (X i).data.M, y i 0 (z i).time x = (z i).first ∧
          y i 1 (z i).time x = (z i).second ∧
          kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
            (X i).data.basepoint x ≤ F₀) ∧
        ∀ m, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
          y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
            Good i m (z i).time x := by
  classical
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa only [finrank_euclideanSpace_fin] using hdim)
  let I4 := (𝓘(ℝ, E)).transContinuousLinearEquiv e
  let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
  let f := fun i t => kernelPotential (X i).data.S.base.metric (X i).kernel t 0
    (X i).data.basepoint
  let w := fun i t x => ENNReal.ofReal
    (normGradSqFun ((X i).data.S.base.metric t) (f i t) x ^ 2 * Real.exp (-f i t x))
  let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
  let _ : ∀ i, TopologicalSpace (X i).data.M := fun i => (X i).data.topology
  let _ : ∀ i, ChartedSpace E (X i).data.M := fun i => (X i).data.charted
  let _ : ∀ i, IsManifold I4 ∞ (X i).data.M := fun _ => inferInstance
  let _ : ∀ i, T2Space (X i).data.M := fun i => (X i).data.t2
  let _ : ∀ i, CompactSpace (X i).data.M := fun i => (X i).compact
  have hinv (i : ℕ) : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (hst i).epsilon_pos]
    linarith only [hδ i]
  have ha4 (i : ℕ) : (X i).kernelStart ≤ -4 := by
    have hh := ha i
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv i]
  have hIcc (i : ℕ) : Icc (-2 : ℝ) (-1) ⊆
      Icc (splittingStart 0 (δ i) 1) (splittingEnd 0 (δ i) 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv i, hδ i]
  have hband (i : ℕ) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) (-1)) :
      t ∈ Icc (splittingStart 0 (δ i) 1) (splittingEnd 0 (δ i) 1) :=
    hIcc i ⟨ht.1.le, ht.2.le⟩
  have hcoord (i : ℕ) (j : Fin 2) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) (-1)) :
      ContMDiff I4 𝓘(ℝ, ℝ) ∞ (y i j t) :=
    e.contMDiff_transContinuousLinearEquiv_left.mpr
      (splitting_component_contMDiff ((hy i).smooth j) (hband i t ht))
  have hw (i : ℕ) (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) (-1)) : Measurable (w i t) := by
    have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i t) :=
      kernelPotential_contMDiff (X i).isKernel (by linarith only [ha4 i, ht.1])
        (by linarith only [ht.2]) (by simp only [htime i, le_refl]) (X i).data.basepoint
    exact (ENNReal.continuous_ofReal.comp
      (((normGradSqFun_continuous ((X i).data.S.base.metric t) hf).pow 2).mul
        (Real.continuous_exp.comp hf.continuous.neg))).measurable
  have hmacro (i : ℕ) :
      (∫⁻ t in Ioo (-2 : ℝ) (-1), ∫⁻ x, w i t x
        ∂riemannianVolumeMeasure (I := I4) (M := (X i).data.M) (g4 i t)) ≤ C := by
    have hh := (X i).slicing_potential_lintegral_measurable_and_le hdim
      (by linarith only [hδ i] : δ i ≤ 1 / 2)
      (by simpa only [htime i] using ha i) (by simpa only [htime i] using hJ i)
      (by simpa only [htime i] using hss i) (hst i)
    have hh2 := hh.2
    simpa only [g4, I4, w, f, C, sliceVolume, htime i, ENNReal.ofReal, zero_sub,
      riemannianVolumeMeasure_transContinuousLinearEquiv] using hh2
  have hAm (i : ℕ) : MeasurableSet (closedRowAttainedSet (X i) (y i) F₀) :=
    measurableSet_closedRowAttainedSet (X i) (y i) F₀
      (fun j => ((hy i).smooth j).continuousOn.mono (prod_mono (hIcc i) subset_rfl))
      ((kernelPotential_contMDiffOn_earlier (X i).isKernel (htime i).ge
        (X i).data.basepoint).continuousOn.mono (prod_mono
          (fun t ht => ⟨by linarith only [ha4 i, ht.1], by linarith only [ht.2]⟩) subset_rfl))
  obtain ⟨z, hzwitness, hzgood⟩ := exists_all_row_regular_fibers_eventually_good_of_area
    (I := I4) (n := 2) (M := fun i => (X i).data.M)
    g4 (fun i => y i 0) (fun i => y i 1) f w (fun _ => 0) Good F₀
    (by simpa only [zero_sub] using fun i t ht => hcoord i 0 t ht)
    (by simpa only [zero_sub] using fun i t ht => hcoord i 1 t ht)
    (by simpa only [zero_sub] using hw)
    (fun i => closedRowAttainedSet (X i) (y i) F₀) hAm
    (fun i p hp => by simp only [zero_sub]; exact hp) hκ harea
    B hB hsmall (by simpa only [zero_sub] using hbad)
    (by simpa only [zero_sub] using hmacro)
  exact ⟨e, z, hzwitness, hzgood⟩

/-- Area form of `exists_common_actual_closed_row_regular_fibers_on_real_cutoffs`. -/
theorem exists_common_actual_closed_row_regular_fibers_on_real_cutoffs_of_area
    (hdim : Module.finrank ℝ E = 4) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (htime : ∀ i, (X i).time = 0) (hδ : ∀ i, δ i ≤ 1 / 4)
    (ha : ∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1)
    (hJ : ∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular)
    (hy : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
      0 (δ i) 1 (X i).data.basepoint (y i))
    (hss : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel
      0 (δ i) 1 (X i).data.basepoint)
    (hst : ∀ i, (X i).almostStatic (δ i))
    (F₀ : ℝ) (κ : ℝ≥0) (hκ : 0 < κ)
    (harea : ∀ i, (κ : ℝ≥0∞) ≤ (volume.prod (volume.prod volume))
      (closedRowAttainedSet (X i) (y i) F₀))
    (P : ∀ i, ℕ → ℝ → (X i).data.M → Prop)
    (B : ℕ → ℕ → Set (ℝ × (ℝ × ℝ))) (hB : ∀ i m, MeasurableSet (B i m))
    (hsmall : ∀ m, Tendsto (fun i => (volume.prod (volume.prod volume)) (B i m))
      atTop (𝓝 0))
    (hbad : ∀ i (m : ℕ) t, t ∈ Ioo (-2 : ℝ) (-1) → ∀ x : (X i).data.M,
      y i 0 t x ∈ Ioo (-1 : ℝ) 1 → y i 1 t x ∈ Ioo (-1 : ℝ) 1 →
      kernelPotential (X i).data.S.base.metric (X i).kernel t 0
        (X i).data.basepoint x ≤ (m : ℝ) →
      ¬ P i m t x → (t, (y i 0 t x, y i 1 t x)) ∈ B i m) :
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
      let w := fun i t x => ENNReal.ofReal
        (normGradSqFun ((X i).data.S.base.metric t)
          (kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
            (X i).data.basepoint x))
      let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
      ∃ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
          (((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2),
        (∀ i, ∃ x : (X i).data.M, y i 0 (z i).time x = (z i).first ∧
          y i 1 (z i).time x = (z i).second ∧
          kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
            (X i).data.basepoint x ≤ F₀) ∧
        ∀ F : ℝ, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
          y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
            kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
              (X i).data.basepoint x ≤ F → P i (max 1 (Nat.ceil F)) (z i).time x := by
  classical
  let Good := fun i (m : ℕ) t (x : (X i).data.M) =>
    kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤
      (m : ℝ) → P i m t x
  obtain ⟨e, z, hzwitness, hzgood⟩ := exists_common_actual_closed_row_regular_fibers_of_area
    hdim X δ y htime hδ ha hJ hy hss hst F₀ κ hκ harea
    Good B hB hsmall (by
      intro i m t ht x hx₀ hx₁ hnot
      dsimp only [Good] at hnot
      obtain ⟨hcut, hfail⟩ := not_imp.mp hnot
      exact hbad i m t ht x hx₀ hx₁ hcut hfail)
  refine ⟨e, z, hzwitness, ?_⟩
  intro F
  let m : ℕ := max 1 (Nat.ceil F)
  have hFm : F ≤ (m : ℝ) :=
    (Nat.le_ceil F).trans (by exact_mod_cast le_max_right 1 (Nat.ceil F))
  filter_upwards [hzgood m] with i hi
  intro x hx₀ hx₁ hF
  exact hi x hx₀ hx₁ (hF.trans hFm)

/-- Area form of `exists_common_actual_closed_row_regular_fibers_of_projected_bad_outer`. -/
theorem exists_common_actual_closed_row_regular_fibers_of_projected_bad_outer_of_area
    (hdim : Module.finrank ℝ E = 4) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (htime : ∀ i, (X i).time = 0) (hδ : ∀ i, δ i ≤ 1 / 4)
    (ha : ∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1)
    (hJ : ∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular)
    (hy : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
      0 (δ i) 1 (X i).data.basepoint (y i))
    (hss : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel
      0 (δ i) 1 (X i).data.basepoint)
    (hst : ∀ i, (X i).almostStatic (δ i))
    (F₀ : ℝ) (κ : ℝ≥0) (hκ : 0 < κ)
    (harea : ∀ i, (κ : ℝ≥0∞) ≤ (volume.prod (volume.prod volume))
      (closedRowAttainedSet (X i) (y i) F₀))
    (P : ∀ i, ℕ → ℝ → (X i).data.M → Prop)
    (hsmall : ∀ m, Tendsto (fun i => (volume.prod (volume.prod volume))
      (closedRowProjectedBadSet (X i) (y i) (P i) m)) atTop (𝓝 0)) :
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
      let w := fun i t x => ENNReal.ofReal
        (normGradSqFun ((X i).data.S.base.metric t)
          (kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
            (X i).data.basepoint x))
      let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
      ∃ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
          (((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2),
        (∀ i, ∃ x : (X i).data.M, y i 0 (z i).time x = (z i).first ∧
          y i 1 (z i).time x = (z i).second ∧
          kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
            (X i).data.basepoint x ≤ F₀) ∧
        ∀ F : ℝ, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
          y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
            kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
              (X i).data.basepoint x ≤ F → P i (max 1 (Nat.ceil F)) (z i).time x := by
  let ν : Measure (ℝ × (ℝ × ℝ)) := volume.prod (volume.prod volume)
  let B := fun i m => toMeasurable ν (closedRowProjectedBadSet (X i) (y i) (P i) m)
  refine exists_common_actual_closed_row_regular_fibers_on_real_cutoffs_of_area
    hdim X δ y htime hδ ha hJ hy hss hst F₀ κ hκ harea P B
    (fun i m => measurableSet_toMeasurable _ _)
    (fun m => by simpa only [B, ν, measure_toMeasurable] using hsmall m) ?_
  intro i m t ht x hx₀ hx₁ hcut hfail
  exact subset_toMeasurable _ _ ⟨(x, t), ⟨ht, hx₀, hx₁, hcut, hfail⟩, rfl⟩

/-- Area form of `exists_common_actual_closed_row_regular_fibers_passing_stopping_test`:
common regular fibers in the attained set whose points below each real potential
cutoff pass the stopping test, eventually along the rows. -/
theorem exists_common_actual_closed_row_regular_fibers_passing_stopping_test_of_area
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (htime : ∀ i, (X i).time = 0) (hδpos : ∀ i, 0 < δ i) (hδt : Tendsto δ atTop (𝓝 0))
    (hδ : ∀ i, δ i ≤ 1 / 4)
    (ha : ∀ i, (X i).kernelStart ≤ splittingStart 0 (δ i) 1)
    (hJ : ∀ i, Icc (X i).kernelStart 0 ⊆ (X i).domain.regular)
    (hN : ∀ i, -A ≤ (X i).entropy)
    (hy : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
      0 (δ i) 1 (X i).data.basepoint (y i))
    (hss : ∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel
      0 (δ i) 1 (X i).data.basepoint)
    (hst : ∀ i, (X i).almostStatic (δ i))
    (F₀ : ℝ) (κ : ℝ≥0) (hκ : 0 < κ)
    (harea : ∀ i, (κ : ℝ≥0∞) ≤ (volume.prod (volume.prod volume))
      (closedRowAttainedSet (X i) (y i) F₀)) :
    ∃ σ rmin : ℕ → ℝ, (∀ m, σ m ∈ Ioc (0 : ℝ) (1 / 2) ∧ rmin m ∈ Ioc (0 : ℝ) (1 / 10)) ∧
    ∃ e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      let g4 := fun i t => ((X i).data.S.base.metric t).transContinuousLinearEquiv e
      let w := fun i t x => ENNReal.ofReal
        (normGradSqFun ((X i).data.S.base.metric t)
          (kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel t 0
            (X i).data.basepoint x))
      let C : ℝ≥0 := Real.toNNReal (2048 * (4 * Real.pi) ^ 2)
      ∃ z : ∀ i, RegularTimeTwoScalarFiber (n := 2) (g4 i) (y i 0) (y i 1) (w i) 0
          (((2 * (C + 1) / κ : ℝ≥0) : ℝ≥0∞) + 2),
        (∀ i, ∃ x : (X i).data.M, y i 0 (z i).time x = (z i).first ∧
          y i 1 (z i).time x = (z i).second ∧
          kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
            (X i).data.basepoint x ≤ F₀) ∧
        ∀ F : ℝ, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
          y i 0 (z i).time x = (z i).first → y i 1 (z i).time x = (z i).second →
            kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
              (X i).data.basepoint x ≤ F →
            noStrictStoppingFailure (X i) (y i) (σ (max 1 (Nat.ceil F)))
              (rmin (max 1 (Nat.ceil F))) (z i).time x := by
  choose σ rmin hσ hrmin hrow using
    fun m : ℕ => exists_stopping_test_projected_bad_tendsto_zero_unconditional hdim A m
  refine ⟨σ, rmin, fun m => ⟨hσ m, hrmin m⟩, ?_⟩
  exact exists_common_actual_closed_row_regular_fibers_of_projected_bad_outer_of_area
    hdim X δ y htime hδ ha hJ hy hss hst F₀ κ hκ harea
    (fun i m t x => noStrictStoppingFailure (X i) (y i) (σ m) (rmin m) t x)
    (fun m => hrow m X δ y htime hδpos hδt (fun i => by rw [htime i]; exact ha i)
      (fun i => by rw [htime i]; exact hJ i) hN hst hy)

/-- Bamler III, Proposition 17.3 (selector form): a uniform attained area
`κ > 0` on every row yields the stopping-test selector with fiber energy bound
`2 (C + 1) / κ + 2`. -/
theorem closedRowAttainedAreaSelector : ClosedRowAttainedAreaSelectorStatement.{u, uE} := by
  intro E _ _ _ hdim A X δ y htime hδpos hδt hδ ha hJ hN hy hss hst F₀ κ hκ harea
  exact exists_common_actual_closed_row_regular_fibers_passing_stopping_test_of_area
    hdim A X δ y htime hδpos hδt hδ ha hJ hN hy hss hst F₀ κ hκ harea

end RicciFlow.Bamler.Structure
