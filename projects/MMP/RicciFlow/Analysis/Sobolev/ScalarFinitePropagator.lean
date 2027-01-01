/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteEvolution
import RicciFlow.Analysis.ODE.LinearEvolution
import DifferentialGeometry.Analysis.ODE.Flow.ClosedInterval

/-!
# Full-slab finite scalar physical propagation

The actual finite physical mass and energy determine a two-time invertible
propagator on the entire compact time slab, including endpoint initial times.
The construction uses the existing linear ODE theory and finite-dimensional
invertibility. Its uniqueness is stated for the physical variational equation.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.ODE.Flow

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma fundamental_equiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {lo hi : ℝ} (hlt : lo < hi)
    (A : Icc lo hi → W →L[ℝ] W) (hA : Continuous A) :
    ∃ (F : ℝ → W →L[ℝ] W) (Q : Icc lo hi → W ≃L[ℝ] W),
      (∀ t, (Q t).toContinuousLinearMap = F t.val) ∧
      (∀ t ∈ Icc lo hi, HasDerivAt F
        ((-A (projIcc lo hi hlt.le t)).comp (F t)) t) := by
  let B : ℝ → W →L[ℝ] W := fun t => -A (projIcc lo hi hlt.le t)
  have hB : Continuous B := (hA.comp continuous_projIcc).neg
  obtain ⟨F, hF0, hF⟩ := exists_linear_ode_solution_on_Icc
    (A := fun t => ContinuousLinearMap.compL ℝ W W W (B t))
    (a := lo - 1) (b := hi + 1)
    (show lo ∈ Icc (lo - 1) (hi + 1) by constructor <;> linarith)
    ((ContinuousLinearMap.compL ℝ W W W).continuous.comp hB).continuousOn
    (ContinuousLinearMap.id ℝ W)
  have hd (t : ℝ) (ht : t ∈ Icc lo hi) :
      HasDerivAt F ((B t).comp (F t)) t := by
    exact (hF t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  have hinv (t : Icc lo hi) : (F t.val).IsInvertible := by
    apply ContinuousLinearMap.isInvertible_of_hasDerivWithinAt_eq_comp
      (I := Icc lo hi) (A := B) ordConnected_Icc hB.continuousOn
      (fun s hs => (hd s hs).hasDerivWithinAt) (left_mem_Icc.mpr hlt.le) t.property
    rw [hF0]
    exact ⟨ContinuousLinearEquiv.refl ℝ W, rfl⟩
  exact ⟨F, fun t => (hinv t).choose, fun t => (hinv t).choose_spec, hd⟩

private lemma inverse_continuous {P W : Type*} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (Q : P → W ≃L[ℝ] W) (hQ : Continuous (fun t => (Q t).toContinuousLinearMap)) :
    Continuous (fun t => (Q t).symm.toContinuousLinearMap) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := (NormedRing.inverse_continuousAt (Q t).toUnit).comp
    (f := fun s : P => (Q s).toContinuousLinearMap) hQ.continuousAt
  have he (s : P) : Ring.inverse (Q s).toContinuousLinearMap =
      (Q s).symm.toContinuousLinearMap := Ring.inverse_unit (Q s).toUnit
  simpa only [Function.comp_def, he] using h

private lemma exists_propagator {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {lo hi : ℝ} (hlt : lo < hi)
    (A : Icc lo hi → W →L[ℝ] W) (hA : Continuous A) :
    ∃ P : Icc lo hi → Icc lo hi → W ≃L[ℝ] W,
      Continuous (fun p : Icc lo hi × Icc lo hi => (P p.1 p.2).toContinuousLinearMap) ∧
      Continuous (fun p : Icc lo hi × Icc lo hi => (P p.1 p.2).symm.toContinuousLinearMap) ∧
      (∀ s, P s s = ContinuousLinearEquiv.refl ℝ W) ∧
      (∀ s r t, (P s r).trans (P r t) = P s t) ∧
      (∀ s t, (P s t).symm = P t s) ∧
      (∀ N : ℝ, 0 ≤ N → (∀ t, ‖A t‖ ≤ N) → ∀ s t,
        ‖(P s t).toContinuousLinearMap‖ ≤ Real.exp (N * |t.val - s.val|)) ∧
      (∀ s u, ∀ t ∈ Icc lo hi,
        HasDerivWithinAt (fun r => P s (projIcc lo hi hlt.le r) u)
          (-(A (projIcc lo hi hlt.le t)) (P s (projIcc lo hi hlt.le t) u))
          (Icc lo hi) t) := by
  obtain ⟨F, Q, hQ, hd⟩ := fundamental_equiv hlt A hA
  have hc : Continuous (fun t => (Q t).toContinuousLinearMap) := by
    simp_rw [hQ]
    exact continuousOn_iff_continuous_domRestrict.mp
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  have hci := inverse_continuous Q hc
  let P := fun s t => (Q s).symm.trans (Q t)
  have he (s t : Icc lo hi) (u : W) : P s t u = F t.val ((Q s).symm u) := by
    change (Q t) ((Q s).symm u) = _
    exact congrArg (fun L : W →L[ℝ] W => L ((Q s).symm u)) (hQ t)
  have hpder (s : Icc lo hi) (u : W) (t : ℝ) (ht : t ∈ Icc lo hi) :
      HasDerivAt (fun r => F r ((Q s).symm u))
        (-(A (projIcc lo hi hlt.le t)) (F t ((Q s).symm u))) t := by
    simpa using (hd t ht).clm_apply (hasDerivAt_const t ((Q s).symm u))
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hc.comp continuous_snd).clm_comp (hci.comp continuous_fst)
  · exact (hc.comp continuous_fst).clm_comp (hci.comp continuous_snd)
  · intro s
    ext u
    exact (Q s).apply_symm_apply u
  · intro s r t
    ext u
    exact congrArg (Q t) ((Q r).symm_apply_apply ((Q s).symm u))
  · intro s t
    rfl
  · intro N hN hbound s t
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    intro u
    have hsub : Icc (min s.val t.val) (max s.val t.val) ⊆ Icc lo hi := by
      intro x hx
      exact ⟨le_trans (le_min s.property.1 t.property.1) hx.1,
        le_trans hx.2 (max_le s.property.2 t.property.2)⟩
    have hinit : F s.val ((Q s).symm u) = u := by
      rw [← he]
      exact (Q s).apply_symm_apply u
    have hb (r : ℝ) (hr : r ∈ Icc (min s.val t.val) (max s.val t.val)) :
        ‖-(A (projIcc lo hi hlt.le r)) (F r ((Q s).symm u))‖ ≤
          N * ‖F r ((Q s).symm u)‖ + 0 := by
      rw [norm_neg, add_zero]
      exact ((A _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _))
    have h := norm_le_gronwallBound_on_Icc
      (show s.val ∈ Icc (min s.val t.val) (max s.val t.val) from
        ⟨min_le_left _ _, le_max_left _ _⟩)
      (show t.val ∈ Icc (min s.val t.val) (max s.val t.val) from
        ⟨min_le_right _ _, le_max_right _ _⟩)
      (norm_nonneg u) hN (le_refl 0)
      (fun r hr => (hpder s u r (hsub hr)).continuousAt.continuousWithinAt)
      (fun r hr => hpder s u r (hsub hr)) (by rw [hinit]) hb
    change ‖P s t u‖ ≤ _
    rw [he]
    simpa only [gronwallBound_ε0, max_sub_min_eq_abs, abs_sub_comm, mul_comm] using h
  · intro s u t ht
    have heq (r : ℝ) (hr : r ∈ Icc lo hi) :
        P s (projIcc lo hi hlt.le r) u = F r ((Q s).symm u) := by
      rw [projIcc_of_mem _ hr, he]
    have h := (hpder s u t ht).hasDerivWithinAt (s := Icc lo hi)
    rw [← heq t ht] at h
    exact h.congr_of_mem heq ht


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
/-- Physical scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g₀ : SmoothRiemannianMetric I M)
  {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
  (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
  (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
  (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
  (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J)

/-- The two-time propagator of the actual physical finite scalar variational equation. -/
def scalarFinitePropagator : Icc lo hi → Icc lo hi → W ≃L[ℝ] W :=
  (exists_propagator hlt (scalarFiniteEvolution g₀ g hb J hJ)
    (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2).choose

/-- Both the propagator and its inverse are jointly continuous in the two slab times. -/
theorem scalarFinitePropagator_continuous :
    Continuous (fun p : Icc lo hi × Icc lo hi =>
      (scalarFinitePropagator g₀ hg hlt hKD hb J hJ p.1 p.2).toContinuousLinearMap) ∧
    Continuous (fun p : Icc lo hi × Icc lo hi =>
      (scalarFinitePropagator g₀ hg hlt hKD hb J hJ p.1 p.2).symm.toContinuousLinearMap) := by
  have h := (exists_propagator hlt (scalarFiniteEvolution g₀ g hb J hJ)
    (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2).choose_spec
  exact ⟨h.1, h.2.1⟩

/-- Propagation from a time to itself is the identity, also at either endpoint. -/
theorem scalarFinitePropagator_refl (s : Icc lo hi) :
    scalarFinitePropagator g₀ hg hlt hKD hb J hJ s s = ContinuousLinearEquiv.refl ℝ W :=
  (exists_propagator hlt (scalarFiniteEvolution g₀ g hb J hJ)
    (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2).choose_spec.2.2.1 s

/-- Actual propagators compose through any intermediate slab time, in either time direction. -/
theorem scalarFinitePropagator_trans (s r t : Icc lo hi) :
    (scalarFinitePropagator g₀ hg hlt hKD hb J hJ s r).trans
      (scalarFinitePropagator g₀ hg hlt hKD hb J hJ r t) =
        scalarFinitePropagator g₀ hg hlt hKD hb J hJ s t :=
  (exists_propagator hlt (scalarFiniteEvolution g₀ g hb J hJ)
    (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2).choose_spec.2.2.2.1 s r t

/-- Reversing the two actual times gives the inverse propagator. -/
theorem scalarFinitePropagator_symm (s t : Icc lo hi) :
    (scalarFinitePropagator g₀ hg hlt hKD hb J hJ s t).symm =
      scalarFinitePropagator g₀ hg hlt hKD hb J hJ t s :=
  (exists_propagator hlt (scalarFiniteEvolution g₀ g hb J hJ)
    (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2).choose_spec.2.2.2.2.1 s t

/-- Geometry and the fixed trial produce a uniform exponential bound before any initial data. -/
theorem scalarFinitePropagator_bound :
    ∃ N : ℝ, 0 ≤ N ∧ (∀ t, ‖scalarFiniteEvolution g₀ g hb J hJ t‖ ≤ N) ∧
      ∀ s t, ‖(scalarFinitePropagator g₀ hg hlt hKD hb J hJ s t).toContinuousLinearMap‖ ≤
        Real.exp (N * |t.val - s.val|) := by
  obtain ⟨κ, N, _, hN, _, hn⟩ := scalarFiniteEvolution_bounds g₀ hg isCompact_Icc hKD hb J hJ
  exact ⟨N, hN, hn, (exists_propagator hlt (scalarFiniteEvolution g₀ g hb J hJ)
    (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2).choose_spec.2.2.2.2.2.1 N hN hn⟩

/-- Every initial time produces the unique physical variational solution on the whole slab.
The same trajectory stays in any existing relative domain containing the actual trial range. -/
theorem scalarFinitePropagator_solution (s : Icc lo hi) (u : W) :
    let K := Icc lo hi
    let A := scalarFiniteEvolution g₀ g hb J hJ
    let U := fun t : ℝ => scalarFinitePropagator g₀ hg hlt hKD hb J hJ s
      (projIcc lo hi hlt.le t) u
    U s.val = u ∧ ContinuousOn U K ∧
    (∀ (t : ℝ) (ht : t ∈ K), HasDerivWithinAt U (-(A ⟨t, ht⟩) (U t)) K t) ∧
    (∀ (t : ℝ) (ht : t ∈ K) (v : W),
      scalarMetricFamilyMass g₀ g hb ⟨t, ht⟩ (J (-(A ⟨t, ht⟩) (U t))) (J v) +
        scalarMetricFamilyEnergy g₀ g hb ⟨t, ht⟩ (J (U t)) (J v) = 0) ∧
    (∀ V : ℝ → W, V s.val = u → ContinuousOn V K →
      (∀ (t : ℝ) (ht : t ∈ K), ∃ v' : W,
        HasDerivWithinAt V v' K t ∧ ∀ w : W,
          scalarMetricFamilyMass g₀ g hb ⟨t, ht⟩ (J v') (J w) +
            scalarMetricFamilyEnergy g₀ g hb ⟨t, ht⟩ (J (V t)) (J w) = 0) → EqOn V U K) ∧
    (∀ O : Set M, (∀ w : W, J w ∈ scalarRelativeFormDomain g₀ O) →
      ∀ t ∈ K, J (U t) ∈ scalarRelativeFormDomain g₀ O) := by
  dsimp only
  let A := scalarFiniteEvolution g₀ g hb J hJ
  let U := fun t : ℝ => scalarFinitePropagator g₀ hg hlt hKD hb J hJ s
    (projIcc lo hi hlt.le t) u
  have hd (t : ℝ) (ht : t ∈ Icc lo hi) :
      HasDerivWithinAt U (-(A ⟨t, ht⟩) (U t)) (Icc lo hi) t := by
    have h := (exists_propagator hlt A
      (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2).choose_spec.2.2.2.2.2.2 s u t ht
    change HasDerivWithinAt U (-(A (projIcc lo hi hlt.le t)) (U t)) (Icc lo hi) t at h
    simpa only [projIcc_of_mem _ ht] using h
  have hinit : U s.val = u := by
    simp only [U, projIcc_of_mem _ s.property, scalarFinitePropagator_refl,
      ContinuousLinearEquiv.refl_apply]
  refine ⟨hinit, fun t ht => (hd t ht).continuousWithinAt, hd, ?_, ?_, ?_⟩
  · intro t ht v
    simp only [map_neg, neg_apply, scalarFiniteEvolution_pair, neg_add_cancel]
  · intro V hV _ hdV
    let B := fun t : ℝ => -A (projIcc lo hi hlt.le t)
    have hcB : Continuous B :=
      ((scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2.comp continuous_projIcc).neg
    apply linear_ode_unique_on_Icc s.property hcB.continuousOn (A := B)
      (W := U) ?_ ?_ (hV.trans hinit.symm)
    · intro t ht
      obtain ⟨v', hv', hp⟩ := hdV t ht
      have hv : v' = -(A ⟨t, ht⟩) (V t) := by
        apply (scalarFiniteMassEquiv g₀ g hb J hJ ⟨t, ht⟩).injective
        change scalarFiniteMassMap g₀ g hb J ⟨t, ht⟩ v' =
          scalarFiniteMassMap g₀ g hb J ⟨t, ht⟩ (-(A ⟨t, ht⟩) (V t))
        apply ext_inner_right ℝ
        intro w
        simp only [scalarFiniteMassMap_pair]
        calc
          scalarMetricFamilyMass g₀ g hb ⟨t, ht⟩ (J v') (J w) =
              -scalarMetricFamilyEnergy g₀ g hb ⟨t, ht⟩ (J (V t)) (J w) :=
            eq_neg_of_add_eq_zero_left (hp w)
          _ = scalarMetricFamilyMass g₀ g hb ⟨t, ht⟩ (J (-(A ⟨t, ht⟩) (V t))) (J w) := by
            simp only [map_neg, neg_apply, A, scalarFiniteEvolution_pair]
      simpa only [B, projIcc_of_mem _ ht, neg_apply, hv] using hv'
    · intro t ht
      simpa only [B, projIcc_of_mem _ ht, neg_apply] using hd t ht
  · intro O hO t _
    exact hO (U t)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
