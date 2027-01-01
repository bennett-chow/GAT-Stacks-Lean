/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFinitePropagator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forced finite physical scalar evolution

A continuous finite dual load determines its actual physical forcing vector through
the mass inverse. The Duhamel integral gives a full-slab physical variational solution,
including endpoint initial times, with uniqueness, restart and uniform bounds.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.ODE.Flow

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma operator_deriv_of_apply {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F : ℝ → W →L[ℝ] W} {F' : W →L[ℝ] W} {S : Set ℝ} {t : ℝ}
    (h : ∀ w, HasDerivWithinAt (fun r => F r w) (F' w) S t) :
    HasDerivWithinAt F F' S t := by
  let b := stdOrthonormalBasis ℝ W
  let T := fun i => ContinuousLinearMap.smulRightL ℝ W W (innerSL ℝ (b i))
  have he (L : W →L[ℝ] W) : ∑ i, T i (L (b i)) = L := by
    ext w
    simp only [sum_apply]
    change (∑ i, ⟪b i, w⟫_ℝ • L (b i)) = L w
    simpa only [map_sum, map_smul] using congrArg L (b.sum_repr' w)
  have hs := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    (T i).hasFDerivAt.comp_hasDerivWithinAt t (h (b i)))
  simpa only [Function.comp_apply, he] using hs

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
  (f : Icc lo hi → W →L[ℝ] ℝ) (hf : Continuous f)

/-- The physical forcing vector is the actual mass inverse of the dual load's Riesz vector. -/
def scalarFiniteForcing (t : Icc lo hi) : W :=
  (scalarFiniteMassEquiv g₀ g hb J hJ t).symm ((InnerProductSpace.toDual ℝ W).symm (f t))

/-- The produced forcing vector has exactly the supplied physical mass pairing. -/
theorem scalarFiniteForcing_pair (t : Icc lo hi) (w : W) :
    scalarMetricFamilyMass g₀ g hb t (J (scalarFiniteForcing g₀ hb J hJ f t)) (J w) =
      f t w := by
  rw [← scalarFiniteMassMap_pair]
  change ⟪scalarFiniteMassEquiv g₀ g hb J hJ t
    ((scalarFiniteMassEquiv g₀ g hb J hJ t).symm
      ((InnerProductSpace.toDual ℝ W).symm (f t))), w⟫_ℝ = _
  rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]

include hg hKD hf in
/-- Actual inverse mass continuity gives continuity of the physical forcing vector. -/
theorem scalarFiniteForcing_continuous : Continuous (scalarFiniteForcing g₀ hb J hJ f) :=
  (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.1.clm_apply
    ((InnerProductSpace.toDual ℝ W).symm.continuous.comp hf)

/-- The literal Duhamel trajectory, using the actual physical propagator and forcing vector. -/
def scalarFiniteForcedEvolution (s : Icc lo hi) (u : W) (t : ℝ) : W :=
  scalarFinitePropagator g₀ hg hlt hKD hb J hJ s (projIcc lo hi hlt.le t) u +
    ∫ r in s.val..t,
      scalarFinitePropagator g₀ hg hlt hKD hb J hJ
        (projIcc lo hi hlt.le r) (projIcc lo hi hlt.le t)
        (scalarFiniteForcing g₀ hb J hJ f (projIcc lo hi hlt.le r))

include hf in
private lemma kernel_continuous (q : Icc lo hi) :
    Continuous (fun r : ℝ => scalarFinitePropagator g₀ hg hlt hKD hb J hJ
      (projIcc lo hi hlt.le r) q
      (scalarFiniteForcing g₀ hb J hJ f (projIcc lo hi hlt.le r))) := by
  exact ((scalarFinitePropagator_continuous g₀ hg hlt hKD hb J hJ).1.comp
    ((continuous_projIcc (h := hlt.le)).prodMk continuous_const)).clm_apply
    ((scalarFiniteForcing_continuous g₀ hg hKD hb J hJ f hf).comp continuous_projIcc)

include hf in
private lemma duhamel_base (s q : Icc lo hi) (u : W) (t : ℝ) :
    scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u t =
      scalarFinitePropagator g₀ hg hlt hKD hb J hJ q (projIcc lo hi hlt.le t)
        (scalarFinitePropagator g₀ hg hlt hKD hb J hJ s q u +
          ∫ r in s.val..t, scalarFinitePropagator g₀ hg hlt hKD hb J hJ
            (projIcc lo hi hlt.le r) q
            (scalarFiniteForcing g₀ hb J hJ f (projIcc lo hi hlt.le r))) := by
  let P := scalarFinitePropagator g₀ hg hlt hKD hb J hJ
  have hc (a b c : Icc lo hi) (w : W) : P b c (P a b w) = P a c w :=
    congrArg (fun L : W ≃L[ℝ] W => L w)
      (scalarFinitePropagator_trans g₀ hg hlt hKD hb J hJ a b c)
  change P s (projIcc lo hi hlt.le t) u + _ = P q (projIcc lo hi hlt.le t) _
  rw [map_add, hc]
  congr 1
  change _ = (P q (projIcc lo hi hlt.le t)).toContinuousLinearMap _
  rw [← (P q (projIcc lo hi hlt.le t)).toContinuousLinearMap.intervalIntegral_comp_comm
    ((kernel_continuous g₀ hg hlt hKD hb J hJ f hf q).intervalIntegrable s.val t)]
  apply intervalIntegral.integral_congr
  intro r _
  exact (hc (projIcc lo hi hlt.le r) q (projIcc lo hi hlt.le t)
    (scalarFiniteForcing g₀ hb J hJ f (projIcc lo hi hlt.le r))).symm


private lemma propagator_operator_deriv (q : Icc lo hi) (t : ℝ) (ht : t ∈ Icc lo hi) :
    HasDerivWithinAt (fun r =>
      (scalarFinitePropagator g₀ hg hlt hKD hb J hJ q
        (projIcc lo hi hlt.le r)).toContinuousLinearMap)
      ((-scalarFiniteEvolution g₀ g hb J hJ ⟨t, ht⟩).comp
        (scalarFinitePropagator g₀ hg hlt hKD hb J hJ q
          (projIcc lo hi hlt.le t)).toContinuousLinearMap) (Icc lo hi) t := by
  apply operator_deriv_of_apply
  intro w
  exact (scalarFinitePropagator_solution g₀ hg hlt hKD hb J hJ q w).2.2.1 t ht

include hf in
/-- The Duhamel trajectory has the actual forced derivative within the entire physical slab. -/
theorem scalarFiniteForcedEvolution_hasDerivWithinAt
    (s : Icc lo hi) (u : W) (t : ℝ) (ht : t ∈ Icc lo hi) :
    HasDerivWithinAt (scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u)
      (-(scalarFiniteEvolution g₀ g hb J hJ ⟨t, ht⟩)
        (scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u t) +
          scalarFiniteForcing g₀ hb J hJ f ⟨t, ht⟩) (Icc lo hi) t := by
  let P := scalarFinitePropagator g₀ hg hlt hKD hb J hJ
  let B := scalarFiniteForcing g₀ hb J hJ f
  let k := fun r : ℝ => P (projIcc lo hi hlt.le r) s (B (projIcc lo hi hlt.le r))
  have hk : Continuous k := kernel_continuous g₀ hg hlt hKD hb J hJ f hf s
  have hY := (hasDerivAt_const t (P s s u)).add
    (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable s.val t)
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt)
  have hd := (propagator_operator_deriv g₀ hg hlt hKD hb J hJ s t ht).clm_apply
    hY.hasDerivWithinAt
  have he : scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u =
      fun r => P s (projIcc lo hi hlt.le r) (P s s u + ∫ z in s.val..r, k z) :=
    funext (duhamel_base g₀ hg hlt hKD hb J hJ f hf s s u)
  have hc : P s (projIcc lo hi hlt.le t) (k t) = B ⟨t, ht⟩ := by
    dsimp only [k]
    have h := congrArg (fun L : W ≃L[ℝ] W => L (B (projIcc lo hi hlt.le t)))
      (scalarFinitePropagator_trans g₀ hg hlt hKD hb J hJ
        (projIcc lo hi hlt.le t) s (projIcc lo hi hlt.le t))
    simpa only [ContinuousLinearEquiv.trans_apply, scalarFinitePropagator_refl,
      ContinuousLinearEquiv.refl_apply, projIcc_of_mem _ ht] using h
  have hc' : (scalarFinitePropagator g₀ hg hlt hKD hb J hJ s
      (projIcc lo hi hlt.le t)).toContinuousLinearMap (k t) = B ⟨t, ht⟩ := hc
  rw [he]
  simpa only [zero_add, Pi.add_apply, ContinuousLinearMap.comp_apply, neg_apply, hc',
    P, B, ContinuousLinearEquiv.coe_coe] using hd


include hf in
/-- The actual Duhamel kernel is integrable on every oriented subinterval of the slab. -/
theorem scalarFiniteForcedEvolution_intervalIntegrable (s t : Icc lo hi) :
    IntervalIntegrable (fun r : ℝ => scalarFinitePropagator g₀ hg hlt hKD hb J hJ
      (projIcc lo hi hlt.le r) t
      (scalarFiniteForcing g₀ hb J hJ f (projIcc lo hi hlt.le r))) volume s.val t.val := by
  exact (kernel_continuous g₀ hg hlt hKD hb J hJ f hf t).intervalIntegrable _ _

/-- The literal Duhamel trajectory starts at the prescribed vector at every slab time. -/
theorem scalarFiniteForcedEvolution_initial (s : Icc lo hi) (u : W) :
    scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u s.val = u := by
  simp only [scalarFiniteForcedEvolution, intervalIntegral.integral_same, add_zero,
    projIcc_of_mem _ s.property, scalarFinitePropagator_refl, ContinuousLinearEquiv.refl_apply]

include hf in
/-- The Duhamel trajectory satisfies the original forced physical variational equation. -/
theorem scalarFiniteForcedEvolution_solution (s : Icc lo hi) (u : W) :
    let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u
    ContinuousOn U (Icc lo hi) ∧
    (∀ (t : ℝ) (ht : t ∈ Icc lo hi) (v : W),
      scalarMetricFamilyMass g₀ g hb ⟨t, ht⟩
        (J (-(scalarFiniteEvolution g₀ g hb J hJ ⟨t, ht⟩) (U t) +
          scalarFiniteForcing g₀ hb J hJ f ⟨t, ht⟩)) (J v) +
        scalarMetricFamilyEnergy g₀ g hb ⟨t, ht⟩ (J (U t)) (J v) = f ⟨t, ht⟩ v) ∧
    (∀ O : Set M, (∀ w : W, J w ∈ scalarRelativeFormDomain g₀ O) →
      ∀ t ∈ Icc lo hi, J (U t) ∈ scalarRelativeFormDomain g₀ O) := by
  refine ⟨fun t ht => (scalarFiniteForcedEvolution_hasDerivWithinAt
    g₀ hg hlt hKD hb J hJ f hf s u t ht).continuousWithinAt, ?_, fun O hO t _ => hO _⟩
  intro t ht v
  simp only [map_add, add_apply, map_neg, neg_apply, scalarFiniteEvolution_pair,
    scalarFiniteForcing_pair]
  ring

include hf in
/-- Every physical variational solution with the same initial vector is the Duhamel trajectory. -/
theorem scalarFiniteForcedEvolution_unique (s : Icc lo hi) (u : W)
    (V : ℝ → W) (hV : V s.val = u)
    (hdV : ∀ (t : ℝ) (ht : t ∈ Icc lo hi), ∃ v' : W,
      HasDerivWithinAt V v' (Icc lo hi) t ∧ ∀ w : W,
        scalarMetricFamilyMass g₀ g hb ⟨t, ht⟩ (J v') (J w) +
          scalarMetricFamilyEnergy g₀ g hb ⟨t, ht⟩ (J (V t)) (J w) = f ⟨t, ht⟩ w) :
    EqOn V (scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u) (Icc lo hi) := by
  let A := scalarFiniteEvolution g₀ g hb J hJ
  let B := scalarFiniteForcing g₀ hb J hJ f
  let U := scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u
  have hd (t : ℝ) (ht : t ∈ Icc lo hi) :
      HasDerivWithinAt V (-(A ⟨t, ht⟩) (V t) + B ⟨t, ht⟩) (Icc lo hi) t := by
    obtain ⟨v', hv', hp⟩ := hdV t ht
    have hv : v' = -(A ⟨t, ht⟩) (V t) + B ⟨t, ht⟩ := by
      apply (scalarFiniteMassEquiv g₀ g hb J hJ ⟨t, ht⟩).injective
      change scalarFiniteMassMap g₀ g hb J ⟨t, ht⟩ v' =
        scalarFiniteMassMap g₀ g hb J ⟨t, ht⟩ (-(A ⟨t, ht⟩) (V t) + B ⟨t, ht⟩)
      apply ext_inner_right ℝ
      intro w
      simp only [scalarFiniteMassMap_pair]
      simp only [map_add, add_apply, map_neg, neg_apply,
        A, B, scalarFiniteEvolution_pair, scalarFiniteForcing_pair]
      linarith [hp w]
    simpa only [hv] using hv'
  have hsub (t : ℝ) (ht : t ∈ Icc lo hi) :
      HasDerivWithinAt (fun r => V r - U r)
        ((-A (projIcc lo hi hlt.le t)) (V t - U t)) (Icc lo hi) t := by
    have h := (hd t ht).sub
      (scalarFiniteForcedEvolution_hasDerivWithinAt g₀ hg hlt hKD hb J hJ f hf s u t ht)
    convert h using 1
    simp only [projIcc_of_mem _ ht, neg_apply, map_sub, U, A, B]
    abel
  have hzero (t : ℝ) (_ht : t ∈ Icc lo hi) : HasDerivWithinAt (fun _ : ℝ => (0 : W))
      ((-A (projIcc lo hi hlt.le t)) 0) (Icc lo hi) t := by
    simpa using hasDerivWithinAt_const t (Icc lo hi) (0 : W)
  have he := linear_ode_unique_on_Icc s.property
    (((scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2.comp
      (continuous_projIcc (h := hlt.le))).neg.continuousOn) hsub hzero (by
        simp only [hV, U, scalarFiniteForcedEvolution_initial, sub_self])
  intro t ht
  exact sub_eq_zero.mp (he ht)


include hf in
/-- Geometry and the load produce a uniform two-sided Duhamel bound before initial data. -/
theorem scalarFiniteForcedEvolution_bound :
    ∃ N Q : ℝ, 0 ≤ N ∧ 0 ≤ Q ∧
      (∀ t, ‖scalarFiniteEvolution g₀ g hb J hJ t‖ ≤ N) ∧
      (∀ t, ‖scalarFiniteForcing g₀ hb J hJ f t‖ ≤ Q) ∧
      ∀ (s t : Icc lo hi) (u : W),
        ‖scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u t.val‖ ≤
          Real.exp (N * |t.val - s.val|) * (‖u‖ + Q * |t.val - s.val|) := by
  obtain ⟨N, hN, hn, hP⟩ := scalarFinitePropagator_bound g₀ hg hlt hKD hb J hJ
  have hcB := scalarFiniteForcing_continuous g₀ hg hKD hb J hJ f hf
  obtain ⟨Q, hQ, hbound⟩ := (isCompact_range hcB).isBounded.exists_pos_norm_le
  have hB (t : Icc lo hi) : ‖scalarFiniteForcing g₀ hb J hJ f t‖ ≤ Q :=
    hbound _ (mem_range_self t)
  refine ⟨N, Q, hN, hQ.le, hn, hB, ?_⟩
  intro s t u
  let P := scalarFinitePropagator g₀ hg hlt hKD hb J hJ
  let B := scalarFiniteForcing g₀ hb J hJ f
  have hp (a b : Icc lo hi) (w : W) :
      ‖P a b w‖ ≤ Real.exp (N * |b.val - a.val|) * ‖w‖ :=
    ((P a b).toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hP a b) (norm_nonneg w))
  have hk (r : ℝ) (hr : r ∈ uIoc s.val t.val) :
      ‖P (projIcc lo hi hlt.le r) t (B (projIcc lo hi hlt.le r))‖ ≤
        Real.exp (N * |t.val - s.val|) * Q := by
    have hrK := uIcc_subset_Icc s.property t.property (uIoc_subset_uIcc hr)
    have hdist : |t.val - r| ≤ |t.val - s.val| :=
      abs_sub_right_of_mem_uIcc (uIoc_subset_uIcc hr)
    rw [projIcc_of_mem _ hrK]
    exact (hp ⟨r, hrK⟩ t (B ⟨r, hrK⟩)).trans (mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hN)) (hB ⟨r, hrK⟩)
      (norm_nonneg _) (Real.exp_pos _).le)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hk
  change ‖P s (projIcc lo hi hlt.le t.val) u +
    ∫ r in s.val..t.val, P (projIcc lo hi hlt.le r) (projIcc lo hi hlt.le t.val)
      (B (projIcc lo hi hlt.le r))‖ ≤ _
  rw [projIcc_of_mem _ t.property]
  calc
    _ ≤ ‖P s t u‖ + ‖∫ r in s.val..t.val,
        P (projIcc lo hi hlt.le r) t (B (projIcc lo hi hlt.le r))‖ := norm_add_le _ _
    _ ≤ Real.exp (N * |t.val - s.val|) * ‖u‖ +
        (Real.exp (N * |t.val - s.val|) * Q) * |t.val - s.val| := add_le_add (hp s t u) hint
    _ = _ := by ring

include hf in
/-- Restarting the actual forced trajectory at any intermediate time gives the same solution. -/
theorem scalarFiniteForcedEvolution_restart (s r t : Icc lo hi) (u : W) :
    scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f r
      (scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u r.val) t.val =
        scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u t.val := by
  have h := scalarFiniteForcedEvolution_unique g₀ hg hlt hKD hb J hJ f hf r
    (scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u r.val)
    (scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u) rfl (by
      intro z hz
      refine ⟨_, scalarFiniteForcedEvolution_hasDerivWithinAt
        g₀ hg hlt hKD hb J hJ f hf s u z hz, ?_⟩
      exact (scalarFiniteForcedEvolution_solution g₀ hg hlt hKD hb J hJ f hf s u).2.1 z hz)
  exact (h t.property).symm

/-- Zero physical load recovers the original homogeneous propagator exactly. -/
theorem scalarFiniteForcedEvolution_zero_load (hzero : ∀ t, f t = 0)
    (s t : Icc lo hi) (u : W) :
    scalarFiniteForcedEvolution g₀ hg hlt hKD hb J hJ f s u t.val =
      scalarFinitePropagator g₀ hg hlt hKD hb J hJ s t u := by
  simp only [scalarFiniteForcedEvolution, scalarFiniteForcing, hzero, map_zero,
    intervalIntegral.integral_zero, add_zero, projIcc_of_mem _ t.property]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
